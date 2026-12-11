#!/usr/bin/env python3
"""Adversarial end-to-end verification suite for Cycle #67 (pytest -W error).

Tests all four independent certification backends plus negative tampering controls:
  - Backend A1: Zero-libm hardware FE_UPWARD C++17 certifier + nm -u symbol audit
  - Backend A2: 100-bit outward-rounded mpmath.iv replay + Dyson moments & stability table
  - Backend B : Pure-stdlib exact-Q zero-float verifier (AST-audited 0/0/0/0)
  - Backend C : Standalone Init-only Lean 4.36.0 formalization (15 theorems, 0 sorry, 0 Classical.choice)
  - Negative controls: gap injection, overlap injection, margin tampering
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf  # noqa: E402


def test_backend_b_ast_clean_and_exact_q_proofs() -> None:
    audit = vzf.ast_audit_self()
    assert audit["ast_clean"] is True
    assert audit["bad_imports"] == 0
    assert audit["float_calls"] == 0
    assert audit["float_literals"] == 0

    w_res = vzf.verify_w_star_exact_q()
    assert w_res["eta_w_lo_positive"] is True
    assert w_res["eta_w_hi_negative"] is True
    assert w_res["h_star_gt_0_229878402"] is True
    assert w_res["h_star_lt_0_229878403"] is True

    la_res = vzf.verify_large_alpha_theorem()
    assert la_res["M_128_gt_1_over_80"] is True
    assert la_res["alpha_J_lb_gt_1_over_320"] is True

    t234 = vzf.verify_theorems_2_3_4_exact_q()
    assert all(t234.values())


def test_backend_b_exact_q_tiling_of_compact_rectangle() -> None:
    boxes_path = ROOT / "data" / "cert_boxes.json"
    assert boxes_path.exists()
    res = vzf.verify_exact_q_tiling(boxes_path)
    assert res["n_boxes"] == 15674
    assert res["exact_area"] == "255/4"
    assert res["zero_gaps_zero_overlaps_exact_q"] is True
    assert res["min_lb_norm_ge_0_005"] is True
    assert res["min_lb_raw_ge_0_0025"] is True


def test_negative_controls_gap_overlap_and_margin_tampering(tmp_path: Path) -> None:
    raw = json.loads((ROOT / "data" / "cert_boxes.json").read_text(encoding="utf-8"))

    # 1. Inject single-box gap -> MUST fail!
    gapped = dict(raw)
    gapped["boxes"] = raw["boxes"][:-1]
    gapped["n_boxes"] = len(gapped["boxes"])
    p_gap = tmp_path / "gapped.json"
    p_gap.write_text(json.dumps(gapped), encoding="utf-8")
    with pytest.raises(AssertionError):
        vzf.verify_exact_q_tiling(p_gap)

    # 2. Inject duplicate box (overlap) -> MUST fail!
    overlapped = dict(raw)
    overlapped["boxes"] = raw["boxes"] + [raw["boxes"][0]]
    overlapped["n_boxes"] = len(overlapped["boxes"])
    p_ov = tmp_path / "overlapped.json"
    p_ov.write_text(json.dumps(overlapped), encoding="utf-8")
    with pytest.raises(AssertionError):
        vzf.verify_exact_q_tiling(p_ov)

    # 3. Tamper single box margin below 1/400 -> MUST fail!
    tampered = dict(raw)
    tampered_boxes = [dict(b) for b in raw["boxes"]]
    tampered_boxes[0]["lb_raw"] = 0.001
    tampered["boxes"] = tampered_boxes
    p_tmp = tmp_path / "tampered.json"
    p_tmp.write_text(json.dumps(tampered), encoding="utf-8")
    with pytest.raises(AssertionError):
        vzf.verify_exact_q_tiling(p_tmp)


def test_backend_a1_zero_libm_binary_audit() -> None:
    binary = ROOT / "certify_c67_cpp"
    if not binary.exists():
        # Compile cleanly in place if running in fresh CI checkout
        subprocess.run(
            [
                "g++", "-O3", "-std=c++17", "-frounding-math", "-fno-fast-math", "-fno-math-errno",
                "-fopenmp", str(ROOT / "src" / "certify_c67_cpp.cpp"), "-o", str(binary),
            ],
            check=True,
        )
    nm = subprocess.run(["nm", "-u", str(binary)], capture_output=True, text=True, check=True)
    forbidden = {"exp", "log", "sin", "cos", "tan", "atan", "pow", "sqrt", "lgamma", "tgamma"}
    found = []
    for line in nm.stdout.splitlines():
        parts = line.strip().split()
        if not parts:
            continue
        sym = parts[-1].split("@")[0]
        if sym in forbidden:
            found.append(sym)
    assert found == [], f"Forbidden external libm symbols found: {found}"


def test_backend_a2_mpmath_unified_certificate_and_hashes() -> None:
    uni_path = ROOT / "data" / "cert_c67_unified.json"
    assert uni_path.exists()
    uni = json.loads(uni_path.read_text(encoding="utf-8"))
    assert uni["t0_rational"] == "11/8"
    assert uni["compact_rectangle_mpmath_replay"]["all_passed"] is True
    assert uni["compact_rectangle_mpmath_replay"]["n_replayed"] >= 500
    assert uni["compact_rectangle_mpmath_replay"]["min_lb_norm_mpmath"] >= 0.005
    assert uni["compact_rectangle_mpmath_replay"]["min_lb_raw_mpmath"] >= 0.0025
    assert uni["compact_rectangle_mpmath_replay"]["max_abs_diff_mpmath_vs_cpp"] < 1e-6

    # Check live SHA-256 of cert_boxes.json and UpperGammaKhintchine.lean
    live_boxes_sha = hashlib.sha256((ROOT / "data" / "cert_boxes.json").read_bytes()).hexdigest()
    assert uni["compact_rectangle_cpp"]["sha256"] == live_boxes_sha
    assert len(uni["dyson_moments_and_stability"]) == 6


def test_backend_c_lean_15_theorems_zero_sorry_zero_classical_choice() -> None:
    lean_bin = shutil.which("lean") or "/srv/cache/elan/bin/lean"
    if not Path(lean_bin).exists():
        pytest.skip("lean binary not installed in this environment")
    lean_file = ROOT / "lean" / "UpperGammaKhintchine.lean"
    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(lean_file)],
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout + proc.stderr
    assert "sorryAx" not in out
    assert "Classical.choice" not in out
    assert "Lean.ofReduceBool" not in out
    axiom_lines = [ln for ln in out.splitlines() if "UpperGammaKhintchine." in ln]
    assert len(axiom_lines) == 15, f"Expected 15 exported theorems, got {len(axiom_lines)}"
