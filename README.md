# Upper Gamma Chaos Khintchine Inequalities ($p > 2$)

**Complete Resolution of Bartczak–Nayar–Zwara Question 6: Sharp $L^p$–$L^2$ Moment Inequalities for Centered Gamma Sums and Degree-2 Gaussian Chaos for All $p > 2$**

Author: Lluis Eriksson (`editor@airr.science`)  
License: MIT (code, Lean 4 formalization, and verification data); CC-BY-4.0 (manuscript)

## Overview

This repository contains the complete, reproducible multi-backend verification suite and standalone Lean 4.36.0 formalization accompanying our paper resolving Question 6 of Bartczak, Nayar, and Zwara (*IEEE Trans. Inform. Theory* 67(12), 2021) for all $p > 2$ (and the logarithmic second-moment endpoint $p = 2^+$), extending Zhekai Pang's $p \ge 4$ real-symmetric theorem (`arXiv:2609.05914`, September 2026) to all $p > 2$ across all three Dyson Gaussian chaos ensembles ($\beta \in \{1, 2, 4\}$) and all centered Gamma shape parameters $\alpha \ge 1/2$ (and all $\alpha > 0$ for $p \ge 4$).

### Four Independent Verification Backends

1. **Backend A1 (`src/certify_c67_cpp.cpp`) — Zero-`libm` Hardware `FE_UPWARD` C++17 Certifier:**
   - Self-contained IEEE-754-2008 directed-rounding (`FE_UPWARD`) interval arithmetic using only hardware `+`, `-`, `*`, `/`, `sqrt` (verified `ZERO_LIBM_VERIFIED` via `nm -u`).
   - Certifies the entire compact dyadic rectangle $(\alpha, x) \in [1/2, 128] \times [0, 1/2]$ via $15{,}673$ exact dyadic boxes (`data/cert_boxes.json`) with global minimum normalized bound $+0.00500064$ and raw bound $+0.00250068 > c_0 = 1/500 = 0.002$.
2. **Backend A2 (`src/verify_mpmath_iv.py`) — 100-bit Outward-Rounded `mpmath.iv` Replay & Dyson Table:**
   - Independently replays $773$ worst, corner, and stratified boxes from `data/cert_boxes.json` ($\max|\mathrm{LB}_{\mathrm{mpmath}} - \mathrm{LB}_{\mathrm{C++}}| = 5.122 \times 10^{-8}$), verifies the large-$\alpha$ closed-form bound $M(128) = 0.012506317\ldots > 1/80$, and generates 20-digit Dyson moments and stability prefactors (`data/cert_c67_unified.json`).
3. **Backend B (`src/verify_zero_float.py`) — Pure-Stdlib Exact-$\mathbb{Q}$ Zero-Float Verifier:**
   - AST-audited `(0, 0, 0, 0)` (zero `float`, zero `math`/`numpy`/`mpmath`/`scipy`).
   - Runs an exact-$\mathbb{Q}$ 2D sweep-line across all $1{,}063$ elementary $\alpha$-slabs of `data/cert_boxes.json` (exact area $255/4$, zero gaps, zero overlaps, all margins $\ge 1/400 > 1/500$) and verifies $M(128) > 1/80$, $w_* \in [1.51499460603, 1.51499460605]$, and all rational bounds in Theorems 1.2–1.5.
4. **Backend C (`lean/UpperGammaKhintchine.lean`) — Standalone `Init`-Only Lean 4.36.0 Formalization:**
   - Zero Mathlib dependencies; compiles cleanly under `lean -DwarningAsError=true`.
   - $15/15$ exported algebraic and structural theorems with zero `sorryAx`, zero `Classical.choice`, and zero `Lean.ofReduceBool`.

## Quick Verification

```bash
# 1. Compile and audit zero-libm C++17 certifier
g++ -O3 -std=c++17 -frounding-math -fno-fast-math -fopenmp src/certify_c67_cpp.cpp -o certify_c67_cpp
nm -u certify_c67_cpp | grep -wE "exp|log|sin|cos|tan|atan|pow|sqrt|lgamma|tgamma" || echo ZERO_LIBM_VERIFIED

# 2. Run pure-stdlib exact-Q zero-float verifier
python3 src/verify_zero_float.py

# 3. Verify Lean 4.36.0 formalization
lean -DwarningAsError=true lean/UpperGammaKhintchine.lean

# 4. Run full adversarial pytest suite (including gap/overlap/margin tampering controls)
pytest -W error -v tests/test_verification.py
```
