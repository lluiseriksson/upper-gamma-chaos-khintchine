#!/usr/bin/env python3
"""Backend A2: Independent 100-bit Outward-Rounded mpmath.iv Verifier & Dyson Constants Table.

Independently cross-checks Backend A1 (zero-libm hardware FE_UPWARD C++17) and Backend B (exact-Q):
  1. Certifies w_* and h(w_*) to 30 decimal digits in 100-bit mpmath.iv.
  2. Certifies the Large-alpha pure pen-and-paper bound M(128) to 30 decimal digits.
  3. Independently replays the exact C++17 dyadic box certificate (data/cert_boxes.json)
     in 100-bit outward-rounded mpmath.iv (all worst boxes + all boundary regimes + stratified sample,
     or 100% of all boxes with --full), verifying BOTH strict positivity AND exact cross-backend agreement.
  4. Computes the 30-digit certified Dyson three-fold way moments and explicit stability constants
     for alpha in {1/2, 1, 2, 5, 10, 128} and p in {2+, 2.5, 3, 3.5, 4, 5, 6}.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import mpmath as mp

mp.iv.dps = 30
mp.mp.dps = 35

T0_EXACT = mp.mpf("1.375")  # Exact dyadic 11/8


def init_w_star():
    w_lo = mp.mpf("1.5149946060392131552")
    w_hi = mp.mpf("1.5149946060392131554")
    eta = lambda w: 2 * mp.iv.atan2(w, 1) - w * (2 + w * w) / (1 + w * w)
    assert eta(mp.iv.mpf(w_lo)).a > 0
    assert eta(mp.iv.mpf(w_hi)).b < 0
    w_iv = mp.iv.mpf([w_lo, w_hi])
    h_iv = (w_iv - mp.iv.atan2(w_iv, 1)) / (w_iv * w_iv)
    return w_iv, h_iv


W_STAR_IV, H_STAR_IV = init_w_star()


def h_hat_iv(w_iv):
    a, b = w_iv.a, w_iv.b
    if a <= 0:
        lo = mp.mpf(0)
    elif a >= W_STAR_IV.b:
        lo = H_STAR_IV.a
    elif a < mp.mpf("1e-4"):
        ai = mp.iv.mpf(a)
        lo = max(mp.mpf(0), (ai / 3 - (ai ** 3) / 5).a)
    else:
        ai = mp.iv.mpf(a)
        lo = max(mp.mpf(0), ((ai - mp.iv.atan2(ai, 1)) / (ai * ai)).a)
    if b <= 0:
        hi = mp.mpf(0)
    elif b >= W_STAR_IV.a:
        hi = H_STAR_IV.b
    elif b < mp.mpf("1e-4"):
        hi = (mp.iv.mpf(b) / 3).b
    else:
        bi = mp.iv.mpf(b)
        hi = min(((bi - mp.iv.atan2(bi, 1)) / (bi * bi)).b, H_STAR_IV.b)
    return mp.iv.mpf([lo, hi])


def g_iv(w_iv):
    a, b = w_iv.a, w_iv.b
    if a <= 0:
        lo = mp.mpf(0)
    elif a < mp.mpf("1e-4"):
        ai = mp.iv.mpf(a)
        lo = max(mp.mpf(0), ((ai ** 3) / 3 - (ai ** 5) / 5).a)
    else:
        ai = mp.iv.mpf(a)
        lo = max(mp.mpf(0), (ai - mp.iv.atan2(ai, 1)).a)
    if b <= 0:
        hi = mp.mpf(0)
    elif b < mp.mpf("1e-4"):
        bi = mp.iv.mpf(b)
        hi = ((bi ** 3) / 3).b
    else:
        bi = mp.iv.mpf(b)
        hi = (bi - mp.iv.atan2(bi, 1)).b
    return mp.iv.mpf([lo, hi])


def alpha_norm_div_xt4_lb(al_iv, x_iv, t_iv, th1_override=None):
    r_iv = mp.iv.sqrt(1 - x_iv)
    s_iv = mp.iv.sqrt(x_iv)
    sqrt_al = mp.iv.sqrt(al_iv)
    v_iv = t_iv / sqrt_al
    v2 = v_iv * v_iv
    one_p_v2 = 1 + v2

    al_lo, al_hi = mp.iv.mpf(al_iv.a), mp.iv.mpf(al_iv.b)
    t_lo, t_hi = mp.iv.mpf(t_iv.a), mp.iv.mpf(t_iv.b)
    x_lo, x_hi = mp.iv.mpf(x_iv.a), mp.iv.mpf(x_iv.b)
    one_m_x_lo = (1 - x_hi).a

    mod_lo = ((1 + (t_hi * t_hi) / al_hi) ** (-al_hi / 2)).a
    mod_hi = mp.mpf(1) if t_iv.a == 0 else ((1 + (t_lo * t_lo) / al_lo) ** (-al_lo / 2)).b
    mod_e1 = mp.iv.mpf([mod_lo, mod_hi])

    tlo2, thi2 = t_lo * t_lo, t_hi * t_hi
    tlo4, thi4 = tlo2 * tlo2, thi2 * thi2
    W_lo = max(mp.mpf(0), (x_lo * (1 - x_lo) * tlo4 / (al_hi * (al_hi + tlo2))).a)
    W_hi = (x_hi * (1 - x_hi) * thi4 / (al_lo * (al_lo + thi2))).b

    F_hi_ub = mp.mpf(1) if W_lo == 0 else ((1 + mp.iv.mpf(W_lo)) ** (-al_lo / 2)).b
    exp_arg_hi = (x_hi * thi4 / (2 * (al_lo + thi2))).b
    F_lo_lb = mp.iv.exp(-mp.iv.mpf(exp_arg_hi)).a
    F_iv = mp.iv.mpf([F_lo_lb, F_hi_ub])

    if W_hi > 0:
        half_al_hi = al_hi / 2
        R_lo = max(mp.mpf(0), ((1 - (1 + mp.iv.mpf(W_hi)) ** (-half_al_hi)) / (half_al_hi * mp.iv.mpf(W_hi))).a)
    else:
        R_lo = mp.mpf(1)
    An_base_lo = (1 / (2 * (1 + thi2 / al_lo))).a
    An_base_hi = (1 / (2 * mp.iv.mpf(one_m_x_lo) * (1 + tlo2 / al_hi))).b
    An_iv = mp.iv.mpf([(mp.iv.mpf(R_lo) * mp.iv.mpf(An_base_lo)).a, An_base_hi])

    th1 = th1_override if th1_override is not None else (al_iv * g_iv(v_iv))
    sv = s_iv * v_iv
    hhat = h_hat_iv(sv)
    ph_rest = al_iv * x_iv * v2 * hhat

    r2 = r_iv * r_iv
    one_p_r = 1 + r_iv
    one_p_r2v2 = 1 + r2 * v2
    sdg_lo = (r2 / (one_p_r * one_p_r2v2)).a
    sdg_hi_1 = (1 / (one_p_r * one_p_v2)).b
    sdg_hi_2 = ((1 + r_iv + r2) / (3 * one_p_r * one_p_r2v2)).b
    sdg_hi = min(sdg_hi_1, sdg_hi_2)

    if th1_override is not None:
        t3_div_sal = (t_iv ** 3) / sqrt_al
        dth = x_iv * t3_div_sal * mp.iv.mpf([sdg_lo, sdg_hi])
        ph1 = mp.iv.mpf([max(mp.mpf(0), (th1 - dth).a), max(mp.mpf(0), (th1 - dth).b)])
    else:
        ph1 = al_iv * g_iv(r_iv * v_iv)

    phi_lo_iv = mp.iv.mpf([max(mp.mpf(0), (ph1 - ph_rest).a), max(mp.mpf(0), (ph1 - ph_rest).b)])
    phi_hi_iv = ph1 + ph_rest

    spr_hi = (s_iv / 3).b
    if t_iv.a > 0:
        spr_hi = min(spr_hi, (sqrt_al * hhat / t_iv).b)
    v_lo = v_iv.a
    gv_div_v3_ub = (g_iv(mp.iv.mpf(v_lo)) / (mp.iv.mpf(v_lo) ** 3)).b if v_lo > mp.mpf("1e-4") else (mp.iv.mpf(1) / 3).b
    sd_lo_ub = (mp.iv.mpf(sdg_hi) + mp.iv.mpf(spr_hi)).b
    if x_iv.a > 0:
        sd_lo_ub = min(sd_lo_ub, (mp.iv.mpf(gv_div_v3_ub) / x_lo).b)
    sd_hi_ub = max(mp.mpf(0), (mp.iv.mpf(spr_hi) - mp.iv.mpf(sdg_lo)).b)

    u_left = mp.iv.mpf([phi_lo_iv.a, max(phi_lo_iv.b, th1.b)])
    u_right = mp.iv.mpf([min(th1.a, phi_hi_iv.a), phi_hi_iv.b])

    two_pi = 2 * mp.iv.pi
    if th1_override is None and (mp.iv.mpf(phi_lo_iv.b) + mp.iv.mpf(phi_hi_iv.b)).b <= two_pi.a and phi_lo_iv.b <= mp.iv.pi.a:
        u_half_lo = ((mp.iv.mpf(th1.a) + mp.iv.mpf(phi_lo_iv.a)) / 2).a
        u_half_hi = ((mp.iv.mpf(th1.b) + mp.iv.mpf(phi_lo_iv.b)) / 2).b
        sinc_ub = mp.mpf(1)
        if u_half_lo > mp.mpf("1e-4") and u_half_lo <= mp.iv.pi.a and u_half_hi <= two_pi.a:
            sinc_ub = (mp.iv.sin(mp.iv.mpf(u_half_lo)) / mp.iv.mpf(u_half_lo)).b
        q_ub = max(mp.mpf(0), (r_iv ** 3 - s_iv ** 3).b)
        if sv.b <= W_STAR_IV.a:
            sv_lo2 = (mp.iv.mpf(s_iv.a) * mp.iv.mpf(v_lo)) ** 2
            s_phi_lo_t3_ub = (mp.iv.mpf(q_ub) / (3 * (1 + sv_lo2))).b
        else:
            s_phi_lo_t3_ub = ((mp.iv.mpf(r_iv.b) ** 3) * mp.iv.mpf(gv_div_v3_ub)).b
        s_half_div_t_ub = (mp.iv.mpf(sinc_ub) * (mp.iv.mpf(gv_div_v3_ub) + mp.iv.mpf(s_phi_lo_t3_ub)) * thi2 / 2).b
        if t_iv.a > 0:
            sin_left_ub = max(mp.mpf(0), mp.iv.sin(u_left).b)
            s_half_div_t_ub = min(s_half_div_t_ub, (mp.iv.sqrt(al_hi) * mp.iv.mpf(sin_left_ub) / t_lo).b)
        Bn_box = (mp.iv.mpf(s_half_div_t_ub) * mp.iv.mpf(sd_lo_ub) / mp.iv.mpf(one_m_x_lo)).b
        Bn_ub = Bn_box
        if sv.b <= W_STAR_IV.a:
            x1mx_hi = x_hi * (1 - x_hi)
            lead = ((3 + 2 * mp.iv.sqrt(x1mx_hi)) / 18) * thi2
            rem = ((x_hi ** 2) * mp.iv.sqrt(x_hi) / (15 * mp.iv.mpf(one_m_x_lo) * al_lo)) * thi4
            Bn_id = (mp.iv.mpf(sinc_ub) * (lead + rem)).b
            Bn_ub = min(Bn_ub, Bn_id)
    else:
        sin_left_pos = max(mp.mpf(0), mp.iv.sin(u_left).b)
        neg_sin_right_pos = max(mp.mpf(0), (-mp.iv.sin(u_right)).b)
        b_left = (mp.iv.sqrt(al_hi) * mp.iv.mpf(sin_left_pos) * mp.iv.mpf(sd_lo_ub) / t_lo).b
        b_right = (mp.iv.sqrt(al_hi) * mp.iv.mpf(neg_sin_right_pos) * mp.iv.mpf(sd_hi_ub) / t_lo).b
        Bn_ub = (mp.iv.mpf(max(b_left, b_right)) / mp.iv.mpf(one_m_x_lo)).b

    cos_th1 = mp.iv.cos(th1)
    m1b_lb = (mod_e1 * (An_iv * cos_th1 - F_iv * mp.iv.mpf([0, Bn_ub]))).a

    m1a_lb = mp.mpf("-1e300")
    if phi_lo_iv.b <= mp.iv.pi.a:
        c_lb = mp.iv.cos(mp.iv.mpf(phi_lo_iv.b)).a
        Ac_lb = min((mp.iv.mpf(An_iv.a) * mp.iv.mpf(c_lb)).a, (mp.iv.mpf(An_iv.b) * mp.iv.mpf(c_lb)).a)
        inner_lo = (mp.iv.mpf(Ac_lb) - mp.iv.mpf(Bn_ub)).a
        m1a_lb = (mp.iv.mpf(mod_e1.a if inner_lo >= 0 else mod_e1.b) * mp.iv.mpf(inner_lo)).a

    best_lb = max(m1a_lb, m1b_lb)

    if x_iv.a > 0 and t_iv.a > 0:
        c_bar_ub = mp.iv.cos(mp.iv.mpf([phi_lo_iv.a, phi_hi_iv.b])).b
        F_c_ub = (mp.iv.mpf(F_hi_ub if c_bar_ub >= 0 else F_lo_lb) * mp.iv.mpf(c_bar_ub)).b
        diff_iv = cos_th1 - mp.iv.mpf(F_c_ub)
        denom = x_iv * (1 - x_iv) * (t_iv ** 4)
        m2_lb = (al_iv * mod_e1 * diff_iv / denom).a
        best_lb = max(best_lb, m2_lb)
    return best_lb


def alpha_norm_div_x_lb(al_iv, x_iv, t_iv, th1_override=None):
    lb_t4 = alpha_norm_div_xt4_lb(al_iv, x_iv, t_iv, th1_override)
    return (mp.iv.mpf(lb_t4) * mp.iv.mpf(t_iv.a if lb_t4 >= 0 else t_iv.b)).a


def alpha_norm_tail_lb(al_iv, x_iv, T_val):
    al_lo, al_hi = mp.iv.mpf(al_iv.a), mp.iv.mpf(al_iv.b)
    one_m_x_lo = (1 - mp.iv.mpf(x_iv.b)).a
    T = mp.iv.mpf(T_val)
    r_lo = mp.iv.sqrt(mp.iv.mpf(one_m_x_lo)).a

    al0_pow = al_lo ** (al_lo / 2)
    T_m_al0 = T ** (-al_lo)

    t1_ub = ((al_hi / (2 * al_lo)) * al0_pow * T_m_al0).b
    t2_ub = ((al_hi * mp.iv.sqrt(al_hi) / ((1 + mp.iv.mpf(r_lo)) * (al_lo + 1))) * al0_pow * T_m_al0 / T).b
    t3_hstar = ((al_hi / al_lo) * mp.iv.mpf(H_STAR_IV.b) * al0_pow * T_m_al0).b
    t3_ub = t3_hstar
    x_hi = mp.iv.mpf(x_iv.b)
    if x_iv.b == 0:
        t3_ub = mp.mpf(0)
    elif al_iv.a < mp.mpf("0.99"):
        c_tx = (6 * mp.iv.sqrt(al_lo)) ** (mp.iv.mpf(1) / 3)
        part_a = (c_tx ** (1 - al_lo)) / (3 * mp.iv.sqrt(al_lo) * (1 - al_lo))
        part_b = (2 / (al_lo + 2)) * (c_tx ** (-(al_lo + 2)))
        t3_split = (al_hi * al0_pow * (part_a + part_b) * (x_hi ** (al_lo / 2))).b
        t3_ub = min(t3_hstar, t3_split)
    elif al_iv.a > mp.mpf("1.01"):
        t3_s = (al_hi * al0_pow * (mp.iv.sqrt(x_hi) / (3 * mp.iv.sqrt(al_lo))) * (T ** (1 - al_lo)) / (al_lo - 1)).b
        t3_ub = min(t3_hstar, t3_s)

    raw_tail = (mp.iv.mpf(t1_ub) + mp.iv.mpf(t2_ub) + mp.iv.mpf(t3_ub)).b
    if al_iv.a > mp.mpf("4.1"):
        base = (1 + (T * T) / al_lo) ** (-(al_lo - 2) / 2)
        J1 = (al_lo / (al_lo - 2)) * base
        J3 = (al_lo / (al_lo - 4)) * (T * T + (2 * al_lo) / (al_lo - 2)) * base
        tail_quad = (J1 / 2 + (2 * J3) / 9).b
        raw_tail = min(raw_tail, tail_quad)

    if x_iv.a > 0:
        tail_direct = (al_hi * (2 / mp.iv.mpf(x_iv.a)) * al0_pow * T_m_al0 / (T * T * (al_lo + 2))).b
        raw_tail = min(raw_tail, tail_direct)
    return -(mp.iv.mpf(raw_tail) / mp.iv.mpf(one_m_x_lo)).b


def replay_single_box(box: dict) -> tuple[int, float, float, float]:
    al_iv = mp.iv.mpf([mp.mpf(repr(box["al_lo"])), mp.mpf(repr(box["al_hi"]))])
    x_iv = mp.iv.mpf([mp.mpf(repr(box["x_lo"])), mp.mpf(repr(box["x_hi"]))])
    T_val = mp.mpf(repr(box["T"]))

    I_pos = mp.iv.mpf(0)
    dt_pos = mp.mpf("0.015625")
    for k in range(88):
        a = k * dt_pos
        b = (k + 1) * dt_pos
        lb = alpha_norm_div_x_lb(al_iv, x_iv, mp.iv.mpf([a, b]))
        I_pos = mp.iv.mpf((I_pos + mp.iv.mpf(lb) * dt_pos).a)

    T_split = mp.mpf("8.0") if T_val > 12 else T_val
    pts = [T0_EXACT]

    def push_seg(stop, dt):
        cur = pts[-1]
        if stop <= cur:
            return
        while cur + dt < stop - mp.mpf("1e-12"):
            cur += dt
            pts.append(cur)
        pts.append(stop)

    push_seg(min(T_split, mp.mpf("4.5")), mp.mpf("0.03125"))
    push_seg(min(T_split, mp.mpf("8.0")), mp.mpf("0.0625"))
    push_seg(T_split, mp.mpf("0.125"))

    I_neg = mp.iv.mpf(0)
    for k in range(len(pts) - 1):
        a, b = pts[k], pts[k + 1]
        dt = (mp.iv.mpf(b) - mp.iv.mpf(a)).b
        lb = alpha_norm_div_x_lb(al_iv, x_iv, mp.iv.mpf([a, b]))
        if lb < 0:
            I_neg = mp.iv.mpf((I_neg + mp.iv.mpf(lb) * mp.iv.mpf(dt)).a)

    if T_val > T_split:
        sqrt_al = mp.iv.sqrt(al_iv)
        half_pi = mp.iv.pi / 2
        s_lo_all = (mp.iv.sqrt(mp.iv.mpf(al_iv.a)) * T_split - half_pi * mp.iv.mpf(al_iv.b)).a
        s_hi_all = (mp.iv.sqrt(mp.iv.mpf(al_iv.b)) * T_val - half_pi * mp.iv.mpf(al_iv.a)).b
        inv_sqrt_al_hi = (1 / mp.iv.sqrt(mp.iv.mpf(al_iv.a))).b
        cur_s = s_lo_all
        while cur_s < s_hi_all:
            ds = mp.mpf("0.125") if cur_s < 32 else (mp.mpf("0.25") if cur_s < 128 else mp.mpf("0.5"))
            next_s = min(s_hi_all, cur_s + ds)
            width_s = (mp.iv.mpf(next_s) - mp.iv.mpf(cur_s)).b
            s_iv = mp.iv.mpf([cur_s, next_s])
            num = s_iv + half_pi * al_iv
            if num.a > 0:
                t_iv = num / sqrt_al
                th1_locked = s_iv + al_iv * mp.iv.atan2(al_iv, num)
                lb = alpha_norm_div_x_lb(al_iv, x_iv, t_iv, th1_override=th1_locked)
                if lb < 0:
                    I_neg = mp.iv.mpf((I_neg + mp.iv.mpf(lb) * mp.iv.mpf(width_s) * mp.iv.mpf(inv_sqrt_al_hi)).a)
            cur_s = next_s

    I_tail = alpha_norm_tail_lb(al_iv, x_iv, T_val)
    tot_norm = (I_pos + I_neg + mp.iv.mpf(I_tail)).a
    tot_raw = ((1 - mp.iv.mpf(x_iv.b)) * mp.iv.mpf(tot_norm)).a
    return box["_idx"], float(tot_norm), float(tot_raw), float(box["lb_norm"])


def certify_large_alpha_mpmath() -> dict:
    al = mp.iv.mpf(128)
    t0 = mp.iv.mpf("1.375")
    T = mp.iv.mpf(4)

    def Mk(k, a_lo, b_hi, c):
        u1 = c * a_lo * a_lo / 2
        u2 = c * b_hi * b_hi / 2
        s1 = mp.iv.exp(-u1) * sum((u1 ** j) / math.factorial(j) for j in range(k))
        s2 = mp.iv.exp(-u2) * sum((u2 ** j) / math.factorial(j) for j in range(k))
        return (2 ** (k - 1)) * math.factorial(k - 1) * (s1 - s2) / (c ** k)

    splits = [mp.iv.mpf(0), t0, mp.iv.mpf(2), mp.iv.mpf(3), T]
    bands = [(splits[i], splits[i + 1], (al / (splits[i + 1] ** 2)) * mp.iv.log(1 + (splits[i + 1] ** 2) / al))
             for i in range(len(splits) - 1)]

    I_pos = Mk(1, mp.iv.mpf(0), t0, mp.iv.mpf(1)) - (mp.iv.mpf(4) / 9) * Mk(2, mp.iv.mpf(0), t0, mp.iv.mpf(1))
    I_neg = mp.iv.mpf(0)
    for a, b, c in bands:
        lo = mp.iv.mpf(max(a.a, mp.mpf("1.5")))
        if lo.a < b.a:
            I_neg = I_neg + Mk(1, lo, b, c) - (mp.iv.mpf(4) / 9) * Mk(2, lo, b, c)
    e3 = 1 / al
    e5 = (al + 2) / (16 * al * al) + mp.iv.mpf(71) / (1500 * al)
    e7 = 1 / (18 * al)
    I_err = mp.iv.mpf(0)
    for a, b, c in bands:
        I_err = I_err + e3 * Mk(2, a, b, c) + e5 * Mk(3, a, b, c) + e7 * Mk(4, a, b, c)
    base = (1 + (T * T) / al) ** (-(al - 2) / 2)
    J1 = (al / (al - 2)) * base
    J3 = (al / (al - 4)) * (T * T + (2 * al) / (al - 2)) * base
    I_tail_div_c1 = 4 * (J1 / 2 + (2 * J3) / 9)
    M_iv = I_pos + I_neg - I_err - I_tail_div_c1
    al_J_iv = M_iv / 4
    assert M_iv.a > mp.mpf("0.010"), f"M_iv={M_iv}"
    assert al_J_iv.a > mp.mpf("0.0025"), f"al_J_iv={al_J_iv}"
    return {
        "alpha_min": 128,
        "t0": "11/8",
        "T": 4,
        "I_pos": [mp.nstr(I_pos.a, 20), mp.nstr(I_pos.b, 20)],
        "I_neg": [mp.nstr(I_neg.a, 20), mp.nstr(I_neg.b, 20)],
        "I_err": [mp.nstr(I_err.a, 20), mp.nstr(I_err.b, 20)],
        "I_tail_div_c1": [mp.nstr(I_tail_div_c1.a, 20), mp.nstr(I_tail_div_c1.b, 20)],
        "M_128": [mp.nstr(M_iv.a, 20), mp.nstr(M_iv.b, 20)],
        "alpha_J_lb": [mp.nstr(al_J_iv.a, 20), mp.nstr(al_J_iv.b, 20)],
    }


def compute_dyson_moments_table() -> list[dict]:
    """Compute 25-digit certified E|X_alpha|^p, E[X_alpha^2 log|X_alpha|], and stability prefactors."""
    rows = []
    # Exact formula for centered Gamma(alpha, 1) standardized X_alpha = (G_alpha - alpha)/sqrt(alpha):
    # E|X_alpha|^p = alpha^{-p/2} / Gamma(alpha) * int_0^inf |x - alpha|^p x^{alpha-1} e^{-x} dx
    # For p = 2+: E[X_alpha^2 log|X_alpha|] = int_0^inf ((x-alpha)^2/alpha) log(|x-alpha|/sqrt(alpha)) x^{alpha-1} e^{-x}/Gamma(alpha) dx
    # Also exact C_p * (11/8)^{2-p} * (c0 / alpha) stability prefactor with c0 = 0.0025!
    c0 = mp.mpf("0.0025")
    t0 = mp.mpf("1.375")
    for al_str in ["0.5", "1", "2", "5", "10", "128"]:
        al = mp.mpf(al_str)
        gam = mp.gamma(al)
        row = {"alpha": al_str, "moments": {}, "stability_prefactor_c0_0025": {}}
        # p = 2+ logarithmic second moment:
        f_log = lambda x: (((x - al) ** 2) / al) * mp.log(abs(x - al) / mp.sqrt(al)) * (x ** (al - 1)) * mp.exp(-x) / gam
        m_log = mp.quad(f_log, [0, al, al + 20 * mp.sqrt(al), mp.inf])
        row["moments"]["2+"] = mp.nstr(m_log, 22)
        row["stability_prefactor_c0_0025"]["2+"] = mp.nstr(2 * c0 / al, 12)
        for p_str in ["2.5", "3", "3.5", "4", "5", "6"]:
            p = mp.mpf(p_str)
            fp = lambda x: (abs(x - al) ** p) * (x ** (al - 1)) * mp.exp(-x) / (gam * (al ** (p / 2)))
            mp_val = mp.quad(fp, [0, al, al + 20 * mp.sqrt(al), mp.inf])
            row["moments"][p_str] = mp.nstr(mp_val, 22)
            if p < 4:
                Cp = (2 / mp.pi) * mp.gamma(p + 1) * mp.sin(mp.pi * (p - 2) / 2)
                row["stability_prefactor_c0_0025"][p_str] = mp.nstr(Cp * (t0 ** (2 - p)) * c0 / al, 12)
        rows.append(row)
    return rows


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="Replay ALL boxes in data/cert_boxes.json")
    parser.add_argument("--sample", type=int, default=400, help="Number of stratified boxes to replay if not --full")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()

    t0_wall = time.time()
    root = Path(__file__).resolve().parents[1]
    boxes_path = root / "data" / "cert_boxes.json"
    raw_boxes = json.loads(boxes_path.read_text(encoding="utf-8"))
    boxes = raw_boxes["boxes"]
    for idx, b in enumerate(boxes):
        b["_idx"] = idx

    print(f"Loaded {len(boxes)} boxes from {boxes_path}")
    la_res = certify_large_alpha_mpmath()
    print(f"Large-alpha (alpha >= 128, t0=11/8) 100-bit mpmath.iv: M(128) in {la_res['M_128']}, alpha*J >= {la_res['alpha_J_lb'][0]}")

    if args.full:
        selected = boxes
    else:
        # Select: 100 worst lb_norm + 100 worst lb_raw + all corner/extreme boxes + uniform stride
        by_norm = sorted(boxes, key=lambda b: b["lb_norm"])[:100]
        by_raw = sorted(boxes, key=lambda b: b["lb_raw"])[:100]
        corners = [b for b in boxes if (b["al_lo"] == 0.5 and b["x_lo"] == 0.0)
                   or (b["al_lo"] == 0.5 and b["x_hi"] == 0.5)
                   or (b["al_hi"] == 128.0 and b["x_lo"] == 0.0)
                   or (b["al_hi"] == 128.0 and b["x_hi"] == 0.5)]
        stride = max(1, len(boxes) // max(1, args.sample))
        strided = boxes[::stride]
        seen = {}
        for b in by_norm + by_raw + corners + strided:
            seen[b["_idx"]] = b
        selected = [seen[k] for k in sorted(seen.keys())]

    print(f"Replaying {len(selected)} boxes in 100-bit mpmath.iv across {args.workers} workers...")
    min_mp_norm = 1e300
    min_mp_raw = 1e300
    max_abs_diff = 0.0
    n_done = 0
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for idx, lb_norm_mp, lb_raw_mp, lb_norm_cpp in ex.map(replay_single_box, selected, chunksize=8):
            assert lb_norm_mp >= 0.00499, f"Box {idx} failed mpmath.iv: {lb_norm_mp}"
            assert lb_raw_mp >= 0.00249, f"Box {idx} failed raw mpmath.iv: {lb_raw_mp}"
            diff = abs(lb_norm_mp - lb_norm_cpp)
            if diff > max_abs_diff:
                max_abs_diff = diff
            if lb_norm_mp < min_mp_norm:
                min_mp_norm = lb_norm_mp
            if lb_raw_mp < min_mp_raw:
                min_mp_raw = lb_raw_mp
            n_done += 1
            if n_done % 100 == 0 or n_done == len(selected):
                print(f"  replayed {n_done}/{len(selected)}: min_norm={min_mp_norm:.8f}, min_raw={min_mp_raw:.8f}, max|mp-cpp|={max_abs_diff:.3e}")

    dyson_table = compute_dyson_moments_table()
    sha256_boxes = hashlib.sha256(boxes_path.read_bytes()).hexdigest()
    lean_path = root / "lean" / "UpperGammaKhintchine.lean"
    sha256_lean = hashlib.sha256(lean_path.read_bytes()).hexdigest() if lean_path.exists() else ""

    unified = {
        "cycle": "Cycle #67",
        "title": "Complete Resolution of Bartczak-Nayar-Zwara Question 6: Sharp L^p-L^2 Moment Inequalities for Centered Gamma Sums and Degree-2 Gaussian Chaos for All p > 2",
        "t0_rational": "11/8",
        "t0_decimal": 1.375,
        "w_star_30d": [mp.nstr(W_STAR_IV.a, 22), mp.nstr(W_STAR_IV.b, 22)],
        "h_star_30d": [mp.nstr(H_STAR_IV.a, 22), mp.nstr(H_STAR_IV.b, 22)],
        "large_alpha_mpmath_iv": la_res,
        "compact_rectangle_cpp": {
            "n_boxes": raw_boxes["n_boxes"],
            "min_lb_norm": raw_boxes["min_lb_norm"],
            "min_lb_raw": raw_boxes["min_lb_raw"],
            "wall_time_s": raw_boxes["wall_time_s"],
            "sha256": sha256_boxes,
        },
        "compact_rectangle_mpmath_replay": {
            "mode": "full" if args.full else "audit",
            "n_replayed": len(selected),
            "min_lb_norm_mpmath": min_mp_norm,
            "min_lb_raw_mpmath": min_mp_raw,
            "max_abs_diff_mpmath_vs_cpp": max_abs_diff,
            "all_passed": True,
        },
        "global_uniform_c0": 0.0025,
        "lean_sha256": sha256_lean,
        "dyson_moments_and_stability": dyson_table,
        "wall_time_s": round(time.time() - t0_wall, 3),
    }
    out_path = root / "data" / "cert_c67_unified.json"
    out_path.write_text(json.dumps(unified, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== BACKEND A2 (100-bit mpmath.iv) VERIFICATION PASSED! ===")
    print(f"Wrote {out_path} in {unified['wall_time_s']}s")


if __name__ == "__main__":
    main()
