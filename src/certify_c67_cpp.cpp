// Rigorous C++17 IEEE-754 Hardware Directed-Rounding Interval Certifier (Backend A1)
// Cycle #67: Complete Resolution of Bartczak-Nayar-Zwara Question 6 & Pang (2026) Open Problem
//
// ZERO external libm transcendental calls: every transcendental (sqrt, exp, log, atan, sin, cos, pow)
// is evaluated via self-contained range reduction + Taylor series using ONLY the five IEEE-754-2008
// hardware correctly-rounded primitives (+, -, *, /, std::sqrt) under FE_UPWARD, with proven
// explicit Lagrange / alternating remainder bounds (<= 1e-16, enclosed by +/- 1e-15).
//
// Certifies across the ENTIRE dyadic compact rectangle [1/2, 128] x [0, 1/2]:
//   alpha * J_{11/8}(alpha, x) / (1 - x) >= c_norm > 0,
// hence alpha * J_{11/8}(alpha, x) >= (1 - x) * c_norm >= (1/2) * c_norm > 0,
// where J_{11/8}(alpha, x) = int_0^inf tilde_D_{alpha, x}(t) / (x * t^3) dt
// with exact dyadic threshold t_0 = 11/8 = 1.375.
//
// Key algebraic cancellations (ZERO alpha-wrapping AND ZERO x-wrapping!):
//   1. Factoring (1 - x) cancels (1 - x) identically from Term A!
//   2. Exact polynomial identity 1 - ((1-x)^{3/2} - x^{3/2})^2 = x*(1-x)*(3 + 2*sqrt(x*(1-x)))
//      cancels x*(1 - x) identically from Term B!
//   3. Exact affine phase-locking s = sqrt(alpha)*t - (pi/2)*alpha eliminates high-frequency
//      cos(theta_1) wrapping for t in [6, T] at small alpha!
//
// Compile & run:
//   g++ -O3 -std=c++17 -frounding-math -fno-fast-math -fopenmp src/certify_c67_cpp.cpp -o certify_c67_cpp
//   ./certify_c67_cpp data/cert_boxes.json

#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <omp.h>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    explicit Iv(double x) : lo(x), hi(x) {}
    Iv(double a, double b) : lo(a), hi(b) {}
};

// All operations assume FE_UPWARD is active in the current thread!
inline double add_dn(double a, double b) { return -((-a) + (-b)); }
inline double add_up(double a, double b) { return a + b; }
inline double sub_dn(double a, double b) { return -((-a) + b); }
inline double sub_up(double a, double b) { return a + (-b); }
inline double mul_dn(double a, double b) { return -((-a) * b); }
inline double mul_up(double a, double b) { return a * b; }
inline double div_dn(double a, double b) { return -((-a) / b); }
inline double div_up(double a, double b) { return a / b; }

inline Iv operator+(Iv x, Iv y) { return Iv(add_dn(x.lo, y.lo), add_up(x.hi, y.hi)); }
inline Iv operator-(Iv x, Iv y) { return Iv(sub_dn(x.lo, y.hi), sub_up(x.hi, y.lo)); }
inline Iv operator-(Iv x) { return Iv(-x.hi, -x.lo); }
inline Iv operator*(Iv x, Iv y) {
    double p1 = mul_dn(x.lo, y.lo), p2 = mul_dn(x.lo, y.hi), p3 = mul_dn(x.hi, y.lo), p4 = mul_dn(x.hi, y.hi);
    double q1 = mul_up(x.lo, y.lo), q2 = mul_up(x.lo, y.hi), q3 = mul_up(x.hi, y.lo), q4 = mul_up(x.hi, y.hi);
    return Iv(std::min({p1, p2, p3, p4}), std::max({q1, q2, q3, q4}));
}
inline Iv operator/(Iv x, Iv y) {
    assert(y.lo > 0.0 || y.hi < 0.0);
    double p1 = div_dn(x.lo, y.lo), p2 = div_dn(x.lo, y.hi), p3 = div_dn(x.hi, y.lo), p4 = div_dn(x.hi, y.hi);
    double q1 = div_up(x.lo, y.lo), q2 = div_up(x.lo, y.hi), q3 = div_up(x.hi, y.lo), q4 = div_up(x.hi, y.hi);
    return Iv(std::min({p1, p2, p3, p4}), std::max({q1, q2, q3, q4}));
}
inline Iv iv_sqr(Iv x) {
    if (x.lo <= 0.0 && x.hi >= 0.0) {
        return Iv(0.0, std::max(mul_up(x.lo, x.lo), mul_up(x.hi, x.hi)));
    }
    double a = mul_dn(x.lo, x.lo), b = mul_dn(x.hi, x.hi);
    double c = mul_up(x.lo, x.lo), d = mul_up(x.hi, x.hi);
    return Iv(std::min(a, b), std::max(c, d));
}
inline Iv iv_cube(Iv x) {
    return Iv(mul_dn(mul_dn(x.lo, x.lo), x.lo), mul_up(mul_up(x.hi, x.hi), x.hi));
}

// Exact bit-level 53-bit IEEE-754 enclosures (hex floats: zero decimal parsing error)
static const Iv LN2_IV(0x1.62e42fefa39efp-1, 0x1.62e42fefa39f0p-1);
static const Iv PI_IV(0x1.921fb54442d18p+1, 0x1.921fb54442d19p+1);
static const Iv TWO_PI_IV(0x1.921fb54442d18p+2, 0x1.921fb54442d19p+2);
static const Iv HALF_PI_IV(0x1.921fb54442d18p+0, 0x1.921fb54442d19p+0);
static const double T0_EXACT = 1.375; // Exact dyadic 11/8

inline double make_pow2(long long k) {
    assert(k >= -1022 && k <= 1023);
    uint64_t bits = static_cast<uint64_t>(k + 1023) << 52;
    double res;
    std::memcpy(&res, &bits, sizeof(double));
    return res;
}

inline Iv iv_sqrt(Iv x) {
    double a = std::max(0.0, x.lo), b = std::max(0.0, x.hi);
    double r_lo = (a == 0.0) ? 0.0 : div_dn(a, std::sqrt(a));
    double r_hi = (b == 0.0) ? 0.0 : std::sqrt(b);
    return Iv(r_lo, r_hi);
}

inline Iv iv_exp_pt(double x) {
    if (x < -700.0) return Iv(0.0, 1e-300);
    assert(x <= 700.0);
    long long k = static_cast<long long>(std::floor(x * 1.4426950408889634 + 0.5));
    Iv r = Iv(x) - Iv(static_cast<double>(k)) * LN2_IV;
    assert(r.lo >= -0.45 && r.hi <= 0.45);
    Iv s(1.0);
    for (int j = 15; j >= 1; --j) {
        s = Iv(1.0) + (r * s) / Iv(static_cast<double>(j));
    }
    s = s + Iv(-1e-15, 1e-15);
    double p2 = make_pow2(k);
    return Iv(std::max(0.0, mul_dn(s.lo, p2)), mul_up(s.hi, p2));
}
inline Iv iv_exp(Iv x) {
    return Iv(iv_exp_pt(x.lo).lo, iv_exp_pt(x.hi).hi);
}

inline Iv iv_log_pt(double x) {
    assert(x > 0.0 && std::isfinite(x));
    long long k = 0;
    if (x < 0x1.0p-1000) {
        x = x * make_pow2(64);
        k -= 64;
    }
    uint64_t bits;
    std::memcpy(&bits, &x, sizeof(double));
    int raw_exp = static_cast<int>((bits >> 52) & 0x7FFULL);
    k += (raw_exp - 1023);
    uint64_t mant_bits = (bits & 0x000FFFFFFFFFFFFFULL) | (1023ULL << 52);
    double m;
    std::memcpy(&m, &mant_bits, sizeof(double));
    if (m > 1.4142135623730951) {
        m *= 0.5;
        k += 1;
    }
    Iv u = (Iv(m) - Iv(1.0)) / (Iv(m) + Iv(1.0));
    assert(u.lo >= -0.18 && u.hi <= 0.18);
    Iv w = iv_sqr(u);
    Iv poly(0.0);
    for (int j = 12; j >= 0; --j) {
        poly = poly * w + Iv(1.0) / Iv(static_cast<double>(2 * j + 1));
    }
    Iv log_m = Iv(2.0) * u * poly + Iv(-1e-15, 1e-15);
    return log_m + Iv(static_cast<double>(k)) * LN2_IV;
}
inline Iv iv_log(Iv x) {
    assert(x.lo > 0.0);
    return Iv(iv_log_pt(x.lo).lo, iv_log_pt(x.hi).hi);
}

inline Iv iv_atan_unit_iv(Iv t) {
    Iv t1 = t / (Iv(1.0) + iv_sqrt(Iv(1.0) + iv_sqr(t)));
    Iv t2 = t1 / (Iv(1.0) + iv_sqrt(Iv(1.0) + iv_sqr(t1)));
    assert(t2.lo >= 0.0 && t2.hi <= 0.205);
    Iv w = iv_sqr(t2);
    Iv poly(0.0);
    for (int j = 12; j >= 0; --j) {
        Iv term = Iv(1.0) / Iv(static_cast<double>(2 * j + 1));
        if (j % 2 == 1) term = -term;
        poly = poly * w + term;
    }
    return Iv(4.0) * (t2 * poly + Iv(-1e-15, 1e-15));
}
inline Iv iv_atan_pt(double x) {
    if (x < 0.0) return -iv_atan_pt(-x);
    if (x == 0.0) return Iv(0.0);
    if (x <= 1.0) return iv_atan_unit_iv(Iv(x));
    return HALF_PI_IV - iv_atan_unit_iv(Iv(1.0) / Iv(x));
}
inline Iv iv_atan(Iv x) {
    return Iv(iv_atan_pt(x.lo).lo, iv_atan_pt(x.hi).hi);
}

inline Iv iv_pow(Iv base, Iv expon) {
    return iv_exp(expon * iv_log(base));
}

inline std::pair<Iv, Iv> iv_sincos_pt(double x) {
    long long q = static_cast<long long>(std::floor(x * 0.63661977236758138 + 0.5));
    Iv r = Iv(x) - Iv(static_cast<double>(q)) * HALF_PI_IV;
    assert(r.lo >= -0.85 && r.hi <= 0.85);
    Iv w = iv_sqr(r);
    Iv c(1.0);
    for (int j = 9; j >= 1; --j) {
        c = Iv(1.0) - (w * c) / Iv(static_cast<double>((2 * j - 1) * (2 * j)));
    }
    c = c + Iv(-1e-15, 1e-15);
    Iv s(1.0);
    for (int j = 9; j >= 1; --j) {
        s = Iv(1.0) - (w * s) / Iv(static_cast<double>((2 * j) * (2 * j + 1)));
    }
    s = r * s + Iv(-1e-15, 1e-15);
    int quad = static_cast<int>(((q % 4) + 4) % 4);
    Iv cs, sn;
    if (quad == 0) { cs = c; sn = s; }
    else if (quad == 1) { cs = -s; sn = c; }
    else if (quad == 2) { cs = -c; sn = -s; }
    else { cs = s; sn = -c; }
    cs.lo = std::max(-1.0, cs.lo); cs.hi = std::min(1.0, cs.hi);
    sn.lo = std::max(-1.0, sn.lo); sn.hi = std::min(1.0, sn.hi);
    return {sn, cs};
}
inline Iv iv_cos_pt(double x) { return iv_sincos_pt(x).second; }
inline Iv iv_sin_pt(double x) { return iv_sincos_pt(x).first; }

inline bool contains_shifted_multiple(double a, double b, Iv shift, Iv period) {
    if (sub_up(b, a) >= period.lo) return true;
    Iv k_iv = (Iv(a, b) - shift) / period;
    long long k0 = static_cast<long long>(std::floor(k_iv.lo)) - 1;
    long long k1 = static_cast<long long>(std::ceil(k_iv.hi)) + 1;
    for (long long k = k0; k <= k1; ++k) {
        Iv pt = shift + Iv(static_cast<double>(k)) * period;
        if (pt.hi >= a && pt.lo <= b) return true;
    }
    return false;
}

inline Iv iv_cos(Iv x) {
    if (sub_up(x.hi, x.lo) >= TWO_PI_IV.lo) return Iv(-1.0, 1.0);
    Iv ca = iv_cos_pt(x.lo);
    Iv cb = iv_cos_pt(x.hi);
    double lo = std::min(ca.lo, cb.lo);
    double hi = std::max(ca.hi, cb.hi);
    if (contains_shifted_multiple(x.lo, x.hi, Iv(0.0), TWO_PI_IV)) hi = 1.0;
    if (contains_shifted_multiple(x.lo, x.hi, PI_IV, TWO_PI_IV)) lo = -1.0;
    return Iv(lo, hi);
}

inline Iv iv_sin(Iv x) {
    if (sub_up(x.hi, x.lo) >= TWO_PI_IV.lo) return Iv(-1.0, 1.0);
    Iv sa = iv_sin_pt(x.lo);
    Iv sb = iv_sin_pt(x.hi);
    double lo = std::min(sa.lo, sb.lo);
    double hi = std::max(sa.hi, sb.hi);
    if (contains_shifted_multiple(x.lo, x.hi, HALF_PI_IV, TWO_PI_IV)) hi = 1.0;
    if (contains_shifted_multiple(x.lo, x.hi, Iv(3.0) * HALF_PI_IV, TWO_PI_IV)) lo = -1.0;
    return Iv(lo, hi);
}

static Iv W_STAR_IV;
static Iv H_STAR_IV;

void init_w_star() {
    double w_lo = 1.51499460603;
    double w_hi = 1.51499460605;
    auto eta = [](Iv w) {
        Iv w2 = iv_sqr(w);
        return Iv(2.0) * iv_atan(w) - (w * (Iv(2.0) + w2)) / (Iv(1.0) + w2);
    };
    assert(eta(Iv(w_lo)).lo > 0.0);
    assert(eta(Iv(w_hi)).hi < 0.0);
    W_STAR_IV = Iv(w_lo, w_hi);
    H_STAR_IV = (W_STAR_IV - iv_atan(W_STAR_IV)) / iv_sqr(W_STAR_IV);
}

inline Iv h_hat_iv(Iv w) {
    double a = w.lo, b = w.hi;
    double lo = 0.0, hi = 0.0;
    if (a <= 0.0) {
        lo = 0.0;
    } else if (a >= W_STAR_IV.hi) {
        lo = H_STAR_IV.lo;
    } else if (a < 1e-4) {
        Iv ai(a);
        lo = std::max(0.0, (ai / Iv(3.0) - iv_cube(ai) / Iv(5.0)).lo);
    } else {
        Iv ai(a);
        lo = std::max(0.0, ((ai - iv_atan(ai)) / iv_sqr(ai)).lo);
    }
    if (b <= 0.0) {
        hi = 0.0;
    } else if (b >= W_STAR_IV.lo) {
        hi = H_STAR_IV.hi;
    } else if (b < 1e-4) {
        hi = (Iv(b) / Iv(3.0)).hi;
    } else {
        Iv bi(b);
        hi = std::min(((bi - iv_atan(bi)) / iv_sqr(bi)).hi, H_STAR_IV.hi);
    }
    return Iv(lo, hi);
}

inline Iv g_iv(Iv w) {
    double a = w.lo, b = w.hi;
    double lo = 0.0, hi = 0.0;
    if (a <= 0.0) {
        lo = 0.0;
    } else if (a < 1e-4) {
        Iv ai(a);
        Iv a3 = iv_cube(ai);
        Iv a5 = a3 * iv_sqr(ai);
        lo = std::max(0.0, (a3 / Iv(3.0) - a5 / Iv(5.0)).lo);
    } else {
        Iv ai(a);
        lo = std::max(0.0, (ai - iv_atan(ai)).lo);
    }
    if (b <= 0.0) {
        hi = 0.0;
    } else if (b < 1e-4) {
        Iv bi(b);
        hi = (iv_cube(bi) / Iv(3.0)).hi;
    } else {
        Iv bi(b);
        hi = (bi - iv_atan(bi)).hi;
    }
    return Iv(lo, hi);
}

// Core evaluator: rigorous LOWER bound on alpha * (Re phi_{e1}(t) - Re phi_a(t)) / (x * (1 - x) * t^4)
// Factoring (1 - x) eliminates x-wrapping completely from Term A AND (via the exact identity
// 1 - ((1-x)^{3/2} - x^{3/2})^2 = x*(1-x)*(3 + 2*sqrt(x*(1-x)))) from Term B!
double alpha_norm_div_xt4_lb(Iv al_iv, Iv x_iv, Iv t_iv, const Iv* th1_override = nullptr) {
    Iv r_iv = iv_sqrt(Iv(1.0) - x_iv);
    Iv s_iv = iv_sqrt(x_iv);
    Iv sqrt_al = iv_sqrt(al_iv);
    Iv v_iv = t_iv / sqrt_al;
    Iv v2 = iv_sqr(v_iv);
    Iv one_p_v2 = Iv(1.0) + v2;

    double al_lo = al_iv.lo, al_hi = al_iv.hi;
    double t_lo = t_iv.lo, t_hi = t_iv.hi;
    double x_lo = x_iv.lo, x_hi = x_iv.hi;
    double one_m_x_lo = sub_dn(1.0, x_hi); // >= 0.5

    Iv mod_lo_iv = iv_pow(Iv(1.0) + iv_sqr(Iv(t_hi)) / Iv(al_hi), Iv(mul_dn(-0.5, al_hi), mul_up(-0.5, al_hi)));
    Iv mod_hi_iv = (t_lo == 0.0) ? Iv(1.0) : iv_pow(Iv(1.0) + iv_sqr(Iv(t_lo)) / Iv(al_lo), Iv(mul_dn(-0.5, al_lo), mul_up(-0.5, al_lo)));
    Iv mod_e1(mod_lo_iv.lo, mod_hi_iv.hi);

    Iv tlo2 = iv_sqr(Iv(t_lo)), thi2 = iv_sqr(Iv(t_hi));
    Iv tlo4 = iv_sqr(tlo2), thi4 = iv_sqr(thi2);
    double W_lo = std::max(0.0, (Iv(x_lo) * Iv(1.0 - x_lo) * tlo4 / (Iv(al_hi) * (Iv(al_hi) + tlo2))).lo);
    double W_hi = (Iv(x_hi) * Iv(1.0 - x_hi) * thi4 / (Iv(al_lo) * (Iv(al_lo) + thi2))).hi;

    double F_hi_ub = (W_lo == 0.0) ? 1.0 : iv_pow(Iv(1.0) + Iv(W_lo), Iv(mul_dn(-0.5, al_lo), mul_up(-0.5, al_lo))).hi;
    double exp_arg_hi = (Iv(x_hi) * thi4 / (Iv(2.0) * (Iv(al_lo) + thi2))).hi;
    double F_lo_lb = iv_exp_pt(-exp_arg_hi).lo;
    Iv F_iv(F_lo_lb, F_hi_ub);

    // Normalized Term A: alpha * (1 - F) / (x * (1 - x) * t^4) in [An_lo, An_hi]:
    //   Lower bound uses F <= F_hi: R(al, W) / (2 * (1 + t^2/al))   <-- (1 - x) CANCELS IDENTICALLY!!
    //   Upper bound uses F >= F_lo: 1 / (2 * (1 - x_hi) * (1 + t^2/al))
    double R_lo = 1.0;
    if (W_hi > 0.0) {
        Iv half_al_hi = Iv(0.5) * Iv(al_hi);
        Iv num = Iv(1.0) - iv_pow(Iv(1.0) + Iv(W_hi), -half_al_hi);
        R_lo = std::max(0.0, (num / (half_al_hi * Iv(W_hi))).lo);
    }
    double An_base_lo = (Iv(1.0) / (Iv(2.0) * (Iv(1.0) + thi2 / Iv(al_lo)))).lo;
    double An_base_hi = (Iv(1.0) / (Iv(2.0) * Iv(one_m_x_lo) * (Iv(1.0) + tlo2 / Iv(al_hi)))).hi;
    Iv An_iv(mul_dn(R_lo, An_base_lo), An_base_hi);

    Iv th1 = th1_override ? (*th1_override) : (al_iv * g_iv(v_iv));
    Iv sv = s_iv * v_iv;
    Iv hhat = h_hat_iv(sv);
    Iv ph_rest = al_iv * x_iv * v2 * hhat;

    Iv r2 = iv_sqr(r_iv);
    Iv one_p_r = Iv(1.0) + r_iv;
    Iv one_p_r2v2 = Iv(1.0) + r2 * v2;
    double sdg_lo = (r2 / (one_p_r * one_p_r2v2)).lo;
    double sdg_hi_1 = (Iv(1.0) / (one_p_r * one_p_v2)).hi;
    double sdg_hi_2 = ((Iv(1.0) + r_iv + r2) / (Iv(3.0) * one_p_r * one_p_r2v2)).hi;
    double sdg_hi = std::min(sdg_hi_1, sdg_hi_2);

    Iv ph1;
    if (th1_override) {
        Iv t3_div_sal = (t_iv * iv_sqr(t_iv)) / sqrt_al;
        Iv dth = x_iv * t3_div_sal * Iv(sdg_lo, sdg_hi);
        ph1 = Iv(std::max(0.0, (th1 - dth).lo), std::max(0.0, (th1 - dth).hi));
    } else {
        ph1 = al_iv * g_iv(r_iv * v_iv);
    }

    Iv phi_lo_iv(std::max(0.0, (ph1 - ph_rest).lo), std::max(0.0, (ph1 - ph_rest).hi));
    Iv phi_hi_iv = ph1 + ph_rest;

    double spr_hi = (s_iv / Iv(3.0)).hi;
    if (t_lo > 0.0) {
        spr_hi = std::min(spr_hi, (sqrt_al * hhat / t_iv).hi);
    }
    double v_lo = v_iv.lo;
    double gv_div_v3_ub = (v_lo > 1e-4) ? (g_iv(Iv(v_lo)) / iv_cube(Iv(v_lo))).hi : div_up(1.0, 3.0);
    double sd_lo_ub = add_up(sdg_hi, spr_hi);
    if (x_lo > 0.0) {
        sd_lo_ub = std::min(sd_lo_ub, div_up(gv_div_v3_ub, x_lo));
    }
    double sd_hi_ub = std::max(0.0, sub_up(spr_hi, sdg_lo));

    Iv u_left(phi_lo_iv.lo, std::max(phi_lo_iv.hi, th1.hi));
    Iv u_right(std::min(th1.lo, phi_hi_iv.lo), phi_hi_iv.hi);

    // Normalized upper bound Bn_ub on alpha * (c_bar - cos(th1)) / (x * (1 - x) * t^4):
    double Bn_ub = 0.0;
    if (!th1_override && add_up(phi_lo_iv.lo, phi_hi_iv.hi) <= TWO_PI_IV.lo && phi_lo_iv.lo <= PI_IV.lo) {
        double u_half_lo = mul_dn(0.5, add_dn(th1.lo, phi_lo_iv.lo));
        double u_half_hi = mul_up(0.5, add_up(th1.hi, phi_lo_iv.hi));
        double sinc_ub = 1.0;
        if (u_half_lo > 1e-4 && u_half_lo <= PI_IV.lo && u_half_hi <= TWO_PI_IV.lo) {
            sinc_ub = (iv_sin_pt(u_half_lo) / Iv(u_half_lo)).hi;
        }
        // Method 1 (boxwise factored bound, divided by 1 - x_hi):
        double q_ub = std::max(0.0, (iv_cube(r_iv) - iv_cube(s_iv)).hi);
        double s_phi_lo_t3_ub = 0.0;
        if (sv.hi <= W_STAR_IV.lo) {
            Iv sv_lo2 = iv_sqr(Iv(mul_dn(s_iv.lo, v_lo)));
            s_phi_lo_t3_ub = (Iv(q_ub) / (Iv(3.0) * (Iv(1.0) + sv_lo2))).hi;
        } else {
            s_phi_lo_t3_ub = (iv_cube(Iv(r_iv.hi)) * Iv(gv_div_v3_ub)).hi;
        }
        double s_half_div_t_ub = (Iv(sinc_ub) * (Iv(gv_div_v3_ub) + Iv(s_phi_lo_t3_ub)) * thi2 * Iv(0.5)).hi;
        if (t_lo > 0.0) {
            double sin_left_ub = std::max(0.0, iv_sin(u_left).hi);
            s_half_div_t_ub = std::min(s_half_div_t_ub, (iv_sqrt(Iv(al_hi)) * Iv(sin_left_ub) / Iv(t_lo)).hi);
        }
        double Bn_box = div_up(mul_up(s_half_div_t_ub, sd_lo_ub), one_m_x_lo);

        // Method 2 (EXACT x-free algebraic identity bound when sv.hi <= W_STAR_IV.lo!):
        //   alpha*(th1^2 - phi_lo^2)/(2*x*(1-x)*t^4)
        //     <= (3 + 2*sqrt(x_hi*(1-x_hi)))/18 * t^2 + x_hi^{5/2} / (15 * (1 - x_hi) * al_lo) * t^4
        Bn_ub = Bn_box;
        if (sv.hi <= W_STAR_IV.lo) {
            Iv x1mx_hi = Iv(x_hi) * Iv(1.0 - x_hi);
            Iv lead = ((Iv(3.0) + Iv(2.0) * iv_sqrt(x1mx_hi)) / Iv(18.0)) * thi2;
            Iv x_hi_52 = iv_sqr(Iv(x_hi)) * iv_sqrt(Iv(x_hi));
            Iv rem = (x_hi_52 / (Iv(15.0) * Iv(one_m_x_lo) * Iv(al_lo))) * thi4;
            double Bn_id = (Iv(sinc_ub) * (lead + rem)).hi;
            Bn_ub = std::min(Bn_ub, Bn_id);
        }
    } else {
        double sin_left_pos = std::max(0.0, iv_sin(u_left).hi);
        double neg_sin_right_pos = std::max(0.0, (-iv_sin(u_right)).hi);
        double b_left = (iv_sqrt(Iv(al_hi)) * Iv(sin_left_pos) * Iv(sd_lo_ub) / Iv(t_lo)).hi;
        double b_right = (iv_sqrt(Iv(al_hi)) * Iv(neg_sin_right_pos) * Iv(sd_hi_ub) / Iv(t_lo)).hi;
        Bn_ub = div_up(std::max(b_left, b_right), one_m_x_lo);
    }

    Iv cos_th1 = iv_cos(th1);
    double m1b_lb = (mod_e1 * (An_iv * cos_th1 - F_iv * Iv(0.0, Bn_ub))).lo;

    double m1a_lb = -1e300;
    if (phi_lo_iv.hi <= PI_IV.lo) {
        double c_lb = iv_cos_pt(phi_lo_iv.hi).lo;
        double Ac_lb = std::min(mul_dn(An_iv.lo, c_lb), mul_dn(An_iv.hi, c_lb));
        double inner_lo = sub_dn(Ac_lb, Bn_ub);
        m1a_lb = (inner_lo >= 0.0) ? mul_dn(mod_e1.lo, inner_lo) : mul_dn(mod_e1.hi, inner_lo);
    }

    double best_lb = std::max(m1a_lb, m1b_lb);

    if (x_lo > 0.0 && t_lo > 0.0) {
        double c_bar_ub = iv_cos(Iv(phi_lo_iv.lo, phi_hi_iv.hi)).hi;
        double F_c_ub = (c_bar_ub >= 0.0) ? mul_up(F_hi_ub, c_bar_ub) : mul_up(F_lo_lb, c_bar_ub);
        Iv diff_iv = cos_th1 - Iv(F_c_ub);
        Iv denom = x_iv * (Iv(1.0) - x_iv) * iv_sqr(iv_sqr(t_iv));
        double m2_lb = (al_iv * mod_e1 * diff_iv / denom).lo;
        best_lb = std::max(best_lb, m2_lb);
    }
    return best_lb;
}

inline double alpha_norm_div_x_lb(Iv al_iv, Iv x_iv, Iv t_iv, const Iv* th1_override = nullptr) {
    double lb_t4 = alpha_norm_div_xt4_lb(al_iv, x_iv, t_iv, th1_override);
    return (lb_t4 >= 0.0) ? mul_dn(lb_t4, t_iv.lo) : mul_dn(lb_t4, t_iv.hi);
}

// Rigorous LOWER bound (negative) on alpha * int_T^inf min(0, Re phi_{e1}(t) - Re phi_a(t)) / (x*(1-x)*t^3) dt
double alpha_norm_tail_lb(Iv al_iv, Iv x_iv, double T_val) {
    double al_lo = al_iv.lo, al_hi = al_iv.hi;
    double one_m_x_lo = sub_dn(1.0, x_iv.hi);
    Iv T(T_val);
    Iv al0(al_lo), al1(al_hi);
    double r_lo = iv_sqrt(Iv(one_m_x_lo)).lo;

    Iv al0_pow = iv_pow(al0, Iv(0.5) * al0);
    Iv T_m_al0 = iv_pow(T, -al0);

    double t1_ub = ((al1 / (Iv(2.0) * al0)) * al0_pow * T_m_al0).hi;
    double t2_ub = ((al1 * iv_sqrt(al1) / (Iv(1.0 + r_lo) * (al0 + Iv(1.0)))) * al0_pow * T_m_al0 / T).hi;

    double t3_hstar = ((al1 / al0) * Iv(H_STAR_IV.hi) * al0_pow * T_m_al0).hi;
    double t3_ub = t3_hstar;
    double x_hi = x_iv.hi;
    if (x_hi == 0.0) {
        t3_ub = 0.0;
    } else if (al_lo < 0.99) {
        Iv c_tx = iv_pow(Iv(6.0) * iv_sqrt(al0), Iv(1.0) / Iv(3.0));
        Iv part_a = iv_pow(c_tx, Iv(1.0) - al0) / (Iv(3.0) * iv_sqrt(al0) * (Iv(1.0) - al0));
        Iv part_b = (Iv(2.0) / (al0 + Iv(2.0))) * iv_pow(c_tx, -(al0 + Iv(2.0)));
        double t3_split = (al1 * al0_pow * (part_a + part_b) * iv_pow(Iv(x_hi), Iv(0.5) * al0)).hi;
        t3_ub = std::min(t3_hstar, t3_split);
    } else if (al_lo > 1.01) {
        Iv t3_s = al1 * al0_pow * (iv_sqrt(Iv(x_hi)) / (Iv(3.0) * iv_sqrt(al0))) * iv_pow(T, Iv(1.0) - al0) / (al0 - Iv(1.0));
        t3_ub = std::min(t3_hstar, t3_s.hi);
    }

    double tail_ub_xfree = add_up(add_up(t1_ub, t2_ub), t3_ub);

    if (al_lo > 4.1) {
        Iv base = iv_pow(Iv(1.0) + iv_sqr(T) / al0, Iv(-0.5) * (al0 - Iv(2.0)));
        Iv J1 = (al0 / (al0 - Iv(2.0))) * base;
        Iv J3 = (al0 / (al0 - Iv(4.0))) * (iv_sqr(T) + (Iv(2.0) * al0) / (al0 - Iv(2.0))) * base;
        double tail_quad = (Iv(0.5) * J1 + (Iv(2.0) / Iv(9.0)) * J3).hi;
        tail_ub_xfree = std::min(tail_ub_xfree, tail_quad);
    }

    double raw_tail = tail_ub_xfree;
    if (x_iv.lo > 0.0) {
        double tail_direct = (al1 * (Iv(2.0) / Iv(x_iv.lo)) * al0_pow * T_m_al0 / (iv_sqr(T) * (al0 + Iv(2.0)))).hi;
        raw_tail = std::min(raw_tail, tail_direct);
    }
    return -div_up(raw_tail, one_m_x_lo);
}

struct BoxResult {
    double al_lo, al_hi, x_lo, x_hi;
    double T_val;
    double lb_norm; // certified lower bound on alpha * J_{11/8}(alpha, x) / (1 - x)
    double lb_raw;  // certified lower bound on alpha * J_{11/8}(alpha, x) = (1 - x_hi) * lb_norm
    int depth;
};

double choose_T_val(double al_lo, double al_hi, double x_lo, double x_hi) {
    if (al_lo >= 32.0) return 4.5;
    if (al_lo >= 12.0) return 5.5;
    if (al_lo >= 4.2) return 7.0;
    Iv al_iv(al_lo, al_hi), x_iv(x_lo, x_hi);
    double target_tail = (x_hi <= 0.05) ? 0.015 : 0.008;
    static const double cands[] = {12.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0, 1024.0, 2048.0, 4096.0};
    for (double T : cands) {
        if (-alpha_norm_tail_lb(al_iv, x_iv, T) <= target_tail) return T;
    }
    return 4096.0;
}

double eval_box_norm_lb(double al_lo, double al_hi, double x_lo, double x_hi, double& T_used) {
    Iv al_iv(al_lo, al_hi);
    Iv x_iv(x_lo, x_hi);
    double T_val = choose_T_val(al_lo, al_hi, x_lo, x_hi);
    T_used = T_val;

    // 1. Positive region [0, 11/8]: 88 exact dyadic bins (dt = 1/64 = 0.015625)
    double I_pos = 0.0;
    const double dt_pos = 0.015625;
    for (int k = 0; k < 88; ++k) {
        double a = k * dt_pos, b = (k + 1) * dt_pos;
        double lb = alpha_norm_div_x_lb(al_iv, x_iv, Iv(a, b));
        I_pos = add_dn(I_pos, mul_dn(lb, dt_pos));
    }

    // 2. Direct t-variable negative region [11/8, T_split]:
    //    For small alpha with T_val > 12, switch to phase-locked s-variable at T_split = 8.0!
    double T_split = (T_val > 12.0) ? 8.0 : T_val;
    std::vector<double> pts;
    pts.push_back(T0_EXACT);
    auto push_seg = [&](double stop, double dt) {
        double cur = pts.back();
        if (stop <= cur) return;
        while (cur + dt < stop - 1e-12) { cur += dt; pts.push_back(cur); }
        pts.push_back(stop);
    };
    push_seg(std::min(T_split, 4.5), 0.03125);
    push_seg(std::min(T_split, 8.0), 0.0625);
    push_seg(T_split, 0.125);

    double I_neg = 0.0;
    for (size_t k = 0; k + 1 < pts.size(); ++k) {
        double a = pts[k], b = pts[k + 1];
        double dt = sub_up(b, a);
        double lb = alpha_norm_div_x_lb(al_iv, x_iv, Iv(a, b));
        if (lb < 0.0) I_neg = add_dn(I_neg, mul_dn(lb, dt));
    }

    // 3. Phase-locked affine change of variable s = sqrt(al)*t - (pi/2)*al on [T_split, T_val]
    if (T_val > T_split) {
        Iv sqrt_al = iv_sqrt(al_iv);
        double s_lo_all = (iv_sqrt(Iv(al_lo)) * Iv(T_split) - HALF_PI_IV * Iv(al_hi)).lo;
        double s_hi_all = (iv_sqrt(Iv(al_hi)) * Iv(T_val) - HALF_PI_IV * Iv(al_lo)).hi;
        double inv_sqrt_al_hi = (Iv(1.0) / iv_sqrt(Iv(al_lo))).hi;

        double cur_s = s_lo_all;
        while (cur_s < s_hi_all) {
            double ds = (cur_s < 32.0) ? 0.125 : ((cur_s < 128.0) ? 0.25 : 0.5);
            double next_s = std::min(s_hi_all, cur_s + ds);
            double width_s = sub_up(next_s, cur_s);
            Iv s_iv(cur_s, next_s);
            Iv num = s_iv + HALF_PI_IV * al_iv;
            if (num.lo > 0.0) {
                Iv t_iv = num / sqrt_al;
                Iv th1_locked = s_iv + al_iv * iv_atan(al_iv / num);
                double lb = alpha_norm_div_x_lb(al_iv, x_iv, t_iv, &th1_locked);
                if (lb < 0.0) {
                    I_neg = add_dn(I_neg, mul_dn(lb, mul_up(width_s, inv_sqrt_al_hi)));
                }
            }
            cur_s = next_s;
        }
    }

    double I_tail = alpha_norm_tail_lb(al_iv, x_iv, T_val);
    return add_dn(add_dn(I_pos, I_neg), I_tail);
}

int main(int argc, char** argv) {
    std::fesetround(FE_UPWARD);
    assert(std::fegetround() == FE_UPWARD);
    init_w_star();

    std::string out_path = (argc >= 2) ? argv[1] : "data/cert_boxes.json";
    double target_lb_norm = 0.005; // Guarantees alpha * J_{11/8} >= (1-x)*0.005 >= +0.0025 (> large-alpha 0.0023!)

    struct Task { double al_lo, al_hi, x_lo, x_hi; int depth; };
    std::vector<Task> work;

    // 1. High-alpha region [16, 128] x [0, 1/2]: minimal dyadic grid (exact identity cancels x!)
    std::vector<double> al_hi_grid = {16.0, 20.0, 24.0, 32.0, 40.0, 48.0, 64.0, 80.0, 96.0, 112.0, 128.0};
    std::vector<double> x_hi_grid = {0.0, 0.25, 0.5};
    for (size_t i = 0; i + 1 < al_hi_grid.size(); ++i) {
        for (size_t j = 0; j + 1 < x_hi_grid.size(); ++j) {
            work.push_back({al_hi_grid[i], al_hi_grid[i + 1], x_hi_grid[j], x_hi_grid[j + 1], 0});
        }
    }

    // 2. Mid-alpha region [4, 16] x [0, 1/2]: coarse dyadic grid
    std::vector<double> al_mid_grid = {4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 16.0};
    std::vector<double> x_mid_grid = {0.0, 0.25, 0.5};
    for (size_t i = 0; i + 1 < al_mid_grid.size(); ++i) {
        for (size_t j = 0; j + 1 < x_mid_grid.size(); ++j) {
            work.push_back({al_mid_grid[i], al_mid_grid[i + 1], x_mid_grid[j], x_mid_grid[j + 1], 0});
        }
    }

    // 3. Low-alpha region [0.5, 4] x [0, 1/2]: clean dyadic initial grid
    std::vector<double> al_lo_grid = {0.5, 0.5625, 0.625, 0.75, 1.0, 1.25, 1.5, 2.0, 2.5, 3.0, 4.0};
    std::vector<double> x_lo_grid = {
        0.0, 0.0000152587890625, 0.000244140625, 0.00390625, 0.03125, 0.125, 0.25, 0.375, 0.5
    }; // 0, 2^-16, 2^-12, 2^-8, 2^-5, 1/8, 1/4, 3/8, 1/2
    for (size_t i = 0; i + 1 < al_lo_grid.size(); ++i) {
        for (size_t j = 0; j + 1 < x_lo_grid.size(); ++j) {
            work.push_back({al_lo_grid[i], al_lo_grid[i + 1], x_lo_grid[j], x_lo_grid[j + 1], 0});
        }
    }

    std::vector<BoxResult> certified;
    std::vector<Task> failed;
    double t_start = omp_get_wtime();

    int wave = 0;
    while (!work.empty()) {
        ++wave;
        std::vector<BoxResult> wave_cert;
        std::vector<Task> next_work;

        #pragma omp parallel
        {
            std::fesetround(FE_UPWARD);
            assert(std::fegetround() == FE_UPWARD);
            std::vector<BoxResult> local_cert;
            std::vector<Task> local_next;
            std::vector<Task> local_fail;

            #pragma omp for schedule(dynamic, 1)
            for (size_t idx = 0; idx < work.size(); ++idx) {
                const Task& tk = work[idx];
                double T_used = 0.0;
                double lb_norm = eval_box_norm_lb(tk.al_lo, tk.al_hi, tk.x_lo, tk.x_hi, T_used);
                if (lb_norm >= target_lb_norm) {
                    double lb_raw = mul_dn(sub_dn(1.0, tk.x_hi), lb_norm);
                    local_cert.push_back({tk.al_lo, tk.al_hi, tk.x_lo, tk.x_hi, T_used, lb_norm, lb_raw, tk.depth});
                } else if (tk.depth >= 12) {
                    local_fail.push_back(tk);
                } else {
                    double al_rel = (tk.al_hi - tk.al_lo) / tk.al_lo;
                    double x_w = tk.x_hi - tk.x_lo;
                    bool split_al = (al_rel > 0.5 * x_w) || (tk.al_lo < 1.0 && al_rel > 0.02);
                    if (tk.x_lo == 0.0 && tk.x_hi > 1e-5 && al_rel <= 0.03) split_al = false;
                    if (split_al) {
                        double mid = 0.5 * (tk.al_lo + tk.al_hi);
                        local_next.push_back({tk.al_lo, mid, tk.x_lo, tk.x_hi, tk.depth + 1});
                        local_next.push_back({mid, tk.al_hi, tk.x_lo, tk.x_hi, tk.depth + 1});
                    } else {
                        double mid = 0.5 * (tk.x_lo + tk.x_hi);
                        local_next.push_back({tk.al_lo, tk.al_hi, tk.x_lo, mid, tk.depth + 1});
                        local_next.push_back({tk.al_lo, tk.al_hi, mid, tk.x_hi, tk.depth + 1});
                    }
                }
            }

            #pragma omp critical
            {
                wave_cert.insert(wave_cert.end(), local_cert.begin(), local_cert.end());
                next_work.insert(next_work.end(), local_next.begin(), local_next.end());
                failed.insert(failed.end(), local_fail.begin(), local_fail.end());
            }
        }

        certified.insert(certified.end(), wave_cert.begin(), wave_cert.end());
        work.swap(next_work);
        std::cout << "Wave " << wave << ": +" << wave_cert.size()
                  << " certified (total " << certified.size()
                  << "), pending=" << work.size()
                  << ", failed=" << failed.size()
                  << ", elapsed=" << std::fixed << std::setprecision(2) << (omp_get_wtime() - t_start) << "s\n"
                  << std::flush;
    }

    double elapsed = omp_get_wtime() - t_start;
    if (!failed.empty()) {
        std::cerr << "FAILED BOXES: " << failed.size() << "\n";
        for (size_t i = 0; i < std::min<size_t>(failed.size(), 10); ++i) {
            double Tu = 0.0;
            double lb = eval_box_norm_lb(failed[i].al_lo, failed[i].al_hi, failed[i].x_lo, failed[i].x_hi, Tu);
            std::cerr << "  al=[" << failed[i].al_lo << "," << failed[i].al_hi
                      << "] x=[" << failed[i].x_lo << "," << failed[i].x_hi
                      << "] lb_norm=" << lb << " T=" << Tu << "\n";
        }
        return 1;
    }

    std::sort(certified.begin(), certified.end(), [](const BoxResult& a, const BoxResult& b) {
        if (a.al_lo != b.al_lo) return a.al_lo < b.al_lo;
        return a.x_lo < b.x_lo;
    });

    double min_lb_norm = 1e300, min_lb_raw = 1e300;
    BoxResult worst_box = certified[0];
    double area_sum = 0.0;
    for (const auto& b : certified) {
        if (b.lb_norm < min_lb_norm) min_lb_norm = b.lb_norm;
        if (b.lb_raw < min_lb_raw) { min_lb_raw = b.lb_raw; worst_box = b; }
        area_sum += (b.al_hi - b.al_lo) * (b.x_hi - b.x_lo);
    }
    double expected_area = (128.0 - 0.5) * 0.5;
    std::cout << "\n=== C++17 ZERO-LIBM FE_UPWARD CERTIFICATION COMPLETE ===\n";
    std::cout << "Boxes certified : " << certified.size() << "\n";
    std::cout << "Total area      : " << std::setprecision(15) << area_sum << " (expected " << expected_area << ")\n";
    std::cout << "Min LB (norm)   : " << std::setprecision(10) << min_lb_norm << "\n";
    std::cout << "Min LB (raw)    : " << std::setprecision(10) << min_lb_raw
              << " at al=[" << worst_box.al_lo << "," << worst_box.al_hi
              << "] x=[" << worst_box.x_lo << "," << worst_box.x_hi << "]\n";
    std::cout << "W_STAR_IV       : [" << std::setprecision(15) << W_STAR_IV.lo << ", " << W_STAR_IV.hi << "]\n";
    std::cout << "H_STAR_IV       : [" << std::setprecision(15) << H_STAR_IV.lo << ", " << H_STAR_IV.hi << "]\n";
    std::cout << "Wall time       : " << std::fixed << std::setprecision(3) << elapsed << " s\n";

    std::ofstream out(out_path);
    out << "{\n";
    out << "  \"certifier\": \"C++17 IEEE-754 FE_UPWARD zero-libm\",\n";
    out << "  \"t0\": 1.375,\n";
    out << "  \"t0_rational\": \"11/8\",\n";
    out << "  \"domain\": {\"alpha_min\": 0.5, \"alpha_max\": 128.0, \"x_min\": 0.0, \"x_max\": 0.5},\n";
    out << "  \"n_boxes\": " << certified.size() << ",\n";
    out << "  \"min_lb_norm\": " << std::setprecision(17) << min_lb_norm << ",\n";
    out << "  \"min_lb_raw\": " << std::setprecision(17) << min_lb_raw << ",\n";
    out << "  \"target_lb_norm\": " << target_lb_norm << ",\n";
    out << "  \"wall_time_s\": " << std::setprecision(6) << elapsed << ",\n";
    out << "  \"boxes\": [\n";
    for (size_t i = 0; i < certified.size(); ++i) {
        const auto& b = certified[i];
        out << "    {\"al_lo\": " << std::setprecision(17) << b.al_lo
            << ", \"al_hi\": " << b.al_hi
            << ", \"x_lo\": " << b.x_lo
            << ", \"x_hi\": " << b.x_hi
            << ", \"T\": " << b.T_val
            << ", \"lb_norm\": " << b.lb_norm
            << ", \"lb_raw\": " << b.lb_raw
            << ", \"depth\": " << b.depth << "}"
            << (i + 1 < certified.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";
    out.close();
    std::cout << "Wrote " << out_path << "\n";
    return 0;
}
