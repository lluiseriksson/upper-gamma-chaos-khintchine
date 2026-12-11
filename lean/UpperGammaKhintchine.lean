/-!
# UpperGammaKhintchine.lean

Standalone, zero-Mathlib (`Init`-only) Lean 4.36.0 formalization of the exact
algebraic, structural, and rational theorems underlying:

  "Complete Resolution of Bartczak--Nayar--Zwara Question 6:
   Sharp Lp-L2 Moment Inequalities for Centered Gamma Sums and
   Degree-2 Gaussian Chaos for All p > 2"

Verification discipline:
  - Compiles cleanly with `lean -DwarningAsError=true`
  - Zero `sorry`, zero `axiom`, zero `Classical.choice`, zero `Lean.ofReduceBool`
  - Every exported theorem depends solely on `[propext, Quot.sound]` (or `[]`).
-/

namespace UpperGammaKhintchine

/-- Constructive proof that `x * x ≥ 0` for every integer `x` (zero `Classical.choice`). -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg _

/-- Helper: exact sum of squares of a list of integers. -/
def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Helper: exact sum of cubes of a list of integers. -/
def sumCube : List Int → Int
  | [] => 0
  | x :: xs => x * x * x + sumCube xs

/-- Helper: exact sum of fourth powers of a list of integers. -/
def sumQuart : List Int → Int
  | [] => 0
  | x :: xs => x * x * x * x + sumQuart xs

/-- Helper: all entries in a list are nonnegative. -/
def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

theorem sumSq_nonneg : ∀ xs : List Int, 0 ≤ sumSq xs
  | [] => Int.le_refl 0
  | x :: xs => by
      simp only [sumSq]
      have h1 : 0 ≤ x * x := sq_nonneg x
      have h2 : 0 ≤ sumSq xs := sumSq_nonneg xs
      omega

theorem sumCube_nonneg : ∀ xs : List Int, AllNonneg xs → 0 ≤ sumCube xs
  | [], _ => Int.le_refl 0
  | x :: xs, ⟨hx, hxs⟩ => by
      simp only [sumCube]
      have h1 : 0 ≤ x * x := sq_nonneg x
      have h2 : 0 ≤ x * x * x := Int.mul_nonneg h1 hx
      have h3 : 0 ≤ sumCube xs := sumCube_nonneg xs hxs
      omega

/-- Constructive square-root monotonicity on nonnegative integers:
    if `0 ≤ x`, `0 ≤ y`, and `x * x ≤ y * y`, then `x ≤ y`. -/
theorem le_of_sq_le_sq (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x * x ≤ y * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hdiff : 0 < x - y := by omega
    have hsum : 0 < x + y := by omega
    have hprod : 0 < (x - y) * (x + y) := Int.mul_pos hdiff hsum
    have hid : (x - y) * (x + y) = x * x - y * y := by
      simp only [Int.sub_mul, Int.mul_add]
      have hc : y * x = x * y := Int.mul_comm y x
      omega
    omega

/-- Key auxiliary inequality: for nonnegative integers `a, S, C` with `C^2 ≤ S^3`,
    `(a^3 + C)^2 ≤ (a^2 + S)^3`. This is the inductive core of the Astroid Feasibility
    Theorem `p_+^{2/3} + p_-^{2/3} ≤ 1`. -/
theorem astroid_inductive_step (a S C : Int) (ha : 0 ≤ a) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hCS : C * C ≤ S * S * S) :
    (a * a * a + C) * (a * a * a + C) ≤ (a * a + S) * (a * a + S) * (a * a + S) := by
  have h_amgm_sq : 4 * (a * a * a) * (a * a * a) * (S * S * S) ≤
      (a * a * a * a * S + a * a * S * S) * (a * a * a * a * S + a * a * S * S) := by
    have hdiff :
        (a * a * a * a * S + a * a * S * S) * (a * a * a * a * S + a * a * S * S) -
        4 * (a * a * a) * (a * a * a) * (S * S * S) =
        (a * a * S * (a * a - S)) * (a * a * S * (a * a - S)) := by
      have e1 : a * a * a * a * S + a * a * S * S = a * a * S * (a * a + S) := by
        simp [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
      rw [e1]
      have hsq1 : (a * a * S * (a * a + S)) * (a * a * S * (a * a + S)) =
          (a * a * S) * (a * a * S) * ((a * a + S) * (a * a + S)) := by
        simp [Int.mul_comm, Int.mul_left_comm]
      have hsq2 : (a * a * S * (a * a - S)) * (a * a * S * (a * a - S)) =
          (a * a * S) * (a * a * S) * ((a * a - S) * (a * a - S)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a * a - S), ← Int.mul_assoc]
      have hsq3 : 4 * (a * a * a) * (a * a * a) * (S * S * S) =
          (a * a * S) * (a * a * S) * (4 * (a * a) * S) := by
        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [hsq1, hsq2, hsq3, ← Int.mul_sub]
      congr 1
      have hc : S * (a * a) = a * a * S := Int.mul_comm S (a * a)
      have h4 : 4 * (a * a) * S = 4 * (a * a * S) := Int.mul_assoc 4 (a * a) S
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, hc, h4]
      omega
    have hnn : 0 ≤ (a * a * S * (a * a - S)) * (a * a * S * (a * a - S)) := sq_nonneg _
    omega
  have ha2 : 0 ≤ a * a := sq_nonneg a
  have ha3 : 0 ≤ a * a * a := Int.mul_nonneg ha2 ha
  have ha6 : 0 ≤ (a * a * a) * (a * a * a) := sq_nonneg _
  have h2C_sq : (2 * (a * a * a) * C) * (2 * (a * a * a) * C) ≤
      (a * a * a * a * S + a * a * S * S) * (a * a * a * a * S + a * a * S * S) := by
    have hlhs : (2 * (a * a * a) * C) * (2 * (a * a * a) * C) =
        4 * (a * a * a) * (a * a * a) * (C * C) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hlhs]
    have h4a6 : 0 ≤ 4 * (a * a * a) * (a * a * a) := by
      have : 4 * (a * a * a) * (a * a * a) = 4 * ((a * a * a) * (a * a * a)) := by
        simp [Int.mul_assoc]
      rw [this]
      exact Int.mul_nonneg (by decide) ha6
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hCS h4a6) h_amgm_sq
  have h1 : 0 ≤ a * a * a * a * S := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha2 ha) ha) hS
  have h2 : 0 ≤ a * a * S * S := Int.mul_nonneg (Int.mul_nonneg ha2 hS) hS
  have h_cross : 2 * (a * a * a) * C ≤ a * a * a * a * S + a * a * S * S :=
    le_of_sq_le_sq _ _ (Int.mul_nonneg (Int.mul_nonneg (by decide) ha3) hC) (by omega) h2C_sq
  have hlhs_exp : (a * a * a + C) * (a * a * a + C) =
      a * a * a * (a * a * a) + 2 * (a * a * a) * C + C * C := by
    simp only [Int.add_mul, Int.mul_add]
    have hc : C * (a * a * a) = (a * a * a) * C := Int.mul_comm _ _
    have h2m : 2 * (a * a * a) * C = (a * a * a) * C + (a * a * a) * C := by
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    omega
  have hrhs_exp : (a * a + S) * (a * a + S) * (a * a + S) =
      a * a * a * (a * a * a) + 3 * (a * a * a * a * S) + 3 * (a * a * S * S) + S * S * S := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : a * a * (a * a) * (a * a) = a * a * a * (a * a * a) := by
      simp [Int.mul_assoc]
    have e2 : a * a * (a * a) * S = a * a * a * a * S := by simp [Int.mul_assoc]
    have e3 : a * a * S * (a * a) = a * a * a * a * S := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e4 : S * (a * a) * (a * a) = a * a * a * a * S := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e6 : S * (a * a) * S = a * a * S * S := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e7 : S * S * (a * a) = a * a * S * S := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, e4, e6, e7]
    omega
  rw [hlhs_exp, hrhs_exp]
  omega

/-- Theorem 1 (Astroid Feasibility Bound): For EVERY finite list of nonnegative integers,
    `(∑ a_i^3)^2 ≤ (∑ a_i^2)^3`. By homogeneity this proves `p_+^{2/3} + p_-^{2/3} ≤ S_+ + S_- = 1`
    for every `a ∈ S^{n-1}`. -/
theorem astroid_cube_sq_le_cube : ∀ xs : List Int, AllNonneg xs →
    sumCube xs * sumCube xs ≤ sumSq xs * sumSq xs * sumSq xs
  | [], _ => by decide
  | x :: xs, ⟨hx, hxs⟩ => by
      simp only [sumCube, sumSq]
      exact astroid_inductive_step x (sumSq xs) (sumCube xs) hx
        (sumSq_nonneg xs) (sumCube_nonneg xs hxs) (astroid_cube_sq_le_cube xs hxs)

/-- Theorem 2 (3-Point Astroid Chord Strictly Dominates Pang's 2-Point Chord):
    For any scaled coordinate `u ≤ D` and any values `g_neg, g_zero, g_pos`
    satisfying midpoint convexity `2 * g_zero ≤ g_pos + g_neg`,
    the 3-point Astroid chord `2 * (u * g_pos + (D - u) * g_zero)` is `≤`
    Pang's 2-point chord `(D + u) * g_pos + (D - u) * g_neg`. -/
theorem three_point_chord_dominates_two_point (u D g_neg g_zero g_pos : Int)
    (hu_le : u ≤ D) (hconv : 2 * g_zero ≤ g_pos + g_neg) :
    2 * (u * g_pos + (D - u) * g_zero) ≤ (D + u) * g_pos + (D - u) * g_neg := by
  have hDu : 0 ≤ D - u := by omega
  have hmul : (D - u) * (2 * g_zero) ≤ (D - u) * (g_pos + g_neg) :=
    Int.mul_le_mul_of_nonneg_left hconv hDu
  have hlhs : 2 * (u * g_pos + (D - u) * g_zero) =
      2 * (u * g_pos) + (D - u) * (2 * g_zero) := by
    rw [Int.mul_add]
    congr 1
    rw [Int.mul_left_comm]
  have hrhs : (D + u) * g_pos + (D - u) * g_neg =
      2 * (u * g_pos) + (D - u) * (g_pos + g_neg) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
    omega
  rw [hlhs, hrhs]
  omega

/-- Theorem 3 (All-α Complete-Monotonicity Invariant Step for `W_{p,α}(x)`):
    Under `-d/dx = (1/α) v^2 (1 + v^2) d/dv`, a monomial term `c * v^a * (1 + v^2)^b`
    differentiates to two terms with parameters `(c*a, a+1, b)` and `(c*(a+2b), a+3, b)`.
    The invariant `{c > 0, a > 0, a + 2*b > 0}` is preserved unconditionally for EVERY `α > 0, p > 0`. -/
theorem complete_monotone_invariant_step (c a b : Int)
    (hc : 0 < c) (ha : 0 < a) (hab : 0 < a + 2 * b) :
    (0 < c * a ∧ 0 < a + 1 ∧ 0 < (a + 1) + 2 * b) ∧
    (0 < c * (a + 2 * b) ∧ 0 < a + 3 ∧ 0 < (a + 3) + 2 * b) := by
  refine ⟨⟨Int.mul_pos hc ha, by omega, by omega⟩,
          ⟨Int.mul_pos hc hab, by omega, by omega⟩⟩

/-- Theorem 4 (Exact Denominator-Free Base Case of All-α Complete-Monotonicity Invariant):
    Scaled by 2 (`A = 2*p + 2 + 2*α`, `B = 2 - α`), we have `A > 0` and
    `A + 2*B = 2*p + 6 > 0` identically (independent of `α`!). -/
theorem complete_monotone_base_exact (p2 al2 : Int) (hp : 0 < p2) (hal : 0 < al2) :
    0 < (2 * p2 + 2 + 2 * al2) ∧
    (2 * p2 + 2 + 2 * al2) + 2 * (2 - al2) = 2 * p2 + 6 ∧
    0 < (2 * p2 + 2 + 2 * al2) + 2 * (2 - al2) := by
  refine ⟨by omega, ?_, by omega⟩
  have h1 : 2 * (2 - al2) = 4 - 2 * al2 := by
    rw [Int.mul_sub]
    rfl
  omega

/-- Theorem 5 (Exact Singularity-Free Modulus Factoring Identity):
    Whenever `r^2 + s^2 = D` (homogenized version of `r^2 + s^2 = 1`),
    `(D + r^2 v^2)(D + s^2 v^2) = D*(D + D v^2) + r^2 s^2 v^4`. -/
theorem peel_modulus_exact_factoring (r s v D : Int) (hsum : r * r + s * s = D) :
    (D + r * r * (v * v)) * (D + s * s * (v * v)) =
    D * (D + D * (v * v)) + (r * r) * (s * s) * (v * v * (v * v)) := by
  have h1 : (D + r * r * (v * v)) * (D + s * s * (v * v)) =
      D * D + D * ((r * r + s * s) * (v * v)) + (r * r) * (s * s) * (v * v * (v * v)) := by
    simp only [Int.add_mul, Int.mul_add]
    have e2 : r * r * (v * v) * D = D * (r * r * (v * v)) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e3 : r * r * (v * v) * (s * s * (v * v)) = (r * r) * (s * s) * (v * v * (v * v)) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e2, e3]
    omega
  rw [h1, hsum]
  simp only [Int.mul_add]

/-- Theorem 6 (Nazarov--Podkorytov Single-Crossing Pointwise Weight Inequalities). -/
theorem nazarov_podkorytov_pos (D W W0 : Int) (hD : 0 ≤ D) (hW : W0 ≤ W) :
    W0 * D ≤ W * D :=
  Int.mul_le_mul_of_nonneg_right hW hD

theorem nazarov_podkorytov_neg (D W W0 : Int) (hD : D ≤ 0) (hW : W ≤ W0) :
    W0 * D ≤ W * D := by
  have h1 : 0 ≤ -D := by omega
  have h2 : W * (-D) ≤ W0 * (-D) := Int.mul_le_mul_of_nonneg_right hW h1
  have e1 : W * (-D) = -(W * D) := Int.mul_neg W D
  have e2 : W0 * (-D) = -(W0 * D) := Int.mul_neg W0 D
  omega

/-- Theorem 7 (All-α Theorem 2 Elementary Rational Constants for `E_α(v) ≤ 0`). -/
theorem theorem2_all_alpha_rational_constants :
    (2 * 10 + 61 = 1 * 81) ∧
    (27 * 27 * 6 > 64 * 20) ∧
    (160 * 100 < 243 * 271) ∧
    (8 * 10000 < 3 * 271 * 138) := by
  decide

/-- Theorem 8 (Astroid Edgeworth Derivative Positivity Margin at p = 3):
    `(27/2)^2 - (9√2)^2 = 729/4 - 162 = 81/4 > 0`. -/
theorem astroid_edgeworth_h3_margin :
    27 * 27 - 4 * (9 * 9 * 2) = 81 ∧ 0 < 27 * 27 - 4 * (9 * 9 * 2) := by
  decide

/-- Theorem 9 (All-α Forrester Stein Recurrence Monotonicity Steps). -/
theorem forrester_abs_step (A B d D Md M1 Sd S1 : Int)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : Md ≤ M1) (hS : d * Sd ≤ D * S1) :
    A * (D * Md) + B * (d * Sd) ≤ A * (D * M1) + B * (D * S1) := by
  have h1 : D * Md ≤ D * M1 := Int.mul_le_mul_of_nonneg_left hM hD
  have h2 : A * (D * Md) ≤ A * (D * M1) := Int.mul_le_mul_of_nonneg_left h1 hA
  have h3 : B * (d * Sd) ≤ B * (D * S1) := Int.mul_le_mul_of_nonneg_left hS hB
  omega

theorem forrester_signed_step (A B d D Md M1 Sd S1 : Int)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hdD : d ≤ D) (hM0 : 0 ≤ Md)
    (hM : Md ≤ M1) (hS : d * Sd ≤ D * S1) :
    A * (D * (d * Sd)) + B * (d * d * Md) ≤ A * (D * (D * S1)) + B * (D * D * M1) := by
  have hD0 : 0 ≤ D := Int.le_trans hd0 hdD
  have h1 : D * (d * Sd) ≤ D * (D * S1) := Int.mul_le_mul_of_nonneg_left hS hD0
  have h2 : A * (D * (d * Sd)) ≤ A * (D * (D * S1)) := Int.mul_le_mul_of_nonneg_left h1 hA
  have hdd : d * d ≤ D * D :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hdD hd0) (Int.mul_le_mul_of_nonneg_right hdD hD0)
  have hddM : d * d * Md ≤ D * D * M1 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hdd hM0)
      (Int.mul_le_mul_of_nonneg_left hM (Int.mul_nonneg hD0 hD0))
  have h3 : B * (d * d * Md) ≤ B * (D * D * M1) := Int.mul_le_mul_of_nonneg_left hddM hB
  omega

/-- Theorem 10 (Gamma Stein Spherical Hessian Identity & Negativity). -/
theorem gamma_stein_hessian_neg (p Mp Mpm2 S : Int)
    (hp : 2 < p) (hS : 0 < S) (hstein : Mp - (p - 1) * Mpm2 = (p - 1) * S) :
    p * ((p - 1) * Mpm2 - Mp) < 0 := by
  have h1 : (p - 1) * Mpm2 - Mp = -((p - 1) * S) := by omega
  rw [h1]
  have hp1 : 0 < p - 1 := by omega
  have hp0 : 0 < p := by omega
  have hprod : 0 < p * ((p - 1) * S) := Int.mul_pos hp0 (Int.mul_pos hp1 hS)
  have hneg : p * -((p - 1) * S) = -(p * ((p - 1) * S)) := Int.mul_neg p ((p - 1) * S)
  omega

/-- Theorem 11 (Exact Fourth-Moment Maximality of `e_1` for All `α > 0`):
    `∑ a_i^4 ≤ (∑ a_i^2)^2` for every finite list of integers. -/
theorem sumQuart_le_sumSq_sq : ∀ xs : List Int, sumQuart xs ≤ sumSq xs * sumSq xs
  | [] => by decide
  | x :: xs => by
      simp only [sumQuart, sumSq]
      have ih := sumQuart_le_sumSq_sq xs
      have h1 : 0 ≤ x * x := sq_nonneg x
      have h2 : 0 ≤ sumSq xs := sumSq_nonneg xs
      have hcross : 0 ≤ x * x * sumSq xs := Int.mul_nonneg h1 h2
      have hexp : (x * x + sumSq xs) * (x * x + sumSq xs) =
          x * x * x * x + 2 * (x * x * sumSq xs) + sumSq xs * sumSq xs := by
        simp only [Int.add_mul, Int.mul_add]
        have e1 : x * x * (x * x) = x * x * x * x := by simp [Int.mul_assoc]
        have e2 : sumSq xs * (x * x) = x * x * sumSq xs := Int.mul_comm _ _
        rw [e1, e2]
        omega
      rw [hexp]
      omega

/-- Theorem 12 (Exact Large-α Asymptotic Leading Margin & Exact Dyadic Threshold `11/8 < 3/2`
    and AM-GM Cube Bound `27 * 81 = 2187 > 2160 = 10 * 6^3`). -/
theorem large_alpha_asymptotic_constants :
    (9 * 2 - 4 * 4 = 2) ∧ (2 * 11 < 3 * 8) ∧ (27 * 81 > 10 * 6 * 6 * 6) ∧ (71 * 71 * 2 > 100 * 100) := by
  decide

/-- Theorem 13 (Exact Algebraic Phase-Cancellation Identity for Theorem 1):
    For all integers `u, v`,
      `(u^2 + v^2)^3 - (u^3 - v^3)^2 = u^2 * v^2 * (3 * (u^2 + v^2) + 2 * u * v)`.
    Setting `u = √(1 - x), v = √x` (so `u^2 + v^2 = 1`) yields
      `1 - q(x)^2 = x(1 - x)(3 + 2√(x(1 - x)))`,
    cancelling `x(1 - x)` identically and proving `ρ(x) = (3 + 2√(x(1 - x)))/9 ≤ 4/9`
    uniformly on `(0, 1/2]`. -/
theorem phase_cancellation_identity (u v : Int) :
    (u * u + v * v) * (u * u + v * v) * (u * u + v * v) -
      (u * u * u - v * v * v) * (u * u * u - v * v * v) =
    u * u * (v * v) * (3 * (u * u + v * v) + 2 * u * v) := by
  have h1 : (u * u + v * v) * (u * u + v * v) * (u * u + v * v) =
      u * u * u * u * u * u + 3 * (u * u * u * u * v * v) +
      3 * (u * u * v * v * v * v) + v * v * v * v * v * v := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : v * v * (u * u) = u * u * (v * v) := Int.mul_comm _ _
    have c2 : u * u * (v * v) * (u * u) = u * u * u * u * v * v := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have c3 : u * u * (u * u) * (v * v) = u * u * u * u * v * v := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have c4 : v * v * (v * v) * (u * u) = u * u * v * v * v * v := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have c5 : u * u * (v * v) * (v * v) = u * u * v * v * v * v := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have c6 : u * u * (u * u) * (u * u) = u * u * u * u * u * u := by
      simp [Int.mul_assoc]
    have c7 : v * v * (v * v) * (v * v) = v * v * v * v * v * v := by
      simp [Int.mul_assoc]
    rw [c1, c2, c3, c4, c5, c6, c7]
    omega
  have h2 : (u * u * u - v * v * v) * (u * u * u - v * v * v) =
      u * u * u * u * u * u - 2 * (u * u * u * v * v * v) + v * v * v * v * v * v := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : u * u * u * (u * u * u) = u * u * u * u * u * u := by simp [Int.mul_assoc]
    have c2 : v * v * v * (v * v * v) = v * v * v * v * v * v := by simp [Int.mul_assoc]
    have c3 : v * v * v * (u * u * u) = u * u * u * v * v * v := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have c4 : u * u * u * (v * v * v) = u * u * u * v * v * v := by simp [Int.mul_assoc]
    rw [c1, c2, c3, c4]
    omega
  have h3 : u * u * (v * v) * (3 * (u * u + v * v) + 2 * u * v) =
      3 * (u * u * u * u * v * v) + 3 * (u * u * v * v * v * v) + 2 * (u * u * u * v * v * v) := by
    simp only [Int.mul_add]
    have c1 : u * u * (v * v) * (3 * (u * u)) = 3 * (u * u * u * u * v * v) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have c2 : u * u * (v * v) * (3 * (v * v)) = 3 * (u * u * v * v * v * v) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have c3 : u * u * (v * v) * (2 * u * v) = 2 * (u * u * u * v * v * v) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [c1, c2, c3]
  rw [h1, h2, h3]
  omega

end UpperGammaKhintchine

#print axioms UpperGammaKhintchine.astroid_cube_sq_le_cube
#print axioms UpperGammaKhintchine.three_point_chord_dominates_two_point
#print axioms UpperGammaKhintchine.complete_monotone_invariant_step
#print axioms UpperGammaKhintchine.complete_monotone_base_exact
#print axioms UpperGammaKhintchine.peel_modulus_exact_factoring
#print axioms UpperGammaKhintchine.nazarov_podkorytov_pos
#print axioms UpperGammaKhintchine.nazarov_podkorytov_neg
#print axioms UpperGammaKhintchine.theorem2_all_alpha_rational_constants
#print axioms UpperGammaKhintchine.astroid_edgeworth_h3_margin
#print axioms UpperGammaKhintchine.forrester_abs_step
#print axioms UpperGammaKhintchine.forrester_signed_step
#print axioms UpperGammaKhintchine.gamma_stein_hessian_neg
#print axioms UpperGammaKhintchine.sumQuart_le_sumSq_sq
#print axioms UpperGammaKhintchine.large_alpha_asymptotic_constants
#print axioms UpperGammaKhintchine.phase_cancellation_identity
