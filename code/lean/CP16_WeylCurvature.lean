/-
  CP16 — Penrose's Weyl curvature hypothesis (classic problem 16)

  SOURCE (primary): cp3 (DT's arrow: sign of dS = dτ; low-entropy start needed, not supplied);
  cp10 [V2] (√|g| R̃^{n/2} Weyl-invariant, de Sitter of any curvature); weyl_ghilencea_comparison
  (Williams' Eqs 39/67 = R̃² + F², no C²); gr_on_4d_surface (selected case: FRW × mass axis).
  Companion Sage script: Layer3/Sage/cp16_weyl_curvature.sage ([W1]–[W5]).
  Context: Penrose 1979, 1989; Egan & Lineweaver 2010; Stelle 1977; Planck 2018.

  Results:
    [W1] max_entropy (S_max = 4π(10⁸⁰ m_p/m_P)² ∈ (5e122, 1e123)), start_fraction (< 1e-33).
    [W2] weyl_sq_pos (48M²/r⁶ > 0), hole_vs_gas (> 1e18).
    [W3] hubble_deriv (H = a'/a has H' = (a a'' − a'²)/a², the combination every 5D Weyl component
         and the 4D traceless Ricci carry), weyl5_zero_iff (with a ≠ 0: H' = 0 ↔ a a'' − a'² = 0),
         de_sitter_key (c e^{Ht} gives 0), power_law_key (t^p gives −p t^{2p−2}),
         power_law_fails (≠ 0 for p ≠ 0, t > 0).
    [W4] c2_weight_zero_iff (n − 4 = 0 ↔ n = 4), c2_weight_5d (= 1 in 5D), rpow_weight
         (n − 2·(n/2) = 0), c2_5d_power (5 − 4·(5/4) = 0).
    [W5] entropy_order (5.3e89 < 3.1e104 < 7.4e122).
  Not in Lean: the Weyl tensors themselves (FRW, Schwarzschild, FRW × axis: Sage symbolic), the
  Schwarzschild–de Sitter field equations (Sage).
-/

import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace DTWilliams.WeylCurvature

open Real

/-! ## [W1] The target -/

theorem max_entropy :
    (5e122 : ℝ) < 4 * π * (1e80 * 1.6726e-27 / 2.176e-8) ^ 2 ∧
    4 * π * (1e80 * 1.6726e-27 / 2.176e-8) ^ 2 < (1e123 : ℝ) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  constructor <;> nlinarith

theorem start_fraction : (5.3e89 : ℝ) / 7.4e122 < 1e-33 := by norm_num

/-! ## [W2] Weyl curvature: zero for FRW, large for black holes -/

theorem weyl_sq_pos (M r : ℝ) (hM : 0 < M) (hr : 0 < r) : 0 < 48 * M ^ 2 / r ^ 6 := by
  positivity

/-- One solar mass: S_hole = 4π(M/m_P)² against ~20 k_B per baryon as gas. -/
theorem hole_vs_gas :
    (1e18 : ℝ) * (20 * (1.989e30 / 1.6726e-27)) < 4 * π * (1.989e30 / 2.176e-8) ^ 2 := by
  have h1 := pi_gt_d2
  nlinarith

/-! ## [W3] The hypothesis on DT's 5D geometry -/

/-- H = a'/a: H' = (a a'' − a'²)/a². Every nonzero 5D Weyl component of FRW × axis, and the 4D
    traceless Ricci, is this combination times a derivative-free factor (Sage [W3]). -/
theorem hubble_deriv (a a' : ℝ → ℝ) (a1 a2 t : ℝ) (ha : HasDerivAt a a1 t)
    (ha' : HasDerivAt a' a2 t) (h1 : a' t = a1) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => a' s / a s) ((a t * a2 - a1 ^ 2) / a t ^ 2) t := by
  have := ha'.div ha h0
  convert this using 1
  rw [h1]
  ring

theorem weyl5_zero_iff (a a1 a2 : ℝ) (h0 : a ≠ 0) :
    (a * a2 - a1 ^ 2) / a ^ 2 = 0 ↔ a * a2 - a1 ^ 2 = 0 := by
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) h0
  · intro h; exact Or.inl h

/-- de Sitter: a = c e^{Ht}, a' = cH e^{Ht}, a'' = cH² e^{Ht}. -/
theorem de_sitter_key (c H t : ℝ) :
    (c * exp (H * t)) * (c * H ^ 2 * exp (H * t)) - (c * H * exp (H * t)) ^ 2 = 0 := by
  ring

/-- Power law a = t^p: a a'' − a'² = (p(p − 1) − p²) t^{2p−2} = −p t^{2p−2}. -/
theorem power_law_key (p : ℝ) : p * (p - 1) - p ^ 2 = -p := by ring

theorem power_law_fails (p t : ℝ) (hp : p ≠ 0) (ht : 0 < t) : -p * t ^ (2 * p - 2) ≠ 0 := by
  have : 0 < t ^ (2 * p - 2) := Real.rpow_pos_of_pos ht _
  exact mul_ne_zero (neg_ne_zero.mpr hp) this.ne'

/-! ## [W4] Weyl weights: C² is a 4D-only polynomial term -/

theorem c2_weight_zero_iff (n : ℤ) : n - 4 = 0 ↔ n = 4 := by omega

theorem c2_weight_5d : (5 : ℤ) - 4 = 1 := by norm_num

theorem rpow_weight (n : ℚ) : n - 2 * (n / 2) = 0 := by ring

theorem c2_5d_power : (5 : ℚ) - 4 * (5 / 4) = 0 := by norm_num

/-! ## [W5] DT's arrow orients it -/

theorem entropy_order : (5.3e89 : ℝ) < 3.1e104 ∧ (3.1e104 : ℝ) < 7.4e122 := by
  constructor <;> norm_num

end DTWilliams.WeylCurvature
