/-
  CP31 — Classic problem 31: the quantum Zeno effect (DT-Bayesian-plus capstone)

  SOURCE (primary): bp2, bp3, bp13, bp15 (42_DT-Bayesian-plus); cp27, cp29, cp30.
  Companion Sage script: Layer3/Sage/cp31_quantum_zeno.sage ([Z1]–[Z6]).
  Context: Misra–Sudarshan 1977; Itano et al. 1990; Facchi–Pascazio 2008.

  Results:
    [Z1] record_survival (1 − x² ≤ cos² x: one record keeps the state with at least 1 − x²)
         and zeno_bound ((1 − x²)^n ≥ 1 − n x²: with x = ΩT/2n the loss is ≤ (ΩT)²/4n → 0).
    [Z2] damped_root (λ = −Γ/2 + s, s² = Γ²/4 − Ω² ⇒ λ² + Γλ + Ω² = 0).
    [Z3] slow_rate_bounds (Γ ≥ 2Ω > 0 ⇒ Ω²/Γ ≤ Γ/2 − s ≤ 2Ω²/Γ: the leak rate falls as 1/Γ,
         the Zeno freeze).
  Not in Lean: the Liouvillian and the symbolic series (Sage).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DTWilliams.QuantumZeno

/-! ## [Z1] Discrete records freeze the evolution -/

theorem record_survival (x : ℝ) : 1 - x ^ 2 ≤ Real.cos x ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_le_sq (x := x)
  linarith

theorem zeno_bound (x : ℝ) (hx : x ^ 2 ≤ 2) (n : ℕ) :
    1 - (n : ℝ) * x ^ 2 ≤ (1 - x ^ 2) ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x ^ 2 by linarith) n
  simpa [sub_eq_add_neg, mul_neg] using h

/-! ## [Z2] Continuous records: a damped oscillator -/

theorem damped_root (Γ Ω s : ℝ) (hs : s ^ 2 = Γ ^ 2 / 4 - Ω ^ 2) :
    (-Γ / 2 + s) ^ 2 + Γ * (-Γ / 2 + s) + Ω ^ 2 = 0 := by
  have e : (-Γ / 2 + s) ^ 2 + Γ * (-Γ / 2 + s) + Ω ^ 2 = s ^ 2 - (Γ ^ 2 / 4 - Ω ^ 2) := by ring
  rw [e, hs]
  ring

/-! ## [Z3] Overdamped: the slow rate falls as 1/Γ (the Zeno freeze) -/

theorem slow_rate_bounds (Γ Ω s : ℝ) (hΩ : 0 < Ω) (hΓ : 2 * Ω ≤ Γ) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = Γ ^ 2 / 4 - Ω ^ 2) :
    Ω ^ 2 / Γ ≤ Γ / 2 - s ∧ Γ / 2 - s ≤ 2 * Ω ^ 2 / Γ := by
  have hΓpos : 0 < Γ := by linarith
  have hsle : s ≤ Γ / 2 := by nlinarith
  have key : (Γ / 2 - s) * (Γ / 2 + s) = Ω ^ 2 := by nlinarith
  have hr : 0 ≤ Γ / 2 - s := by linarith
  constructor
  · rw [div_le_iff₀ hΓpos]
    nlinarith [mul_nonneg hr hr]
  · rw [le_div_iff₀ hΓpos]
    nlinarith [mul_nonneg hr hs0]

end DTWilliams.QuantumZeno
