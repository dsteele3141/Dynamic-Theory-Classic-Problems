/-
  CP30 — Classic problem 30: Schrödinger's cat (DT-Bayesian-plus capstone)

  SOURCE (primary): bp12, bp13, bp15 (42_DT-Bayesian-plus); cp27, cp29.
  Companion Sage script: Layer3/Sage/cp30_schrodinger_cat.sage ([C1]–[C5]).
  Context: Weisskopf–Wigner 1930; Joos–Zeh 1985; Tegmark 1993; Schlosshauer 2004.

  Results:
    [C1] undecayed_vanishes (γ > 0 ⇒ e^(−γt) → 0: the excited branch empties into the
         radiation, which carries the record).
    [C2] every_collision_records (u > 0 ⇒ 0 < 1 − (sin u / u)²: each scattering removes some
         coherence) and collisions_accumulate (0 ≤ f < 1 ⇒ f^n → 0).
  Not in Lean: the Wigner–Weisskopf spectrum, the symbolic integrals (Sage).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

namespace DTWilliams.SchrodingerCat

/-! ## [C1] The undecayed branch empties into the radiation -/

theorem undecayed_vanishes (γ : ℝ) (hγ : 0 < γ) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(γ * t))) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun t : ℝ => γ * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hγ
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h

/-! ## [C2] Every collision removes some coherence, and collisions accumulate -/

theorem every_collision_records (u : ℝ) (hu : 0 < u) :
    0 < 1 - (Real.sin u / u) ^ 2 := by
  have hs : Real.sin u ^ 2 < u ^ 2 := Real.sin_sq_lt_sq hu.ne'
  have : (Real.sin u / u) ^ 2 < 1 := by
    rw [div_pow]; exact (div_lt_one (by positivity)).mpr hs
  linarith

theorem collisions_accumulate (f : ℝ) (h0 : 0 ≤ f) (h1 : f < 1) :
    Filter.Tendsto (fun n : ℕ => f ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

end DTWilliams.SchrodingerCat
