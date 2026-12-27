/-
  CP1 — How temperature transforms under a boost (classic problem 1)

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eq 45 (first law
  dS = (dU − F dx)/φ) and p. 64 (φ = √(1 − v²/c²)); the form of φ is derived in
  Williams (2011) Eqs 5.110–5.120 under the premise U = U(v).
  Companion Sage script: Layer1/Sage/cp1_rel_temperature.sage ([T1]–[T8]).

  Inputs (units c = 1):
    context        — rest-frame thermodynamics dS = dM/T₀ (heat at fixed rest volume
                     changes the rest energy M); E = M/φ, p = M v/φ (SR-EM).
    identification — DT's heat in a frame is dE − F dx with F dx = v dp (F = dp/dt);
                     entropy is a scalar (arc length = entropy, SR-EM).
    premise        — U = U(v), which fixes φ(v) = √(1 − v²).

  Result: the lab-frame integrating factor of DT's heat is T₀ φ(v)
  (Planck–Einstein); it is the only factor of the form T₀ h(v) that makes the
  entropy exact; T₀ is invariant; Ott's γ T₀ belongs to a different heat split.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace DTWilliams.RelTemperature

open Real

/-- The DT integrating factor φ(v) = √(1 − v²) (c = 1). -/
noncomputable def φ (v : ℝ) : ℝ := √(1 - v ^ 2)

lemma one_sub_sq_pos {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  have : v ^ 2 < 1 := by
    have := sq_lt_sq' (abs_lt.mp hv).1 (abs_lt.mp hv).2
    simpa using this
  linarith

lemma φ_pos {v : ℝ} (hv : |v| < 1) : 0 < φ v := Real.sqrt_pos.mpr (one_sub_sq_pos hv)

lemma φ_sq {v : ℝ} (hv : |v| < 1) : φ v ^ 2 = 1 - v ^ 2 :=
  Real.sq_sqrt (one_sub_sq_pos hv).le

/-- dφ/dv = −v/φ. -/
theorem hasDerivAt_φ {v : ℝ} (hv : |v| < 1) : HasDerivAt φ (-v / φ v) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-(2 * v)) v := by
    simpa using (hasDerivAt_pow 2 v).const_sub 1
  have h2 := h1.sqrt (one_sub_sq_pos hv).ne'
  show HasDerivAt (fun y => √(1 - y ^ 2)) (-v / √(1 - v ^ 2)) v
  convert h2 using 1
  rw [neg_div, neg_div, mul_div_mul_left _ _ (two_ne_zero)]

/-- ∂E/∂v for E = M/φ: equals M v/φ³. -/
theorem hasDerivAt_energy (M : ℝ) {v : ℝ} (hv : |v| < 1) :
    HasDerivAt (fun w => M / φ w) (M * v / φ v ^ 3) v := by
  have h := (hasDerivAt_const v M).div (hasDerivAt_φ hv) (φ_pos hv).ne'
  convert h using 1
  have hφ : φ v ≠ 0 := (φ_pos hv).ne'
  field_simp
  ring

/-- ∂p/∂v for p = M v/φ: equals M/φ³ (uses φ² = 1 − v²). -/
theorem hasDerivAt_momentum (M : ℝ) {v : ℝ} (hv : |v| < 1) :
    HasDerivAt (fun w => M * w / φ w) (M / φ v ^ 3) v := by
  have h := ((hasDerivAt_id' v).const_mul M).div (hasDerivAt_φ hv) (φ_pos hv).ne'
  convert h using 1
  have hφ : φ v ≠ 0 := (φ_pos hv).ne'
  have hs := φ_sq hv
  field_simp
  rw [hs]
  ring

/-- DT's heat dE − F dx = dE − v dp, written with the partials of E = M/φ and
    p = M v/φ (∂E/∂M = 1/φ, ∂p/∂M = v/φ, ∂E/∂v and ∂p/∂v as proved above). -/
noncomputable def heatDT (M v dM dv : ℝ) : ℝ :=
  ((1 / φ v) * dM + (M * v / φ v ^ 3) * dv) - v * ((v / φ v) * dM + (M / φ v ^ 3) * dv)

/-- **[T1]** DT's heat of a moving body is φ times the rest-frame heat dM, for any
    process (dM, dv): accelerating the body at fixed M is pure work. -/
theorem heatDT_eq (M : ℝ) {v : ℝ} (hv : |v| < 1) (dM dv : ℝ) :
    heatDT M v dM dv = φ v * dM := by
  unfold heatDT
  have hφ : φ v ≠ 0 := (φ_pos hv).ne'
  have hs := φ_sq hv
  field_simp
  linear_combination (-(φ v ^ 2 * dM)) * hs

/-- **[T2]** The lab-frame temperature (integrating factor of DT's heat, with the
    invariant entropy dS = dM/T₀) is T₀ φ(v): Planck–Einstein. -/
theorem lab_temperature (M T₀ T : ℝ) (hT₀ : T₀ ≠ 0) {v : ℝ} (hv : |v| < 1)
    (h : ∀ dM dv, heatDT M v dM dv = T * (dM / T₀)) : T = T₀ * φ v := by
  have h1 := h T₀ 0
  rw [heatDT_eq M hv] at h1
  field_simp at h1
  linarith

/-- **[T3] Uniqueness by exactness.** A lab factor T₀ h(v) makes the entropy form
    φ dM/(T₀ h) exact on (M, v) iff φ/h does not depend on v; with h(0) = 1 this
    forces h = φ. -/
theorem unique_factor (h : ℝ → ℝ) (h0 : h 0 = 1)
    (hclosed : ∀ v, |v| < 1 → φ v / h v = φ 0 / h 0) :
    ∀ v, |v| < 1 → h v = φ v := by
  intro v hv
  have hφ0 : φ 0 = 1 := by simp [φ]
  have e := hclosed v hv
  rw [hφ0, h0, div_one] at e
  have hhv : h v ≠ 0 := by
    intro hz; rw [hz, div_zero] at e; exact zero_ne_one e
  field_simp at e
  linarith

/-- Ott's factor h = 1/φ fails closure (checked at v = 1/2). -/
theorem ott_not_closed : ¬ (φ (1/2) / (1 / φ (1/2)) = φ 0 / (1 / φ 0)) := by
  have hs : φ (1/2) ^ 2 = 3/4 := by
    rw [φ_sq (by norm_num [abs_of_pos])]; norm_num
  have h0 : φ 0 = 1 := by simp [φ]
  rw [h0]
  intro e
  have : φ (1/2) ^ 2 = 1 := by
    have hp : φ (1/2) ≠ 0 := (φ_pos (by norm_num [abs_of_pos])).ne'
    field_simp at e
    nlinarith [e]
  linarith

/-- Landsberg's factor h = 1, applied to DT's heat, fails closure (v = 1/2). -/
theorem landsberg_not_closed : ¬ (φ (1/2) / 1 = φ 0 / 1) := by
  have hs : φ (1/2) ^ 2 = 3/4 := by
    rw [φ_sq (by norm_num [abs_of_pos])]; norm_num
  have h0 : φ 0 = 1 := by simp [φ]
  rw [h0, div_one, div_one]
  intro e; rw [e] at hs; norm_num at hs

/-- **[T5] Boost composition of φ.** For v' = (v − u)/(1 − u v),
    φ(v') = φ(v) φ(u)/(1 − u v): the temperature factor composes like the clock
    factor, so dS = dM/T₀ is the same in every frame. -/
theorem φ_boost {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    φ ((v - u) / (1 - u * v)) = φ v * φ u / (1 - u * v) := by
  have huv : 0 < 1 - u * v := by
    have : |u * v| < 1 := by
      rw [abs_mul]
      calc |u| * |v| ≤ |u| * 1 := by gcongr
        _ < 1 := by simpa using hu
    linarith [le_abs_self (u * v)]
  have hnn : 0 ≤ φ v * φ u / (1 - u * v) :=
    div_nonneg (mul_nonneg (φ_pos hv).le (φ_pos hu).le) huv.le
  rw [← Real.sqrt_sq hnn]
  unfold φ
  congr 1
  have hne : (1 - u * v) ≠ 0 := huv.ne'
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (one_sub_sq_pos hv).le,
    Real.sq_sqrt (one_sub_sq_pos hu).le]
  have hb : (1 - u * v) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  rw [eq_div_iff hb, sub_mul, div_mul_cancel₀ _ hb]
  ring

/-- Covariant inverse temperature β = (1/T, v/T) with T = T₀ φ: its invariant
    norm β₀² − β₁² is 1/T₀² (Landsberg's invariant T₀). -/
theorem beta_norm (T₀ : ℝ) (hT₀ : T₀ ≠ 0) {v : ℝ} (hv : |v| < 1) :
    (1 / (T₀ * φ v)) ^ 2 - (v / (T₀ * φ v)) ^ 2 = 1 / T₀ ^ 2 := by
  have hφ : φ v ≠ 0 := (φ_pos hv).ne'
  have hs := φ_sq hv
  field_simp
  nlinarith [hs]

/-- **[T6]** Ott's heat γ dM exceeds DT's heat φ dM by γ v² dM: a different
    heat–work split, not DT's first law (for v ≠ 0, dM ≠ 0). -/
theorem ott_split (M : ℝ) {v : ℝ} (hv : |v| < 1) (dM dv : ℝ) :
    (1 / φ v) * dM - heatDT M v dM dv = (1 / φ v) * v ^ 2 * dM := by
  rw [heatDT_eq M hv]
  have hφ : φ v ≠ 0 := (φ_pos hv).ne'
  have hs := φ_sq hv
  field_simp
  linear_combination (-dM) * hs

/-- **[T8]** A thermometer moving through blackbody radiation at T₀ reads
    T(θ) = T₀ φ/(1 − v cos θ): the geometric mean of the head-on and tail readings
    is T₀ (here squared), and the transverse reading (cos θ = 0) is T₀ φ. -/
theorem thermometer (T₀ : ℝ) {v : ℝ} (hv : |v| < 1) :
    (T₀ * φ v / (1 - v)) * (T₀ * φ v / (1 + v)) = T₀ ^ 2 ∧
      T₀ * φ v / (1 - v * 0) = T₀ * φ v := by
  have h1 : 0 < 1 - v := by linarith [(abs_lt.mp hv).2]
  have h2 : 0 < 1 + v := by linarith [(abs_lt.mp hv).1]
  have hs := φ_sq hv
  refine ⟨?_, by simp⟩
  field_simp
  nlinarith [hs]

end DTWilliams.RelTemperature
