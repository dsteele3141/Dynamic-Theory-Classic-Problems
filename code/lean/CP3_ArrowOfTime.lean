/-
  CP3 — The arrow of time and Loschmidt's paradox (classic problem 3)

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eq 45 (first law
  dS = (dU − F dx)/φ) and the second law as the founding inequality; the
  identification entropy = proper time = arc length (T1.6; SR-EM S3).
  Companion Sage script: Layer1/Sage/cp3_arrow_of_time.sage ([A1]–[A5]);
  builds on Layer1/Sage/arrow_of_time.sage (script 38).

  Inputs (units c = 1, the (+,−) slice of the DT metric):
    context        — time-symmetric microdynamics (Newton); problems 1–2 clocks
                     (φ = dτ/dt, Tolman √g₀₀).
    identification — dS = dτ; DT first law dS = (dU − F dx)/φ.
    premise        — the second law dS ≥ 0 = the choice of time orientation.

  Results:
    [A1] Newton's equation, the interval and φ are T-even; the first law and the
         entropy production are T-odd (the only T-odd input).
    [A2] one orientation: future timelike vectors have positive product and a
         future timelike sum; boosts keep both the interval and the orientation;
         Tolman bookkeeping leaves dS unchanged.
    [A3] heat conduction gives dS/dt = k (T₁ − T₂)²/(T₁T₂) ≥ 0 (also in Tolman
         temperatures); reversal flips its sign.
    [A4] two-state H-theorem: dD/dt = −r (p − π)(logit p − logit π) ≤ 0.
  Not in Lean: the Kac ring ([A5], Sage only). The low-entropy start is not
  derived here or in Sage.
-/

import CP1_RelTemperature

namespace DTWilliams.ArrowOfTime

open Real DTWilliams.RelTemperature

/-! ### [A1] Loschmidt's test: T-even and T-odd pieces -/

/-- The clock factor φ(v) = dτ/dt is even in v. -/
theorem φ_even (v : ℝ) : φ (-v) = φ v := by
  unfold φ; rw [neg_sq]

/-- The interval dt² − dx² is unchanged by (dt, dx) ↦ (−dt, −dx). -/
theorem interval_even (dt dx : ℝ) : (-dt) ^ 2 - (-dx) ^ 2 = dt ^ 2 - dx ^ 2 := by ring

/-- The DT first-law entropy increment. -/
noncomputable def dS (dU F dx v : ℝ) : ℝ := (dU - F * dx) / φ v

/-- Reversing a process (dU, dx, v ↦ −dU, −dx, −v; F even) flips dS. -/
theorem dS_odd (dU F dx v : ℝ) : dS (-dU) F (-dx) (-v) = - dS dU F dx v := by
  unfold dS; rw [φ_even]; ring

/-- Entropy production σ = dS − dQ/T is T-odd (dQ odd, T even). -/
theorem sigma_odd (dU F dx v dQ T : ℝ) :
    dS (-dU) F (-dx) (-v) - (-dQ) / T = -(dS dU F dx v - dQ / T) := by
  rw [dS_odd]; ring

/-- Newton is T-even: if q has velocity q' and acceleration a, the reversed
trajectory t ↦ q(−t) has velocity −q'(−t) and acceleration a(−t); so any
position-dependent force law m a = f(q) is obeyed by the reversed history. -/
theorem newton_reversal {q q' a : ℝ → ℝ} (m : ℝ) (f : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q' (a t) t)
    (heq : ∀ t, m * a t = f (q t)) (t : ℝ) :
    HasDerivAt (fun s => q (-s)) (-(q' (-t))) t ∧
    HasDerivAt (fun s => -(q' (-s))) (a (-t)) t ∧
    m * a (-t) = f (q (-t)) := by
  refine ⟨?_, ?_, heq (-t)⟩
  · have := (hq (-t)).comp t (hasDerivAt_neg t)
    rw [mul_neg_one] at this
    exact this
  · have := ((hq' (-t)).comp t (hasDerivAt_neg t)).neg
    rw [mul_neg_one, neg_neg] at this
    exact this

/-! ### [A2] One orientation for all observers and clocks -/

/-- A future-directed timelike vector on the (+,−) slice. -/
def Future (u0 u1 : ℝ) : Prop := |u1| < u0

/-- Two future timelike vectors have positive Minkowski product. -/
theorem future_product {u0 u1 w0 w1 : ℝ} (hu : Future u0 u1) (hw : Future w0 w1) :
    0 < u0 * w0 - u1 * w1 := by
  unfold Future at *
  have h1 : u1 * w1 ≤ |u1| * |w1| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |u1| * |w1| < u0 * w0 :=
    mul_lt_mul'' hu hw (abs_nonneg _) (abs_nonneg _)
  linarith

/-- The future cone is closed under addition (entropy increments add with one sign). -/
theorem future_add {u0 u1 w0 w1 : ℝ} (hu : Future u0 u1) (hw : Future w0 w1) :
    Future (u0 + w0) (u1 + w1) := by
  unfold Future at *
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

lemma abs_sinh_lt_cosh (θ : ℝ) : |sinh θ| < cosh θ := by
  apply abs_lt_of_sq_lt_sq _ (cosh_pos θ).le
  have := cosh_sq_sub_sinh_sq θ
  linarith

/-- A boost of rapidity θ preserves the interval and the time orientation. -/
theorem boost_orthochronous {u0 u1 : ℝ} (hu : Future u0 u1) (θ : ℝ) :
    (cosh θ * u0 + sinh θ * u1) ^ 2 - (sinh θ * u0 + cosh θ * u1) ^ 2 = u0 ^ 2 - u1 ^ 2 ∧
    0 < cosh θ * u0 + sinh θ * u1 := by
  constructor
  · have h := cosh_sq_sub_sinh_sq θ
    linear_combination (u0 ^ 2 - u1 ^ 2) * h
  · have h := future_product (u0 := cosh θ) (u1 := -sinh θ) (w0 := u0) (w1 := u1)
      (by unfold Future; rw [abs_neg]; exact abs_sinh_lt_cosh θ) hu
    linarith

/-- Tolman bookkeeping (problem 2): redshifting heat and temperature by the same
factor a = √g₀₀ > 0 leaves the entropy increment unchanged. -/
theorem tolman_dS {a : ℝ} (ha : 0 < a) (dQ T : ℝ) : (a * dQ) / (a * T) = dQ / T :=
  mul_div_mul_left dQ T ha.ne'

/-- The clocks of problems 1–2 are positive factors, so local and remote entropy
increments have the same sign. -/
theorem clocks_forward {v g : ℝ} (hv : |v| < 1) (hg : 0 < g) {dS₀ : ℝ} (h : 0 < dS₀) :
    0 < φ v * dS₀ ∧ 0 < √g * dS₀ :=
  ⟨mul_pos (φ_pos hv) h, mul_pos (Real.sqrt_pos.mpr hg) h⟩

/-! ### [A3] The second law as an exact square -/

/-- Conduction (heat k (T₁ − T₂) into body 2): dS/dt = k (T₁ − T₂)²/(T₁T₂). -/
theorem conduction (k T1 T2 : ℝ) (h1 : T1 ≠ 0) (h2 : T2 ≠ 0) :
    k * (T1 - T2) * (1 / T2 - 1 / T1) = k * (T1 - T2) ^ 2 / (T1 * T2) := by
  field_simp

theorem conduction_nonneg {k T1 T2 : ℝ} (hk : 0 ≤ k) (h1 : 0 < T1) (h2 : 0 < T2) :
    0 ≤ k * (T1 - T2) * (1 / T2 - 1 / T1) := by
  rw [conduction k T1 T2 h1.ne' h2.ne']; positivity

/-- In a gravitational field the same square appears in Tolman temperatures aᵢTᵢ. -/
theorem conduction_tolman {k T1 T2 a1 a2 : ℝ} (hk : 0 ≤ k) (h1 : 0 < T1) (h2 : 0 < T2)
    (ha1 : 0 < a1) (ha2 : 0 < a2) :
    0 ≤ k * (a1 * T1 - a2 * T2) * (1 / (a2 * T2) - 1 / (a1 * T1)) :=
  conduction_nonneg hk (mul_pos ha1 h1) (mul_pos ha2 h2)

/-- The Loschmidt partner (k ↦ −k) has the opposite sign. -/
theorem conduction_reversed (k T1 T2 : ℝ) :
    (-k) * (T1 - T2) * (1 / T2 - 1 / T1) = -(k * (T1 - T2) * (1 / T2 - 1 / T1)) := by ring

/-! ### [A4] Two-state H-theorem -/

/-- Relative entropy of (p, 1 − p) to (pe, 1 − pe). -/
noncomputable def D (pe p : ℝ) : ℝ := p * log (p / pe) + (1 - p) * log ((1 - p) / (1 - pe))

noncomputable def logit (p : ℝ) : ℝ := log (p / (1 - p))

/-- ∂D/∂p = logit p − logit pe. -/
theorem hasDerivAt_D {pe p : ℝ} (hq0 : 0 < pe) (hq1 : pe < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (D pe) (logit p - logit pe) p := by
  have hq : 0 < 1 - p := by linarith
  have hr : 0 < 1 - pe := by linarith
  have e1 : HasDerivAt (fun x => x * log (x / pe)) (1 * log (p / pe) + p * ((1 / pe) / (p / pe))) p :=
    (hasDerivAt_id' p).mul (((hasDerivAt_id' p).div_const pe).log (div_pos hp0 hq0).ne')
  have e2 : HasDerivAt (fun x => (1 - x) * log ((1 - x) / (1 - pe)))
      ((-1) * log ((1 - p) / (1 - pe)) + (1 - p) * ((-1 / (1 - pe)) / ((1 - p) / (1 - pe)))) p := by
    have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub 1
    exact hl.mul ((hl.div_const (1 - pe)).log (div_pos hq hr).ne')
  have := e1.add e2
  unfold D
  convert this using 1
  unfold logit
  rw [log_div hp0.ne' hq.ne', log_div hq0.ne' hr.ne', log_div hp0.ne' hq0.ne',
    log_div hq.ne' hr.ne']
  field_simp
  ring

/-- logit is increasing, so (p − pe)(logit p − logit pe) ≥ 0. -/
theorem logit_monotone_product {pe p : ℝ} (hq0 : 0 < pe) (hq1 : pe < 1) (hp0 : 0 < p)
    (hp1 : p < 1) : 0 ≤ (p - pe) * (logit p - logit pe) := by
  have hq : 0 < 1 - p := by linarith
  have hr : 0 < 1 - pe := by linarith
  unfold logit
  rcases le_total p pe with h | h
  · have hle : p / (1 - p) ≤ pe / (1 - pe) := by
      rw [div_le_div_iff₀ hq hr]; nlinarith
    have := log_le_log (div_pos hp0 hq) hle
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hle : pe / (1 - pe) ≤ p / (1 - p) := by
      rw [div_le_div_iff₀ hr hq]; nlinarith
    have := log_le_log (div_pos hq0 hr) hle
    exact mul_nonneg (by linarith) (by linarith)

/-- H-theorem: along the master equation ṗ = −r (p − pe), r ≥ 0, the relative
entropy cannot increase: dD/dt = (∂D/∂p) ṗ ≤ 0. -/
theorem h_theorem {pe p r : ℝ} (hq0 : 0 < pe) (hq1 : pe < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 0 ≤ r) : (logit p - logit pe) * (-r * (p - pe)) ≤ 0 := by
  have := logit_monotone_product hq0 hq1 hp0 hp1
  nlinarith

end DTWilliams.ArrowOfTime
