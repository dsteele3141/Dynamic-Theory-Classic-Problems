/-
  CP9 — The problem of time (classic problem 9)

  SOURCE (primary): cp1/cp2 (DT's one temperature rule T_remote = T_proper dτ/dt:
  Planck–Einstein for motion, Tolman for gravity, Unruh for acceleration); cp3 (one arrow);
  the DT action δ∫γ ds = 0 (CP4 source). Companion Sage script:
  Layer3/Sage/cp9_problem_of_time.sage ([P1]–[P5]).
  Context: canonical GR / FRW minisuperspace (DeWitt 1967); Schutz fluid clock (Schutz 1970/71,
  Lapchinskii–Rubakov 1977); thermal time hypothesis (Connes–Rovelli 1994, a PREMISE here);
  Bisognano–Wichmann (1975/76).

  Results:
    [P1] particle_H_zero, particle_constraint, dt5_H_zero, dt5_constraint (H ≡ 0 for
         reparametrisation-invariant actions, DT's 5D particle included); minisuperspace_H
         (H = N C), lapse_equation (∂L/∂N = −C).
    [P2] fluid_affine (constraint linear in p_T), radiation_conformal (N = a: aC = −p_a²/2 + p_T),
         radiation_solution, oscillator_level (Ψ = a e^{−a²/2}: H_a Ψ = (3/2)Ψ, Ψ(0) = 0).
    [P3] log_ratio, modular_eq_heisenberg (ρ^{is}Aρ^{−is} = Heisenberg at t = −βs, entrywise),
         modular_generator (−log p = βE + log Z), mean_K (⟨K⟩ = β⟨E⟩ + log Z), kms (any n).
    [P4] planck_einstein_invariant, ott_not_invariant, tolman_thermal, tolman_iff,
         unruh_thermal, conformal_thermal.
    [P5] tick_cmb, tick_300K.
  Not in Lean: the dust solution a ∝ t^{2/3} (Sage only).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace DTWilliams.ProblemOfTime

open Real

/-! ## [P1] The frozen formalism -/

/-- L = −m √(ṫ² − ẋ²); p_t = −m ṫ/s, p_x = m ẋ/s with s = √(ṫ² − ẋ²): H = ṫ p_t + ẋ p_x − L = 0. -/
theorem particle_H_zero (m td xd : ℝ) (h : 0 < td ^ 2 - xd ^ 2) :
    let s := Real.sqrt (td ^ 2 - xd ^ 2)
    td * (-m * td / s) + xd * (m * xd / s) - (-m * s) = 0 := by
  intro s
  have hs : s ^ 2 = td ^ 2 - xd ^ 2 := Real.sq_sqrt h.le
  have s0 : 0 < s := Real.sqrt_pos.mpr h
  field_simp
  rw [hs]; ring

theorem particle_constraint (m td xd : ℝ) (h : 0 < td ^ 2 - xd ^ 2) :
    let s := Real.sqrt (td ^ 2 - xd ^ 2)
    (-m * td / s) ^ 2 - (m * xd / s) ^ 2 = m ^ 2 := by
  intro s
  have hs : s ^ 2 = td ^ 2 - xd ^ 2 := Real.sq_sqrt h.le
  have s0 : 0 < s := Real.sqrt_pos.mpr h
  field_simp
  rw [hs]

/-- DT's 5D particle, L = −γ √(ṫ² − ẋ² − ẋ₄²) (g₄₄ = −1): H ≡ 0 too. -/
theorem dt5_H_zero (g td xd x4d : ℝ) (h : 0 < td ^ 2 - xd ^ 2 - x4d ^ 2) :
    let s := Real.sqrt (td ^ 2 - xd ^ 2 - x4d ^ 2)
    td * (-g * td / s) + xd * (g * xd / s) + x4d * (g * x4d / s) - (-g * s) = 0 := by
  intro s
  have hs : s ^ 2 = td ^ 2 - xd ^ 2 - x4d ^ 2 := Real.sq_sqrt h.le
  have s0 : 0 < s := Real.sqrt_pos.mpr h
  field_simp
  rw [hs]; ring

theorem dt5_constraint (g td xd x4d : ℝ) (h : 0 < td ^ 2 - xd ^ 2 - x4d ^ 2) :
    let s := Real.sqrt (td ^ 2 - xd ^ 2 - x4d ^ 2)
    (-g * td / s) ^ 2 - (g * xd / s) ^ 2 - (g * x4d / s) ^ 2 = g ^ 2 := by
  intro s
  have hs : s ^ 2 = td ^ 2 - xd ^ 2 - x4d ^ 2 := Real.sq_sqrt h.le
  have s0 : 0 < s := Real.sqrt_pos.mpr h
  field_simp
  rw [hs]

/-- FRW minisuperspace Lagrangian with lapse N and scalar field φ. -/
noncomputable def Lms (a N ad phd k V : ℝ) : ℝ :=
  -a * ad ^ 2 / (2 * N) + a ^ 3 * phd ^ 2 / (2 * N) - N * a ^ 3 * V + N * k * a / 2

/-- The Hamiltonian constraint C(a, p_a, p_φ). -/
noncomputable def Cms (a pa pph k V : ℝ) : ℝ :=
  -pa ^ 2 / (2 * a) + pph ^ 2 / (2 * a ^ 3) + a ^ 3 * V - k * a / 2

theorem minisuperspace_H (a N ad phd k V : ℝ) (ha : 0 < a) (hN : 0 < N) :
    let pa := -a * ad / N
    let pph := a ^ 3 * phd / N
    ad * pa + phd * pph - Lms a N ad phd k V = N * Cms a pa pph k V := by
  intro pa pph
  simp only [Lms, Cms, pa, pph]
  field_simp
  ring

/-- The lapse equation: ∂L/∂N = −C, so N is a multiplier and C = 0 on shell (Wheeler–DeWitt). -/
theorem lapse_equation (a N ad phd k V : ℝ) (ha : 0 < a) (hN : 0 < N) :
    HasDerivAt (fun n => Lms a n ad phd k V)
      (-Cms a (-a * ad / N) (a ^ 3 * phd / N) k V) N := by
  have c1 : HasDerivAt (fun n : ℝ => n⁻¹) (-(N ^ 2)⁻¹) N := hasDerivAt_inv hN.ne'
  have h : HasDerivAt (fun n => (-a * ad ^ 2 / 2 + a ^ 3 * phd ^ 2 / 2) * n⁻¹ +
      (-a ^ 3 * V + k * a / 2) * n)
      ((-a * ad ^ 2 / 2 + a ^ 3 * phd ^ 2 / 2) * (-(N ^ 2)⁻¹) + (-a ^ 3 * V + k * a / 2) * 1) N :=
    (c1.const_mul _).add ((hasDerivAt_id N).const_mul _)
  have e : (fun n => Lms a n ad phd k V) = fun n => (-a * ad ^ 2 / 2 + a ^ 3 * phd ^ 2 / 2) * n⁻¹ +
      (-a ^ 3 * V + k * a / 2) * n := by
    funext n; simp only [Lms]; field_simp; ring
  rw [e]
  convert h using 1
  simp only [Cms]
  field_simp
  ring

/-! ## [P2] A thermodynamic clock: the Schutz fluid -/

/-- Constraint with a fluid of equation of state w: affine in p_T (first order ⇒ Schrödinger). -/
theorem fluid_affine (a pa pT k w : ℝ) :
    -pa ^ 2 / (2 * a) - k * a / 2 + pT * a ^ (-(3 * w)) =
      (-pa ^ 2 / (2 * a) - k * a / 2) + pT * a ^ (-(3 * w)) := rfl

/-- Radiation (w = 1/3) in conformal gauge N = a: N C = −p_a²/2 − k a²/2 + p_T. -/
theorem radiation_conformal (a pa pT k : ℝ) (ha : 0 < a) :
    a * (-pa ^ 2 / (2 * a) - k * a / 2 + pT * a ^ (-(3 * (1 / 3 : ℝ)))) =
      -pa ^ 2 / 2 - k * a ^ 2 / 2 + pT := by
  have : a ^ (-(3 * (1 / 3 : ℝ))) = a⁻¹ := by
    rw [show -(3 * (1 / 3 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [this]; field_simp

/-- Flat radiation, H = −p_a²/2 + p_T: a' = −p_a, p_a' = 0 is solved by a = c₁η + c₀. -/
theorem radiation_solution (c0 c1 η : ℝ) :
    HasDerivAt (fun e => c1 * e + c0) c1 η ∧ HasDerivAt (fun _ : ℝ => -c1) 0 η := by
  constructor
  · simpa using ((hasDerivAt_id η).const_mul c1).add_const c0
  · exact hasDerivAt_const η _

/-- Closed radiation universe: H_a = p_a²/2 + a²/2 (oscillator). Ψ = a e^{−a²/2} has
    Ψ' = (1 − a²) e^{−a²/2}, Ψ'' = (a³ − 3a) e^{−a²/2}, so −Ψ''/2 + a²Ψ/2 = (3/2)Ψ, Ψ(0) = 0. -/
theorem psi_deriv (x : ℝ) :
    HasDerivAt (fun a => a * exp (-a ^ 2 / 2)) ((1 - x ^ 2) * exp (-x ^ 2 / 2)) x := by
  have he : HasDerivAt (fun a => exp (-a ^ 2 / 2)) (exp (-x ^ 2 / 2) * (-x)) x := by
    have : HasDerivAt (fun a : ℝ => -a ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1; ring
    exact this.exp
  convert (hasDerivAt_id' x).mul he using 1
  ring

theorem psi_deriv2 (x : ℝ) :
    HasDerivAt (fun a => (1 - a ^ 2) * exp (-a ^ 2 / 2)) ((x ^ 3 - 3 * x) * exp (-x ^ 2 / 2)) x := by
  have he : HasDerivAt (fun a => exp (-a ^ 2 / 2)) (exp (-x ^ 2 / 2) * (-x)) x := by
    have : HasDerivAt (fun a : ℝ => -a ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1; ring
    exact this.exp
  have hp : HasDerivAt (fun a : ℝ => 1 - a ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 1
    convert this using 1; simp
  convert hp.mul he using 1
  ring

theorem oscillator_level (x : ℝ) :
    -((x ^ 3 - 3 * x) * exp (-x ^ 2 / 2)) / 2 + x ^ 2 * (x * exp (-x ^ 2 / 2)) / 2 =
      (3 / 2) * (x * exp (-x ^ 2 / 2)) ∧ (0 : ℝ) * exp (-(0 : ℝ) ^ 2 / 2) = 0 := by
  constructor
  · ring
  · simp

/-! ## [P3] Thermal time: modular flow of a Gibbs state (premise: Connes–Rovelli) -/

/-- Gibbs weights p_j = e^{−βE_j}/Z. -/
noncomputable def gibbs (β Z : ℝ) (E : ℝ) : ℝ := exp (-β * E) / Z

theorem modular_generator (β Z E : ℝ) (hZ : 0 < Z) : -Real.log (gibbs β Z E) = β * E + Real.log Z := by
  unfold gibbs
  rw [Real.log_div (exp_pos _).ne' hZ.ne', Real.log_exp]; ring

theorem log_ratio (β Z Ej Ek : ℝ) (hZ : 0 < Z) :
    Real.log (gibbs β Z Ej) - Real.log (gibbs β Z Ek) = -β * (Ej - Ek) := by
  have h1 := modular_generator β Z Ej hZ
  have h2 := modular_generator β Z Ek hZ
  linarith

/-- Entrywise: (ρ^{is} A ρ^{−is})_{jk} = e^{is(log p_j − log p_k)} A_{jk} equals the Heisenberg
    entry (e^{iHt} A e^{−iHt})_{jk} = e^{it(E_j − E_k)} A_{jk} at t = −βs. -/
theorem modular_eq_heisenberg (β Z s Ej Ek : ℝ) (A : ℂ) (hZ : 0 < Z) :
    Complex.exp (Complex.I * s * ((Real.log (gibbs β Z Ej) : ℂ) - Real.log (gibbs β Z Ek))) * A =
      Complex.exp (Complex.I * ((-β * s : ℝ) : ℂ) * ((Ej : ℂ) - Ek)) * A := by
  have h := log_ratio β Z Ej Ek hZ
  have hc : ((Real.log (gibbs β Z Ej) : ℂ) - Real.log (gibbs β Z Ek)) = ((-β * (Ej - Ek) : ℝ) : ℂ) := by
    rw [← h]; push_cast; ring
  rw [hc]; congr 2; push_cast; ring

/-- ⟨K⟩ = β⟨E⟩ + log Z (= the Gibbs entropy S/k): the thermal clock's generator has mean S. -/
theorem mean_K {n : ℕ} (β Z : ℝ) (E : Fin n → ℝ) (hZ : 0 < Z)
    (hnorm : ∑ j, gibbs β Z (E j) = 1) :
    ∑ j, gibbs β Z (E j) * (-Real.log (gibbs β Z (E j))) =
      β * ∑ j, gibbs β Z (E j) * E j + Real.log Z := by
  simp_rw [modular_generator β Z _ hZ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hnorm,
    one_mul, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

/-- The KMS weight identity: p_j e^{i(t+iβ)(E_k − E_j)} = p_k e^{it(E_k − E_j)}. -/
theorem kms_weight (β Z t Ej Ek : ℝ) :
    (gibbs β Z Ej : ℂ) * Complex.exp (Complex.I * ((t : ℂ) + Complex.I * β) * ((Ek : ℂ) - Ej)) =
      (gibbs β Z Ek : ℂ) * Complex.exp (Complex.I * t * ((Ek : ℂ) - Ej)) := by
  unfold gibbs
  push_cast
  have : Complex.I * ((t : ℂ) + Complex.I * β) * ((Ek : ℂ) - Ej) =
      Complex.I * t * ((Ek : ℂ) - Ej) + (-(β : ℂ) * Ek - (-(β : ℂ) * Ej)) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [this, Complex.exp_add, Complex.exp_sub]
  field_simp

/-- KMS at inverse temperature β, any finite level system:
    ⟨A α_{t+iβ}(B)⟩ = ⟨α_t(B) A⟩. -/
theorem kms {n : ℕ} (β Z t : ℝ) (E : Fin n → ℝ) (A B : Fin n → Fin n → ℂ) :
    ∑ j, ∑ k, (gibbs β Z (E j) : ℂ) * A j k *
        (Complex.exp (Complex.I * ((t : ℂ) + Complex.I * β) * ((E k : ℂ) - E j)) * B k j) =
      ∑ j, ∑ k, (gibbs β Z (E j) : ℂ) *
        (Complex.exp (Complex.I * t * ((E j : ℂ) - E k)) * B j k) * A k j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  have := kms_weight β Z t (E j) (E k)
  calc (gibbs β Z (E j) : ℂ) * A j k *
        (Complex.exp (Complex.I * ((t : ℂ) + Complex.I * β) * ((E k : ℂ) - E j)) * B k j)
      = ((gibbs β Z (E j) : ℂ) *
          Complex.exp (Complex.I * ((t : ℂ) + Complex.I * β) * ((E k : ℂ) - E j))) * B k j * A j k := by
        ring
    _ = (gibbs β Z (E k) : ℂ) * (Complex.exp (Complex.I * t * ((E k : ℂ) - E j)) * B k j) * A j k := by
        rw [this]; ring

/-! ## [P4] DT's temperature rule makes thermal time ds = k T dτ/ħ a scalar -/

/-- Motion, Planck–Einstein (DT, problem 1): T_lab = T₀/γ, dt_lab = γ dτ ⇒ T_lab dt_lab = T₀ dτ. -/
theorem planck_einstein_invariant (T0 dτ γ : ℝ) (hγ : 0 < γ) : (T0 / γ) * (γ * dτ) = T0 * dτ := by
  field_simp

/-- Ott's rule T_lab = γT₀ gives γ² T₀ dτ: not invariant for γ > 1. -/
theorem ott_not_invariant (T0 dτ γ : ℝ) (hT : 0 < T0) (hd : 0 < dτ) (hγ : 1 < γ) :
    (γ * T0) * (γ * dτ) = γ ^ 2 * T0 * dτ ∧ (γ * T0) * (γ * dτ) ≠ T0 * dτ := by
  refine ⟨by ring, ?_⟩
  have : 1 < γ ^ 2 := by nlinarith
  have hp : 0 < T0 * dτ := mul_pos hT hd
  intro h; nlinarith

/-- Gravity: T_loc = T_∞/√g₀₀, dτ = √g₀₀ dt ⇒ T_loc dτ = T_∞ dt (thermal time = Killing time). -/
theorem tolman_thermal (Tinf g00 dt : ℝ) (hg : 0 < g00) :
    (Tinf / Real.sqrt g00) * (Real.sqrt g00 * dt) = Tinf * dt := by
  have : 0 < Real.sqrt g00 := Real.sqrt_pos.mpr hg
  field_simp

/-- Conversely: the rate T √g₀₀ is stationary in r iff T'/T = −g₀₀'/(2g₀₀) (Tolman–Ehrenfest). -/
theorem tolman_iff (T T' g g' : ℝ) (hT : 0 < T) (hg : 0 < g) :
    T' * Real.sqrt g + T * (g' / (2 * Real.sqrt g)) = 0 ↔ T' / T = -g' / (2 * g) := by
  have s0 : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hs : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  rw [div_eq_div_iff hT.ne' (by positivity)]
  constructor
  · intro h
    have : T' * Real.sqrt g * (2 * Real.sqrt g) + T * g' = 0 := by
      field_simp at h; linarith
    linear_combination this - 2 * T' * hs
  · intro h
    field_simp
    linear_combination h + 2 * T' * hs

/-- Rindler wedge (Bisognano–Wichmann): rapidity η = 2πs, observer proper time τ = η/a,
    so ds/dτ = a/2π: k T/ħ = a/2π (Unruh). -/
theorem unruh_thermal (acc s : ℝ) (ha : 0 < acc) :
    HasDerivAt (fun s => 2 * π * s / acc) (2 * π / acc) s ∧ 1 / (2 * π / acc) = acc / (2 * π) := by
  constructor
  · have := ((hasDerivAt_id s).const_mul (2 * π)).div_const acc
    simpa using this
  · field_simp

/-- FRW radiation: T = T₀a₀/a, dt = a dη ⇒ T dt = T₀a₀ dη (thermal time = conformal time). -/
theorem conformal_thermal (T0 a0 a dη : ℝ) (ha : 0 < a) : (T0 * a0 / a) * (a * dη) = T0 * a0 * dη := by
  field_simp

/-! ## [P5] One thermal-time unit ħ/kT -/

theorem tick_cmb :
    (2.80e-12 : ℝ) < 1.054571817e-34 / 1.380649e-23 / 2.7255 ∧
      (1.054571817e-34 : ℝ) / 1.380649e-23 / 2.7255 < 2.81e-12 := by norm_num

theorem tick_300K :
    (2.54e-14 : ℝ) < 1.054571817e-34 / 1.380649e-23 / 300 ∧
      (1.054571817e-34 : ℝ) / 1.380649e-23 / 300 < 2.55e-14 := by norm_num

end DTWilliams.ProblemOfTime
