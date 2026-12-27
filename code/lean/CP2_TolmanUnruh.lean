/-
  CP2 — Tolman–Ehrenfest and Unruh (classic problem 2)

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eq 45 (first law with
  integrating factor φ); GR sector as recovered in GR-SM (u⁴ = 0, g_a4 = 0, g44 = −1,
  metric independent of x⁴). Companion Sage script: Layer3/Sage/cp2_tolman_unruh.sage
  ([U1]–[U6]); problem 1: Layer1/Lean/CP1_RelTemperature.lean.

  Inputs (units G = c = ħ = k_B = 1):
    context        — static/stationary metrics with a Killing vector; Euclidean regularity.
    identification — entropy is a scalar; heat is measured locally, and a quantum of
                     conserved (Killing) energy dE∞ is dE∞/√g00 of local heat.
    premise        — U = U(v) (fixes φ).

  Result: equilibrium ⇔ T√g00 uniform (Tolman), μ√g00 uniform (Ehrenfest); radiation in
  hydrostatic equilibrium has T√g00 constant; on a rotating body the Planck–Einstein lab
  temperature is uniform (Ott's is not); the Rindler regularity condition plus Tolman gives
  the Unruh temperature a/2π; near a Schwarzschild horizon Tolman's local temperature is
  exactly Unruh × √(1 + (κρ)²).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import CP1_RelTemperature

namespace DTWilliams.TolmanUnruh

open Real

/-! ### [U1] Tolman and Ehrenfest from maximum entropy -/

/-- Entropy change when conserved energy `dE` moves from cell 2 into cell 1
    (local heat dE/√fᵢ, entropy dQ/Tᵢ in each cell's rest frame). -/
noncomputable def dS (f₁ f₂ T₁ T₂ dE : ℝ) : ℝ := dE / (√f₁ * T₁) - dE / (√f₂ * T₂)

/-- **Tolman.** Equilibrium (no entropy change for any exchange) iff T₁√f₁ = T₂√f₂. -/
theorem tolman_equilibrium {f₁ f₂ T₁ T₂ dE : ℝ} (h₁ : 0 < f₁) (h₂ : 0 < f₂)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hE : dE ≠ 0) :
    dS f₁ f₂ T₁ T₂ dE = 0 ↔ T₁ * √f₁ = T₂ * √f₂ := by
  have a₁ : 0 < √f₁ * T₁ := mul_pos (Real.sqrt_pos.mpr h₁) hT₁
  have a₂ : 0 < √f₂ * T₂ := mul_pos (Real.sqrt_pos.mpr h₂) hT₂
  unfold dS
  rw [sub_eq_zero, div_eq_div_iff a₁.ne' a₂.ne']
  constructor
  · intro h
    have := mul_left_cancel₀ hE h
    linarith
  · intro h; rw [mul_comm T₁, mul_comm T₂] at h; rw [h]

/-- **Direction of heat flow.** Energy flowing into cell 1 raises the entropy iff
    cell 1 has the lower T√g00 (not the lower T). -/
theorem heat_flows_down_tolman {f₁ f₂ T₁ T₂ dE : ℝ} (h₁ : 0 < f₁) (h₂ : 0 < f₂)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hE : 0 < dE) :
    0 < dS f₁ f₂ T₁ T₂ dE ↔ T₁ * √f₁ < T₂ * √f₂ := by
  have a₁ : 0 < √f₁ * T₁ := mul_pos (Real.sqrt_pos.mpr h₁) hT₁
  have a₂ : 0 < √f₂ * T₂ := mul_pos (Real.sqrt_pos.mpr h₂) hT₂
  unfold dS
  rw [sub_pos, div_lt_div_iff_of_pos_left hE a₂ a₁]
  constructor <;> intro h <;> linarith [mul_comm T₁ √f₁, mul_comm T₂ √f₂]

/-- **Ehrenfest.** With T√g00 = T∞ uniform, exchanging dN particles leaves the entropy
    unchanged iff μ₁√f₁ = μ₂√f₂. -/
theorem ehrenfest {f₁ f₂ μ₁ μ₂ Tinf dN : ℝ} (hT : 0 < Tinf) (hN : dN ≠ 0) :
    (-μ₁ * dN) * √f₁ / Tinf - (-μ₂ * dN) * √f₂ / Tinf = 0 ↔ μ₁ * √f₁ = μ₂ * √f₂ := by
  rw [sub_eq_zero, div_left_inj' hT.ne']
  constructor
  · intro h
    have : dN * (μ₁ * √f₁) = dN * (μ₂ * √f₂) := by linarith
    exact mul_left_cancel₀ hN this
  · intro h
    have : (-μ₁ * dN) * √f₁ = -dN * (μ₁ * √f₁) := by ring
    rw [this, h]; ring

/-! ### [U2] Heat has weight: hydrostatic equilibrium of radiation -/

/-- The equilibrium equation P' + (ρ + P) s'/s for black-body radiation
    (ρ = aT⁴, P = aT⁴/3, s = √g00) is (4/3) a T³ (T s)'/s. -/
theorem hydrostatic_factor (a T T' s s' : ℝ) (hs : s ≠ 0) :
    (4 / 3) * a * T ^ 3 * T' + (a * T ^ 4 + a * T ^ 4 / 3) * (s' / s)
      = (4 / 3) * a * T ^ 3 * (T' * s + T * s') / s := by
  field_simp
  ring

/-- **Tolman from hydrostatics.** If radiation is in hydrostatic equilibrium everywhere
    (with a > 0, T > 0, s = √g00 > 0, all differentiable) then T·√g00 is constant. -/
theorem tolman_from_hydrostatics (a : ℝ) (ha : 0 < a) (T T' s s' : ℝ → ℝ)
    (hT : ∀ x, HasDerivAt T (T' x) x) (hs : ∀ x, HasDerivAt s (s' x) x)
    (hTpos : ∀ x, 0 < T x) (hspos : ∀ x, 0 < s x)
    (heq : ∀ x, (4 / 3) * a * T x ^ 3 * T' x
      + (a * T x ^ 4 + a * T x ^ 4 / 3) * (s' x / s x) = 0) :
    ∀ x y, T x * s x = T y * s y := by
  have hprod : ∀ x, HasDerivAt (fun z => T z * s z) (T' x * s x + T x * s' x) x :=
    fun x => (hT x).mul (hs x)
  have hzero : ∀ x, T' x * s x + T x * s' x = 0 := by
    intro x
    have e := heq x
    rw [hydrostatic_factor a (T x) (T' x) (s x) (s' x) (hspos x).ne'] at e
    have hc : (4 / 3) * a * T x ^ 3 ≠ 0 := by
      have := hTpos x; positivity
    have e2 := (div_eq_zero_iff.mp e).resolve_right (hspos x).ne'
    exact (mul_eq_zero.mp e2).resolve_left hc
  have hdiff : Differentiable ℝ (fun z => T z * s z) :=
    fun x => (hprod x).differentiableAt
  have hderiv : ∀ x, deriv (fun z => T z * s z) x = 0 := by
    intro x; rw [(hprod x).deriv, hzero x]
  exact fun x y => is_const_of_deriv_eq_zero hdiff hderiv x y

/-! ### [U3] Rotation joins motion and gravity; the zeroth law picks Planck–Einstein -/

/-- The equilibrium Killing vector ξ = ∂t + ω∂φ of rigid rotation, in the flat 5D metric
    diag(1, −1, −r², −1, −1), has |ξ|² = 1 − ω²r² = φ(ωr)², the motional factor of
    problem 1 at speed v = ωr. -/
theorem rotating_norm (ω r : ℝ) (hv : |ω * r| < 1) :
    (1 : ℝ) * 1 ^ 2 - 1 * 0 ^ 2 - r ^ 2 * ω ^ 2 - 1 * 0 ^ 2 - 1 * 0 ^ 2
      = RelTemperature.φ (ω * r) ^ 2 := by
  rw [RelTemperature.φ_sq hv]; ring

/-- **Zeroth law on a rotating body.** Local (Tolman) temperature T* /φ(ωr); the
    Planck–Einstein lab temperature T_loc·φ is T* at every radius. -/
theorem planck_uniform (Tstar ω r : ℝ) (hv : |ω * r| < 1) :
    (Tstar / RelTemperature.φ (ω * r)) * RelTemperature.φ (ω * r) = Tstar :=
  div_mul_cancel₀ _ (RelTemperature.φ_pos hv).ne'

/-- Ott's lab temperature T_loc/φ = T*/φ² differs between the axis and any radius with
    ωr ≠ 0: it cannot be uniform, so it fails the zeroth law. -/
theorem ott_not_uniform (Tstar ω r : ℝ) (hT : 0 < Tstar) (hv : |ω * r| < 1)
    (hr : ω * r ≠ 0) :
    (Tstar / RelTemperature.φ (ω * r)) / RelTemperature.φ (ω * r)
      ≠ (Tstar / RelTemperature.φ (ω * 0)) / RelTemperature.φ (ω * 0) := by
  have h0 : RelTemperature.φ (ω * 0) = 1 := by simp [RelTemperature.φ]
  rw [h0, div_one, div_one, div_div]
  have hp := RelTemperature.φ_pos hv
  have hs := RelTemperature.φ_sq hv
  intro e
  have : RelTemperature.φ (ω * r) * RelTemperature.φ (ω * r) = 1 := by
    field_simp at e
    nlinarith [e]
  have hpos : 0 < (ω * r) ^ 2 := by positivity
  nlinarith [hs]

/-! ### [U4] Unruh = Tolman for a Rindler horizon -/

/-- Proper acceleration of the static Rindler observer at ξ: d/dξ log(αξ) = 1/ξ. -/
theorem rindler_acceleration {α ξ : ℝ} (hα : 0 < α) (hξ : 0 < ξ) :
    HasDerivAt (fun x => Real.log (α * x)) (1 / ξ) ξ := by
  have h := ((hasDerivAt_id' ξ).const_mul α).log (mul_pos hα hξ).ne'
  convert h using 1
  field_simp

/-- **Unruh.** Euclidean regularity fixes the period β with αβ = 2π, so the Killing
    temperature is 1/β = α/2π; Tolman's law (divide by √g00 = αξ) gives the local
    temperature (1/ξ)/2π = a/2π. -/
theorem unruh {α ξ β : ℝ} (hα : 0 < α) (hξ : 0 < ξ) (hreg : α * β = 2 * π) :
    (1 / β) / (α * ξ) = (1 / ξ) / (2 * π) := by
  have hβ : β = 2 * π / α := by field_simp; linarith
  subst hβ
  field_simp

/-! ### [U5] Black-hole limit -/

/-- Surface gravity of Schwarzschild: f = 1 − 2M/r, κ = f'(2M)/2 = 1/(4M). -/
theorem schwarzschild_kappa {M : ℝ} (hM : 0 < M) :
    HasDerivAt (fun r => 1 - 2 * M / r) (2 * (1 / (4 * M))) (2 * M) := by
  have hM2 : (2 * M) ≠ 0 := by positivity
  have h := ((hasDerivAt_id' (2 * M)).inv hM2).const_mul (2 * M) |>.const_sub 1
  convert h using 1
  · ext r; simp [div_eq_mul_inv]
  · field_simp; ring

/-- Near the horizon, at r = 2M + ρ²/(8M) (ρ = proper distance to leading order),
    f = x/(1 + x) exactly with x = (κρ)², κ = 1/(4M): the Rindler form (κρ)² to leading order. -/
theorem near_horizon {M ρ : ℝ} (hM : 0 < M) :
    1 - 2 * M / (2 * M + ρ ^ 2 / (8 * M))
      = (ρ / (4 * M)) ^ 2 / (1 + (ρ / (4 * M)) ^ 2) := by
  have h1 : 0 < 2 * M + ρ ^ 2 / (8 * M) := by positivity
  have h2 : 0 < 1 + (ρ / (4 * M)) ^ 2 := by positivity
  field_simp
  ring

/-- **Hawking → Unruh.** Tolman's local temperature T_H/√f, with T_H = κ/2π and the
    near-horizon f above, is exactly the Unruh value 1/(2πρ) times √(1 + (κρ)²). -/
theorem tolman_near_horizon {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    (κ / (2 * π)) / √((κ * ρ) ^ 2 / (1 + (κ * ρ) ^ 2))
      = (1 / (2 * π * ρ)) * √(1 + (κ * ρ) ^ 2) := by
  have hx : 0 < 1 + (κ * ρ) ^ 2 := by positivity
  have hs : 0 < √(1 + (κ * ρ) ^ 2) := Real.sqrt_pos.mpr hx
  rw [Real.sqrt_div' _ hx.le, Real.sqrt_sq (by positivity)]
  field_simp

end DTWilliams.TolmanUnruh
