/-
  CP4 — Equivalence of inertial and gravitational mass (classic problem 4)

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eqs 58–63: the
  entropy principle δ∫γ ds = 0 and the 5-force γ f_k = ∂_k γ − a₀ u⁴ u_k (Eq 62).
  Williams (2011) Ch. 10: "gravitational and inertial mass are equal".
  Companion Sage script: Layer3/Sage/cp4_equivalence_principle.sage ([E1]–[E5]);
  builds on Layer3/Sage/test_body_motion.sage.

  Inputs (units c = 1 except [E4]):
    context        — GR-SM selected case (g_a4 = 0, g44 = −1, x⁴-independent metric).
    identification — x⁴ = γ/a₀; the body's weight in the action is γ.
    premise        — RELAXED: u⁴ ≠ 0 allowed, composition dependent.

  Results:
    [E1] γ multiplies the whole Lagrangian, so it factors out of the momentum and
         the force: m_inertial = m_gravitational = γ; Newtonian a = −Φ′.
    [E2] a force along the velocity only reparametrises: x = y ∘ σ with y a
         geodesic obeys x″ + Γ x′x′ = (σ″/σ′) x′; du/ds = −ε u keeps u¹/u⁰ fixed.
    [E3] Eq 62's u⁴ term is parallel to u, so WEP survives u⁴ ≠ 0 (η = 0).
    [E4] MICROSCOPE bound on an x⁴-dependent metric is not useful (numbers).
    [E5] Nordtvedt η_N = 4β − γ − 3 = 0 at β = γ = 1.
  Not in Lean: the compact-body Gaussian integrals of [E3] (Sage only).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace DTWilliams.EquivalencePrinciple

open Real

/-! ### [E1] One γ for inertia and weight -/

/-- The weak-field Lagrangian per unit γ: √(1 + 2Φ − v²). -/
noncomputable def ℓ (Φ v : ℝ) : ℝ := √(1 + 2 * Φ - v ^ 2)

/-- Inertial side: ∂/∂v [γ ℓ] = γ · (−v/ℓ). The body enters only through the factor γ. -/
theorem momentum_linear_in_gamma (γ Φ : ℝ) {v : ℝ} (h : 0 < 1 + 2 * Φ - v ^ 2) :
    HasDerivAt (fun w => γ * ℓ Φ w) (γ * (-v / ℓ Φ v)) v := by
  have h1 : HasDerivAt (fun w : ℝ => 1 + 2 * Φ - w ^ 2) (-(2 * v)) v := by
    simpa using (hasDerivAt_pow 2 v).const_sub (1 + 2 * Φ)
  have h2 := (h1.sqrt h.ne').const_mul γ
  unfold ℓ
  convert h2 using 2
  rw [neg_div, neg_div, mul_div_mul_left _ _ two_ne_zero]

/-- Gravitational side: ∂/∂Φ [γ ℓ] = γ · (1/ℓ). Same factor γ. -/
theorem force_linear_in_gamma (γ v : ℝ) {Φ : ℝ} (h : 0 < 1 + 2 * Φ - v ^ 2) :
    HasDerivAt (fun P => γ * ℓ P v) (γ * (1 / ℓ Φ v)) Φ := by
  have h1 : HasDerivAt (fun P : ℝ => 1 + 2 * P - v ^ 2) 2 Φ := by
    simpa using (((hasDerivAt_id' Φ).const_mul 2).const_add 1).sub_const (v ^ 2)
  have h2 := (h1.sqrt h.ne').const_mul γ
  unfold ℓ
  convert h2 using 2
  field_simp

/-- Hence the equation of motion γ·E = 0 is equivalent to E = 0 for any body (γ ≠ 0):
inertial and gravitational mass are the same γ. -/
theorem gamma_cancels {γ E : ℝ} (hγ : γ ≠ 0) : γ * E = 0 ↔ E = 0 := by
  constructor
  · intro h; rcases mul_eq_zero.mp h with h | h
    · exact absurd h hγ
    · exact h
  · intro h; rw [h, mul_zero]

/-- Newtonian free fall: γ a = −γ Φ′ gives a = −Φ′, the same for every body. -/
theorem newton_universal {γ a dΦ : ℝ} (hγ : γ ≠ 0) (h : γ * a = -(γ * dΦ)) : a = -dΦ := by
  have : γ * (a + dΦ) = 0 := by linarith
  linarith [(gamma_cancels hγ).mp this]

/-! ### [E2] A force along the velocity only reparametrises -/

/-- Chain rule to second order for x = y ∘ σ (one component): x′ = y′(σ) σ′ has derivative
y″(σ) σ′² + y′(σ) σ″. Here y1 = y′, y2 = y″, σ1 = σ′, σ2 = σ″. -/
theorem second_derivative_comp {y1 y2 σ σ1 σ2 : ℝ → ℝ} {t : ℝ}
    (hy1 : HasDerivAt y1 (y2 (σ t)) (σ t)) (hσ : HasDerivAt σ (σ1 t) t)
    (hσ1 : HasDerivAt σ1 (σ2 t) t) :
    HasDerivAt (fun s => y1 (σ s) * σ1 s)
      (y2 (σ t) * σ1 t * σ1 t + y1 (σ t) * σ2 t) t := by
  exact (hy1.comp t hσ).mul hσ1

/-- Reparametrisation lemma at a point, n components, generic connection Γ:
if y″ = −Γ y′y′ and x′ = σ′ y′, x″ = σ′² y″ + σ″ y′ (chain rule), then
x″ + Γ x′x′ = (σ″/σ′) x′. -/
theorem reparam {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ) (y1 y2 x1 x2 : Fin n → ℝ)
    {s1 s2 : ℝ} (hs : s1 ≠ 0)
    (hgeo : ∀ a, y2 a = -∑ b, ∑ c, Γ a b c * y1 b * y1 c)
    (hx1 : ∀ a, x1 a = s1 * y1 a) (hx2 : ∀ a, x2 a = s1 ^ 2 * y2 a + s2 * y1 a) (a : Fin n) :
    x2 a + ∑ b, ∑ c, Γ a b c * x1 b * x1 c = (s2 / s1) * x1 a := by
  have hsum : ∑ b, ∑ c, Γ a b c * x1 b * x1 c = s1 ^ 2 * ∑ b, ∑ c, Γ a b c * y1 b * y1 c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hx1 b, hx1 c]; ring
  rw [hsum, hx2 a, hgeo a, hx1 a]
  field_simp
  ring

/-- du^μ/ds = −ε u^μ leaves the 3-velocity u¹/u⁰ unchanged. -/
theorem three_velocity_fixed {u0 u1 ε : ℝ → ℝ} {s : ℝ}
    (h0 : HasDerivAt u0 (-(ε s) * u0 s) s) (h1 : HasDerivAt u1 (-(ε s) * u1 s) s)
    (hu : u0 s ≠ 0) : HasDerivAt (fun r => u1 r / u0 r) 0 s := by
  have h := h1.div h0 hu
  convert h using 1
  field_simp
  ring

/-! ### [E3] Eq 62's u⁴ term is parallel to u -/

/-- The u⁴ force f = −(a₀u⁴/γ) u has no component transverse to u: f_i u_j − f_j u_i = 0. -/
theorem u4_force_parallel {n : ℕ} (a0 u4 γ : ℝ) (u : Fin n → ℝ) (i j : Fin n) :
    (-(a0 * u4 / γ) * u i) * u j - (-(a0 * u4 / γ) * u j) * u i = 0 := by ring

/-! ### [E4] MICROSCOPE and an x⁴-dependent metric (SI numbers) -/

/-- u⁴ = H₀ρ/(a₀c): Pt − Ti ≈ 3.4e-30 (H₀ = 2.2e-18 s⁻¹, a₀ = 3.65e7 kg m⁻⁴). -/
theorem delta_u4 :
    (3e-30 : ℝ) < 2.2e-18 * 21.45e3 / (3.65e7 * 2.99792458e8)
      - 2.2e-18 * 4.51e3 / (3.65e7 * 2.99792458e8) ∧
    2.2e-18 * 21.45e3 / (3.65e7 * 2.99792458e8)
      - 2.2e-18 * 4.51e3 / (3.65e7 * 2.99792458e8) < (4e-30 : ℝ) := by
  constructor <;> norm_num

/-- With Δa = 2 c k₄ v Δu⁴ < η g (η = 4e-15, g = 7.9, v = 7.5e3, Δu⁴ ≥ 3e-30), the bound on
k₄ is above 1e3 per metre: MICROSCOPE allows a large x⁴-gradient. -/
theorem microscope_weak : (1e3 : ℝ) < 4e-15 * 7.9 / (2 * 2.99792458e8 * 7.5e3 * 4e-30) := by
  norm_num

/-! ### [E5] Strong EP -/

/-- Nordtvedt parameter η_N = 4β − γ − 3 vanishes at GR's β = γ = 1 (recovered by DT). -/
theorem nordtvedt_zero : (4 : ℝ) * 1 - 1 - 3 = 0 := by norm_num

end DTWilliams.EquivalencePrinciple
