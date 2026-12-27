/-
  CP17 — Relativistic heat conduction (classic problem 17)

  SOURCE (primary): cp2 (Tolman: T √g₀₀ = const), cp3 (one arrow, entropy = proper time),
  cp5 (premise: a first-law force is a function of the state, so the acceleration cannot enter).
  Companion Sage script: Layer1/Sage/cp17_heat_conduction.sage ([H1]–[H6]).
  Context: Fourier 1822; Eckart 1940; Landau–Lifshitz 1959; Cattaneo 1958; Israel–Stewart 1979;
  Hiscock–Lindblom 1983/85; Gavassino–Antonelli–Haskell 2022.

  Results:
    [H1] tolman_no_flux (Eckart's X = ∂T + T a vanishes for T = T∞/N, a = N'/N), fourier_flows
         (∂T alone is nonzero there).
    [H2] entropy_production (κ X²/T² ≥ 0).
    [H3] eckart_growth (k = 0 mode grows at (e+p)/(κT) > 0), water_eckart (2.2e-35 s).
    [H4] landau_form (Gibbs–Duhem: ∂T/T − ∂p/(e+p) = −(nT/(e+p)) ∂(μ/T)), tolman_kept.
    [H5] diffusion_boost (growth 1/(γ D v²) > 0), cattaneo_root (ω' = −i/(γ(τ − D v²))),
         cattaneo_stable_iff, causal_all_v (τ ≥ D ⇒ stable for |v| < 1), acausal_grows
         (τ < D ⇒ some |v| < 1 grows), front_speed (D/τ ≤ 1 ↔ D ≤ τ), extended_entropy.
    [H6] water_D, water_tau_min.
  Not in Lean: the fluid dispersion relations and their 300-bit roots, the fluid threshold
  τ_c = 0.02985 and the heat-kernel erfc fraction (Sage).
-/

import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace DTWilliams.HeatConduction

open Real

/-! ## [H1] Tolman selects Eckart's driving force -/

/-- T = T∞/N with a = N'/N: ∂T + T a = 0. -/
theorem tolman_no_flux (N : ℝ → ℝ) (N1 Tinf x : ℝ) (hN : HasDerivAt N N1 x) (h0 : N x ≠ 0) :
    HasDerivAt (fun y => Tinf * (N y)⁻¹) (Tinf * (-N1 / N x ^ 2)) x ∧
    Tinf * (-N1 / N x ^ 2) + Tinf * (N x)⁻¹ * (N1 / N x) = 0 := by
  refine ⟨(hN.inv h0).const_mul Tinf, ?_⟩
  field_simp
  ring

/-- Fourier's driving force ∂T alone is nonzero in the same equilibrium. -/
theorem fourier_flows (N1 Tinf Nx : ℝ) (hT : Tinf ≠ 0) (h1 : N1 ≠ 0) (h0 : Nx ≠ 0) :
    Tinf * (-N1 / Nx ^ 2) ≠ 0 :=
  mul_ne_zero hT (div_ne_zero (neg_ne_zero.mpr h1) (pow_ne_zero 2 h0))

/-! ## [H2] Second law -/

theorem entropy_production (κ X T : ℝ) (hκ : 0 ≤ κ) : 0 ≤ κ * X ^ 2 / T ^ 2 := by
  positivity

/-! ## [H3] Eckart: unstable at rest -/

/-- k = 0: (e+p)(−iω) δv + (−iω) δq = 0 with δq = iωκT δv; ω = iG gives h − GκT = 0. -/
theorem eckart_growth (h κ T : ℝ) (hh : 0 < h) (hκ : 0 < κ) (hT : 0 < T) :
    h - h / (κ * T) * κ * T = 0 ∧ 0 < h / (κ * T) := by
  refine ⟨?_, by positivity⟩
  field_simp
  ring

theorem water_eckart :
    (2e-35 : ℝ) < 0.6 * 293 / (1000 * 2.99792458e8 ^ 2 * 2.99792458e8 ^ 2) ∧
    0.6 * 293 / (1000 * 2.99792458e8 ^ 2 * 2.99792458e8 ^ 2) < (2.4e-35 : ℝ) := by
  constructor <;> norm_num

/-! ## [H4] Reduction of order: Landau's form -/

theorem landau_form (s n T μ dT dμ : ℝ) (hT : T ≠ 0) (hE : T * s + μ * n ≠ 0) :
    dT / T - (s * dT + n * dμ) / (T * s + μ * n) =
      -(n * T / (T * s + μ * n)) * (dμ / T - μ * dT / T ^ 2) := by
  have hE' : T * s + n * μ ≠ 0 := by rwa [mul_comm n μ]
  field_simp
  ring

/-- Hydrostatic ∂p = −(e+p) a: the reduced term −T ∂p/(e+p) equals Eckart's T a. -/
theorem tolman_kept (T ρ a : ℝ) (hρ : ρ ≠ 0) : -T * (-(ρ * a)) / ρ = T * a := by
  field_simp

/-! ## [H5] Moving observers -/

/-- Diffusion seen at k' = 0: ω' = iG with γ G = D γ² v² G², G = 1/(γ D v²) > 0. -/
theorem diffusion_boost (γ D v : ℝ) (hγ : 0 < γ) (hD : 0 < D) (hv : v ≠ 0) :
    γ * (1 / (γ * D * v ^ 2)) = D * γ ^ 2 * v ^ 2 * (1 / (γ * D * v ^ 2)) ^ 2 ∧
    0 < 1 / (γ * D * v ^ 2) := by
  have hv2 : 0 < v ^ 2 := by positivity
  refine ⟨?_, by positivity⟩
  field_simp

/-- Cattaneo τω² + iω − Dk² = 0 at k' = 0, ω' = iG: −τγ²G² − γG + Dγ²v²G² = 0. -/
theorem cattaneo_root (γ D v τ : ℝ) (hγ : γ ≠ 0) (h : τ - D * v ^ 2 ≠ 0) :
    -τ * γ ^ 2 * (-1 / (γ * (τ - D * v ^ 2))) ^ 2 - γ * (-1 / (γ * (τ - D * v ^ 2))) +
      D * γ ^ 2 * v ^ 2 * (-1 / (γ * (τ - D * v ^ 2))) ^ 2 = 0 := by
  field_simp
  ring

theorem cattaneo_stable_iff (γ D v τ : ℝ) (hγ : 0 < γ) :
    -1 / (γ * (τ - D * v ^ 2)) < 0 ↔ D * v ^ 2 < τ := by
  constructor
  · intro h
    by_contra hc
    replace hc := not_lt.mp hc
    have : γ * (τ - D * v ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith)
    have : 0 ≤ -1 / (γ * (τ - D * v ^ 2)) := div_nonneg_of_nonpos (by norm_num) this
    linarith
  · intro h
    have : 0 < γ * (τ - D * v ^ 2) := mul_pos hγ (by linarith)
    exact div_neg_of_neg_of_pos (by norm_num) this

theorem causal_all_v (D τ v : ℝ) (hD : 0 < D) (hτ : D ≤ τ) (hv : v ^ 2 < 1) :
    D * v ^ 2 < τ := by
  nlinarith

theorem acausal_grows (D τ : ℝ) (hD : 0 < D) (hτ0 : 0 ≤ τ) (hτ : τ < D) :
    ∃ v : ℝ, v ^ 2 < 1 ∧ τ < D * v ^ 2 := by
  refine ⟨Real.sqrt ((τ + D) / (2 * D)), ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
    linarith
  · rw [Real.sq_sqrt (by positivity)]
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith

theorem front_speed (D τ : ℝ) (hτ : 0 < τ) : D / τ ≤ 1 ↔ D ≤ τ := div_le_one hτ

/-- Extended entropy s − τq²/(2κT²): production q(q + τq')/(κT²) − τqq'/(κT²) = q²/(κT²). -/
theorem extended_entropy (q qd τ κ T : ℝ) (hκ : 0 ≤ κ) :
    q * (q + τ * qd) / (κ * T ^ 2) - τ * q * qd / (κ * T ^ 2) = q ^ 2 / (κ * T ^ 2) ∧
    0 ≤ q ^ 2 / (κ * T ^ 2) := by
  refine ⟨by ring, by positivity⟩

/-! ## [H6] Numbers -/

theorem water_D : (1.43e-7 : ℝ) < 0.6 / (1000 * 4186) ∧ 0.6 / (1000 * 4186) < (1.44e-7 : ℝ) := by
  constructor <;> norm_num

theorem water_tau_min :
    (1.5e-24 : ℝ) < 0.6 / (1000 * 4186) / 2.99792458e8 ^ 2 ∧
    0.6 / (1000 * 4186) / 2.99792458e8 ^ 2 < (1.7e-24 : ℝ) := by
  constructor <;> norm_num

end DTWilliams.HeatConduction
