/-
  CP10 — The cosmological constant problem (classic problem 10)

  SOURCE (primary): weyl_lambda_reading.sage (Weyl's procedure: natural gauge R~ = -lambda,
  |Lambda| = lambda/4 != 0); weyl_ghilencea_comparison.sage; t44_normal_equation.sage
  (T_44 = Lambda/kappa - T/2); gr_on_4d_surface.sage (u4 = 0 gives the full Einstein equations);
  bulk_mode_cancellation.sage (Q20). Companion Sage script:
  Layer3/Sage/cp10_cosmological_constant.sage ([V1]–[V6]).
  Context: Planck 2018 VI; PDG; f(R) gravity (Sotiriou–Faraoni 2010); pure R² gravity
  (Alvarez-Gaume et al. 2016); Weyl quadratic gravity (Ghilencea 2019); Coleman–Weinberg (1973).

  Results (magnitudes; R > 0 stands for |R|, the sign of Λ being convention-dependent):
    [V1] planck_ratio (1.4e120), ew_ratio (4.7e54), top_ratio (6.7e53), partner_ratio (1.8e58),
         alpha_obs (8.7e118).
    [V2] dS_condition (α R^p has de Sitter of any curvature iff p = n/2),
         weyl_weight (√|g| R^p invariant under g → W²g iff n = 2p).
    [V3] linearisation (Mbar² = 4αR0, Λ = R0/4), deSitter_check (R = 4Λ), no_planck_mass_at_zero
         (f'(0) = 0), lambda_over_M2 (= 1/(16α)), scalaron_R2 (= 0), scalaron_starobinsky (= M²),
         rpow_five_halves, lambda5 (= 3R0/10, and 5D de Sitter R = (10/3)Λ5).
    [V4] weight_R2, weight_phi4, weight_vacuum (bare √|g|ρ not invariant), relative_shift
         (d ln(1/16α) = −dα/α), loop_shift (7.2e-120).
    [V5] trace_vacuum (4ρ), t44_vacuum (Λ/κ − 2ρ), tracefree_vacuum (= 0), lambda_eff
         (κρη − Λη = −(Λ − κρ)η).
    [V6] cw_level_cancel, cw_tower_cancel (any finite tower).
  Not in Lean: the Ricci computation of the explicit dS_4/dS_5 metrics (Sage); the numerical
  constants are entered rounded (H0 = 1.4369e-42 GeV, Mbar = 2.4354e18 GeV).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace DTWilliams.CosmologicalConstant

open Real

/-! ## [V1] The size of the problem -/

/-- ρ_Λ = Ω_Λ · 3 H0² Mbar² (GeV⁴), Planck 2018 (rounded inputs). -/
noncomputable def rhoL : ℝ := 0.6847 * 3 * (1.4369e-42) ^ 2 * (2.4354e18) ^ 2

theorem planck_ratio : 1.39e120 * rhoL < (2.4354e18 : ℝ) ^ 4 ∧ (2.4354e18 : ℝ) ^ 4 < 1.41e120 * rhoL := by
  unfold rhoL; norm_num

theorem ew_ratio :
    4.7e54 * rhoL < (125.25 : ℝ) ^ 2 * 246.22 ^ 2 / 8 ∧ (125.25 : ℝ) ^ 2 * 246.22 ^ 2 / 8 < 4.75e54 * rhoL := by
  unfold rhoL; norm_num

/-- |α| = Mbar⁴ / (16 ρ_Λ). -/
theorem alpha_obs : 8.7e118 * (16 * rhoL) < (2.4354e18 : ℝ) ^ 4 ∧ (2.4354e18 : ℝ) ^ 4 < 8.8e118 * (16 * rhoL) := by
  unfold rhoL; norm_num

theorem pi_sq_bounds : (3.1415 : ℝ) ^ 2 < π ^ 2 ∧ π ^ 2 < (3.1416 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Top loop 12 m_t⁴/(64π²) between 6.65e53 and 6.8e53 times ρ_Λ. -/
theorem top_ratio :
    6.65e53 * rhoL * (64 * π ^ 2) < 12 * (172.69 : ℝ) ^ 4 ∧
      12 * (172.69 : ℝ) ^ 4 < 6.8e53 * rhoL * (64 * π ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have hr : rhoL = 0.6847 * 3 * (1.4369e-42) ^ 2 * (2.4354e18) ^ 2 := rfl
  rw [hr]; constructor <;> nlinarith

/-- One Dirac partner at 2.9 TeV, 4 m⁴/(64π²): between 1.75e58 and 1.8e58 times ρ_Λ. -/
theorem partner_ratio :
    1.75e58 * rhoL * (64 * π ^ 2) < 4 * (2900 : ℝ) ^ 4 ∧
      4 * (2900 : ℝ) ^ 4 < 1.8e58 * rhoL * (64 * π ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have hr : rhoL = 0.6847 * 3 * (1.4369e-42) ^ 2 * (2.4354e18) ^ 2 := rfl
  rw [hr]; constructor <;> nlinarith

/-! ## [V2] Weyl's weight selects a vacuum of arbitrary curvature -/

/-- On a constant-curvature Einstein space the f(R) equations reduce to R f'(R) = (n/2) f(R).
    For f = α R^p (R ≠ 0 standing for |R|) this holds iff p = n/2. -/
theorem dS_condition (α R p n : ℝ) (hα : α ≠ 0) (hR : 0 < R) :
    R * (α * p * R ^ (p - 1)) - n / 2 * (α * R ^ p) = 0 ↔ p = n / 2 := by
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  have e : R * (α * p * R ^ (p - 1)) - n / 2 * (α * R ^ p) = α * R ^ p * (p - n / 2) := by
    rw [Real.rpow_sub_one hR.ne']; field_simp
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (mul_ne_zero hα hRp.ne')
    · linarith
  · intro h; rw [h]; ring

/-- Under g → W²g (constant W), √|g| → Wⁿ √|g| and R → R/W²: √|g| R^p is invariant iff n = 2p
    (for any fixed W ≠ 1). -/
theorem weyl_weight (W R n p : ℝ) (hW : 0 < W) (hW1 : W ≠ 1) (hR : 0 < R) :
    W ^ n * (R / W ^ (2 : ℝ)) ^ p = R ^ p ↔ n = 2 * p := by
  have hW2 : 0 < W ^ (2 : ℝ) := Real.rpow_pos_of_pos hW 2
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  have e : W ^ n * (R / W ^ (2 : ℝ)) ^ p = W ^ (n - 2 * p) * R ^ p := by
    rw [Real.div_rpow hR.le hW2.le, ← Real.rpow_mul hW.le, Real.rpow_sub hW]
    field_simp
  rw [e]
  have hl : Real.log W ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hW hW1
  constructor
  · intro h
    have h1 : W ^ (n - 2 * p) = 1 := by
      have := mul_right_cancel₀ hRp.ne' (h.trans (one_mul _).symm)
      exact this
    have h2 : Real.log (W ^ (n - 2 * p)) = 0 := by rw [h1, Real.log_one]
    rw [Real.log_rpow hW] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hl
  · intro h; rw [show n - 2 * p = 0 by linarith, Real.rpow_zero, one_mul]

/-! ## [V3] Λ and G from one scale -/

/-- α R² expanded about R0 is (Mbar²/2)(R − 2Λ) with Mbar² = 4αR0, Λ = R0/4. -/
theorem linearisation (α R R0 : ℝ) :
    α * R0 ^ 2 + 2 * α * R0 * (R - R0) = (4 * α * R0) / 2 * (R - 2 * (R0 / 4)) := by ring

/-- GR de Sitter: R = 4Λ, consistent with Λ = R0/4. -/
theorem deSitter_check (R0 : ℝ) : 4 * (R0 / 4) = R0 := by ring

/-- f'(0) = 0 for α R²: at R0 = 0 the Planck mass 4αR0 vanishes, so Λ ≠ 0 is required. -/
theorem no_planck_mass_at_zero (α : ℝ) :
    HasDerivAt (fun R : ℝ => α * R ^ 2) 0 0 ∧ 4 * α * 0 = 0 := by
  constructor
  · have := (hasDerivAt_pow 2 (0 : ℝ)).const_mul α
    simpa using this
  · ring

/-- Λ / Mbar² = (R0/4)/(4αR0) = 1/(16α), independent of R0. -/
theorem lambda_over_M2 (α R0 : ℝ) (hα : α ≠ 0) (hR : R0 ≠ 0) : (R0 / 4) / (4 * α * R0) = 1 / (16 * α) := by
  field_simp; ring

/-- Scalaron mass² (f' − R0 f'')/(3 f''): zero for α R² ... -/
theorem scalaron_R2 (α R0 : ℝ) : (2 * α * R0 - R0 * (2 * α)) / (3 * (2 * α)) = 0 := by
  ring_nf

/-- ... and M² for Starobinsky's R + R²/(6M²) (calibration). -/
theorem scalaron_starobinsky (M R0 : ℝ) (hM : M ≠ 0) :
    ((1 + R0 / (3 * M ^ 2)) - R0 * (1 / (3 * M ^ 2))) / (3 * (1 / (3 * M ^ 2))) = M ^ 2 := by
  field_simp; ring

theorem rpow_five_halves (R0 : ℝ) (hR : 0 < R0) : R0 ^ (5 / 2 : ℝ) = R0 ^ (3 / 2 : ℝ) * R0 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hR, Real.rpow_one]

/-- 5D parent α R^(5/2) about R0 (s = R0^(3/2)): linear coefficient c = (5/2)α s, constant
    α s R0 − (5/2) α s R0; Einstein form c(R − 2Λ5) gives Λ5 = 3R0/10, and 5D de Sitter
    R = 2nΛ/(n − 2) = (10/3)Λ5 reproduces R0. -/
theorem lambda5 (α s R0 : ℝ) (hα : α ≠ 0) (hs : s ≠ 0) :
    -(α * s * R0 - 5 / 2 * α * s * R0) / (2 * (5 / 2 * α * s)) = 3 * R0 / 10 ∧
      2 * 5 * (3 * R0 / 10) / 3 = R0 := by
  constructor
  · field_simp; ring
  · ring

/-! ## [V4] No bare vacuum term; the gravity sector is stable -/

theorem weight_R2 (W R : ℝ) (hW : W ≠ 0) : W ^ 4 * (R / W ^ 2) ^ 2 = R ^ 2 := by
  field_simp

theorem weight_phi4 (W φ : ℝ) (hW : W ≠ 0) : W ^ 4 * (φ / W) ^ 4 = φ ^ 4 := by
  field_simp

/-- A bare √|g| ρ0 is not invariant (weight 4): it cannot appear in the Weyl action. -/
theorem weight_vacuum (W ρ : ℝ) (hW : 0 < W) (hW1 : W ≠ 1) (hρ : ρ ≠ 0) : W ^ 4 * ρ ≠ ρ := by
  intro h
  have h4 : W ^ 4 = 1 := by
    have := mul_right_cancel₀ hρ (h.trans (one_mul ρ).symm)
    exact this
  have := (pow_eq_one_iff_of_nonneg hW.le (by norm_num : (4 : ℕ) ≠ 0)).mp h4
  exact hW1 this

/-- d(1/(16α))/dα divided by 1/(16α) is −1/α: a shift δα moves Λ/Mbar² by −δα/α. -/
theorem relative_shift (α : ℝ) (hα : α ≠ 0) :
    HasDerivAt (fun a : ℝ => 1 / (16 * a)) (-(1 / (16 * α ^ 2))) α ∧
      (-(1 / (16 * α ^ 2))) / (1 / (16 * α)) = -(1 / α) := by
  constructor
  · have h := ((hasDerivAt_id α).const_mul 16).inv (by simpa using hα)
    convert h using 1
    · funext a; simp [one_div]
    · simp; field_simp
  · field_simp

/-- A loop-size shift δα = 100/(16π²) at |α| = 8.7407e118 moves Λ by 7.2e-120 to 7.3e-120. -/
theorem loop_shift :
    7.2e-120 * (8.7407e118 * (16 * π ^ 2)) < 100 ∧ 100 < 7.3e-120 * (8.7407e118 * (16 * π ^ 2)) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor <;> nlinarith

/-! ## [V5] The matter sector: DT's restriction is not unimodular -/

/-- Minkowski metric η = diag(1, −1, −1, −1) (DT signature on the 4D surface). -/
def η : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

theorem eta_sq : η * η = 1 := by
  unfold η; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

/-- Vacuum T_ab = ρ η_ab has trace T = η^{ab} T_ab = 4ρ. -/
theorem trace_vacuum (ρ : ℝ) : Matrix.trace (η * (ρ • η)) = 4 * ρ := by
  rw [Matrix.mul_smul, eta_sq, Matrix.trace_smul, Matrix.trace_one]
  simp; ring

/-- The 44 equation (t44_normal_equation [B]): T_44 = Λ/κ − T/2 = Λ/κ − 2ρ: the multiplier absorbs it. -/
theorem t44_vacuum (Λ κ ρ : ℝ) : Λ / κ - (4 * ρ) / 2 = Λ / κ - 2 * ρ := by ring

/-- Unimodular gravity would drop it: the trace-free part of ρη is zero. -/
theorem tracefree_vacuum (ρ : ℝ) : ρ • η - ((4 * ρ) / 4) • η = 0 := by
  rw [show (4 * ρ) / 4 = ρ by ring, sub_self]

/-- But u4 = 0 gives the full Einstein equations: κ T − Λ_b η = −(Λ_b − κρ) η. -/
theorem lambda_eff (Λb κ ρ : ℝ) : κ • (ρ • η) - Λb • η = -((Λb - κ * ρ) • η) := by
  rw [smul_smul, sub_smul, neg_sub]

/-! ## [V6] Partners: Q20 cancels their vacuum energy -/

/-- One-loop Coleman–Weinberg vacuum energy; sgn = −1 fermion, +1 commuting copy. -/
noncomputable def cw (sgn N m μ : ℝ) : ℝ :=
  sgn * N * m ^ 4 / (64 * π ^ 2) * (Real.log (m ^ 2 / μ ^ 2) - 3 / 2)

theorem cw_level_cancel (N m μ : ℝ) : cw (-1) N m μ + cw 1 N m μ = 0 := by
  unfold cw; ring

/-- Any finite tower of partner levels: total vacuum energy zero under Q20. -/
theorem cw_tower_cancel {k : ℕ} (N μ : ℝ) (m : Fin k → ℝ) :
    ∑ i, (cw (-1) N (m i) μ + cw 1 N (m i) μ) = 0 := by
  simp [cw_level_cancel]

end DTWilliams.CosmologicalConstant
