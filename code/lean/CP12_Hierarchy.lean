/-
  CP12 — The hierarchy problem (classic problem 12)

  SOURCE (primary): bulk_mode_cancellation.sage [A]–[B] (two hands: same partner masses, same
  Yukawa vertices; Q20: opposite statistics); cp10_cosmological_constant [V3]/[V4] (α R², massless
  scalaron, Weyl weights); cp8b_majorana_edge (the edge allows M_R). Companion Sage script:
  Layer3/Sage/cp12_hierarchy.sage ([H1]–[H5]).
  Context: Bardeen 1995; Veltman 1981 (3 y_t² Λ²/8π²); Vissani 1998; Davidson–Ibarra 2002; PDG.

  Results:
    [H1] planck_tuning (3 y_t² M̄²/(8π² m_H²) ∈ (1.3, 1.5)·1e31), partner_tuning (∈ (15, 25) at 2.9 TeV).
    [H2] level_cancel (hand H + opposite hand O = 0 for one partner level with DT-YM's
         level-diagonal vertex, any m, μ, y), tower_cancel (any finite tower), uncancelled_form
         (shift of m_H² = −2 × coefficient of |H|² = −N y² M² (1 − 2 ln(M²/μ²))/(4π²)).
    [H3] scalaron_massless ((f' − R f'')/(3 f'') = 0 for α R²), weight_mass_term (W⁴·W⁻² = W² ≠ 1),
         weight_quartic, weight_yukawa (= 1), gravity_estimate (m_H²/(16π² M̄²) ∈ (1.6, 1.8)·1e-35).
    [H4] vissani_at_max (δm_H² = m_H² when M_R³ = 2π² m_H² v²/m_ν), vissani_natural (below it,
         δm_H² < m_H²), vissani_bound (M_R,max³ between (6e6)³ and (8e6)³), leptogenesis_gap (> 100).
    [H5] scale_ratio (v/M̄ ∈ (1e-17, 1e-15)).
  Not in Lean: the derivation of the one-loop coefficient (Sage; taken as a definition); the
  partner spectrum and vertex equality (bulk_mode_cancellation, Sage). Constants entered rounded.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace DTWilliams.Hierarchy

open Real

lemma pi_sq_bounds : 9.8596 < π ^ 2 ∧ π ^ 2 < 9.9225 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-! ## [H1] The size of the problem (y_t² = 2 m_t²/v², multiplied out) -/

/-- 3 y_t² M̄²/(8π² m_H²) between 1.3e31 and 1.5e31. -/
theorem planck_tuning :
    1.3e31 * (8 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2) < 3 * (2 * 172.6 ^ 2) * 2.4354e18 ^ 2 ∧
    3 * (2 * 172.6 ^ 2) * 2.4354e18 ^ 2 < 1.5e31 * (8 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor <;> nlinarith

/-- One partner at 2.9 TeV, uncancelled: between 15 and 25. -/
theorem partner_tuning :
    15 * (8 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2) < 3 * (2 * 172.6 ^ 2) * 2900 ^ 2 ∧
    3 * (2 * 172.6 ^ 2) * 2900 ^ 2 < 25 * (8 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor <;> nlinarith

/-! ## [H2] Partners: Q20 cancels their shift of m_H² -/

/-- Coefficient of |H|² in the MS-bar one-loop potential of one fermionic partner level of mass m, for
    DT-YM's vertex (left doublet to right singlet, diagonal in level; derived in cp12_hierarchy.sage [H1]). -/
noncomputable def potCoef (N y μ m : ℝ) : ℝ :=
  N * y ^ 2 / (8 * π ^ 2) * (m ^ 2 * (1 - 2 * Real.log (m ^ 2 / μ ^ 2)))

/-- Shift of the physical m_H² = −2 × (coefficient of |H|²) from one partner level;
    sgn = −1 fermion (hand H), +1 commuting copy (hand O). -/
noncomputable def higgsSelf (N y μ m sgn : ℝ) : ℝ :=
  sgn * N * y ^ 2 / (4 * π ^ 2) * (m ^ 2 * (1 - 2 * Real.log (m ^ 2 / μ ^ 2)))

theorem level_cancel (N y μ m : ℝ) :
    higgsSelf N y μ m (-1) + higgsSelf N y μ m 1 = 0 := by
  unfold higgsSelf; ring

theorem tower_cancel {ι : Type*} (s : Finset ι) (N y μ : ℝ) (m : ι → ℝ) :
    ∑ i ∈ s, (higgsSelf N y μ (m i) (-1) + higgsSelf N y μ (m i) 1) = 0 := by
  simp [level_cancel]

/-- The uncancelled shift has the sign fixed by the potential: m_H² = −2 m². -/
theorem uncancelled_form (N y μ M : ℝ) :
    higgsSelf N y μ M (-1) = -2 * potCoef N y μ M := by
  unfold higgsSelf potCoef; ring

/-! ## [H3] Gravity: no heavy threshold; Weyl weights -/

/-- f = α R²: f' = 2αR, f'' = 2α; the scalaron mass² (f' − R f'')/(3 f'') vanishes. -/
theorem scalaron_massless (α R0 : ℝ) : (2 * α * R0 - R0 * (2 * α)) / (3 * (2 * α)) = 0 := by
  ring_nf

/-- √|g| → W⁴√|g|, H → W⁻¹H: μ²|H|² picks up W², not invariant for W ≠ 1. -/
theorem weight_mass_term (W : ℝ) (hW : 0 < W) (h1 : W ≠ 1) : W ^ 4 * (W⁻¹) ^ 2 ≠ 1 := by
  have : W ^ 4 * (W⁻¹) ^ 2 = W ^ 2 := by field_simp
  rw [this]
  intro h
  have : W = 1 := by nlinarith [sq_nonneg (W - 1), sq_nonneg (W + 1)]
  exact h1 this

theorem weight_quartic (W : ℝ) (hW : W ≠ 0) : W ^ 4 * (W⁻¹) ^ 4 = 1 := by field_simp

/-- ψ → W^(−3/2)ψ: ψ̄ H ψ picks up W⁻³·W⁻¹, cancelling √|g|'s W⁴. -/
theorem weight_yukawa (W : ℝ) (hW : 0 < W) :
    W ^ (4 : ℝ) * (W ^ (-(3 : ℝ) / 2)) ^ 2 * W ^ (-1 : ℝ) = 1 := by
  rw [← Real.rpow_natCast (W ^ (-(3 : ℝ) / 2)) 2, ← Real.rpow_mul hW.le, ← Real.rpow_add hW,
    ← Real.rpow_add hW]
  norm_num

/-- m_H²/(16π² M̄²) between 1.6e-35 and 1.8e-35. -/
theorem gravity_estimate :
    1.6e-35 * (16 * π ^ 2 * 2.4354e18 ^ 2) < 125.1 ^ 2 ∧
    125.1 ^ 2 < 1.8e-35 * (16 * π ^ 2 * 2.4354e18 ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor <;> nlinarith

/-! ## [H4] The edge-allowed Majorana mass: Vissani bound -/

/-- δm_H² = y² M_R²/(4π²) with the seesaw y² = 2 m_ν M_R/v². -/
noncomputable def dmH2 (mν v MR : ℝ) : ℝ := (2 * mν * MR / v ^ 2) * MR ^ 2 / (4 * π ^ 2)

theorem vissani_at_max (mν v mH MR : ℝ) (hν : 0 < mν) (hv : 0 < v)
    (h : MR ^ 3 = 2 * π ^ 2 * mH ^ 2 * v ^ 2 / mν) : dmH2 mν v MR = mH ^ 2 := by
  unfold dmH2
  have hp : 0 < π := Real.pi_pos
  have : (2 * mν * MR / v ^ 2) * MR ^ 2 / (4 * π ^ 2) = mν * MR ^ 3 / (2 * π ^ 2 * v ^ 2) := by
    field_simp; ring
  rw [this, h]; field_simp

theorem vissani_natural (mν v mH MR : ℝ) (hν : 0 < mν) (hv : 0 < v)
    (h : MR ^ 3 < 2 * π ^ 2 * mH ^ 2 * v ^ 2 / mν) : dmH2 mν v MR < mH ^ 2 := by
  unfold dmH2
  have hp : 0 < π := Real.pi_pos
  have e : (2 * mν * MR / v ^ 2) * MR ^ 2 / (4 * π ^ 2) = mν * MR ^ 3 / (2 * π ^ 2 * v ^ 2) := by
    field_simp; ring
  rw [e, div_lt_iff₀ (by positivity)]
  rw [lt_div_iff₀ hν] at h
  nlinarith

/-- M_R,max³ = 2π² m_H² v²/m_ν lies between (6e6)³ and (8e6)³ (m_ν = 0.05 eV = 5e-11 GeV). -/
theorem vissani_bound :
    (6e6 : ℝ) ^ 3 * 5e-11 < 2 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2 ∧
    2 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2 < (8e6 : ℝ) ^ 3 * 5e-11 := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor <;> nlinarith

theorem leptogenesis_gap : (100 : ℝ) < 1e9 / 8e6 := by norm_num

/-! ## [H5] What remains -/

theorem scale_ratio : (1e-17 : ℝ) < 246.22 / 2.4354e18 ∧ 246.22 / 2.4354e18 < (1e-15 : ℝ) := by
  constructor <;> norm_num

end DTWilliams.Hierarchy
