/-
  CP13 — Baryogenesis (classic problem 13)

  SOURCE (primary): renormalisable_uniqueness (DT-YM: DT's d ≤ 4 sector is the SM's);
  cp8b_majorana_edge (the edge allows M_R, the only B − L breaking term); cp11 [S4] (partners add no
  phase); cp12 [H4] (naturalness M_R³ < 2π² m_H² v²/m_ν). Companion Sage script:
  Layer3/Sage/cp13_baryogenesis.sage ([B1]–[B6]).
  Context: Sakharov 1967; Harvey–Turner 1990; Kajantie et al. 1996; Davidson–Ibarra 2002;
  Buchmüller–Di Bari–Plümacher 2005; Pilaftsis–Underwood 2004; Planck 2018; PDG.

  Results:
    [B1] eta_bound, YB_bound.
    [B2] anomaly_per_generation, partners_anomaly (any number of vector-like levels),
         sphaleron_ratio (79 B = 28 (B − L) from the chemical-potential equations),
         BL_zero_forces_B_zero.
    [B3] crossover_strength (φ_c/T_c ∈ (0.1, 0.2)), ckm_measure (< 1e-18, η_B/it > 1e9),
         partner_boltzmann (e^(−2900/160) < 2e-8).
    [B4] yukawas_conserve_BL, majorana_breaks_BL, di_floor (M_floor ∈ (5.5e8, 7e8)),
         mstar_bounds (m* ∈ (1.06, 1.15)·1e-12 GeV), gap_all_K (for EVERY K > 0 the leptogenesis
         minimum exceeds the natural maximum by g, given one inequality at the kink K = 4/(3π)),
         gap_instance (g = 18 with DT's numbers).
    [B5] resonance_max (x a/(x² + a²) ≤ 1/2), resonance_peak (= 1/2 at x = a), width_ratio
         (Γ/M ∈ (6.5, 6.7)·1e-11 at M = 1e6 GeV), sphaleron_window.
  Not in Lean: ∫ z³ K₁(z) dz = 3π/2 (Bessel functions; Sage numerical_integral), the BDP efficiency
  fit, the CKM mass product (entered as numbers). Constants entered rounded.
-/

import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace DTWilliams.Baryogenesis

open Real

/-! ## [B1] The target -/

theorem eta_bound : (6.0e-10 : ℝ) < 273.9e-10 * 0.02237 ∧ (273.9e-10 : ℝ) * 0.02237 < 6.2e-10 := by
  constructor <;> norm_num

theorem YB_bound : (8.6e-11 : ℝ) < 273.9e-10 * 0.02237 / 7.04 ∧
    (273.9e-10 : ℝ) * 0.02237 / 7.04 < 8.8e-11 := by
  constructor <;> norm_num

/-! ## [B2] B violation: anomaly and sphaleron equilibrium -/

/-- SU(2)² anomaly per generation: quark doublet (3 colours, B = 1/3), lepton doublet (L = 1). -/
theorem anomaly_per_generation :
    (3 : ℚ) * (3 * (1 / 3)) = 3 ∧ (3 : ℚ) * 1 = 3 ∧ (3 : ℚ) * (1 / 3) - 1 = 0 := by norm_num

/-- n vector-like partner levels: each adds a left (+b) and a right (−b) doublet. -/
theorem partners_anomaly (b : ℚ) (n : ℕ) :
    b + ∑ _i ∈ Finset.range n, (b + -b) = b := by simp

/-- Chemical equilibrium (Yukawas, sphalerons, hypercharge neutrality; 3 generations, 1 Higgs). -/
theorem sphaleron_ratio (mq mu md ml me mh : ℝ)
    (hu : mu = mq + mh) (hd : md = mq - mh) (he : me = ml - mh)
    (hs : 3 * (3 * mq + ml) = 0)
    (hy : 3 * (mq + 2 * mu - md - ml - me) + 2 * mh = 0) :
    79 * (3 * (2 * mq + mu + md)) =
      28 * (3 * (2 * mq + mu + md) - 3 * (2 * ml + me)) := by
  subst hu hd he
  linarith

theorem BL_zero_forces_B_zero (B L : ℝ) (h : 79 * B = 28 * (B - L)) (h0 : B - L = 0) : B = 0 := by
  rw [h0] at h; linarith

/-! ## [B3] Electroweak baryogenesis fails -/

/-- φ_c/T_c = 4 E v²/m_H² = (2 m_W³ + m_Z³)/(π v m_H²), multiplied out. -/
theorem crossover_strength :
    0.1 * (π * 246.22 * 125.1 ^ 2) < 2 * 80.37 ^ 3 + 91.19 ^ 3 ∧
    2 * 80.37 ^ 3 + 91.19 ^ 3 < 0.2 * (π * 246.22 * 125.1 ^ 2) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- J ∏(Δm²)/T¹² at T = 100 GeV, mass product entered as 3.82e9 GeV¹². -/
theorem ckm_measure : (3.08e-5 : ℝ) * 3.82e9 / 1e24 < 1e-18 ∧
    (1e9 : ℝ) < 6.12e-10 / (3.08e-5 * 3.82e9 / 1e24) := by
  constructor <;> norm_num

theorem partner_boltzmann : Real.exp (-(2900 / 160)) < 2e-8 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h18 : (2.718 : ℝ) ^ 18 < Real.exp 18 := by
    have e : Real.exp 18 = Real.exp 1 ^ 18 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hmono : Real.exp 18 ≤ Real.exp (2900 / 160) := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have : (2e-8 : ℝ)⁻¹ < (2.718 : ℝ) ^ 18 := by norm_num
  linarith

/-! ## [B4] B − L: the edge Majorana mass, and why it must be resonant -/

/-- B − L charges: Q, u, d = 1/3; L, e, N = −1; H = 0. -/
theorem yukawas_conserve_BL :
    -(1/3 : ℚ) + 0 + 1/3 = 0 ∧ -(1/3 : ℚ) - 0 + 1/3 = 0 ∧
    -(-1 : ℚ) + 0 + -1 = 0 ∧ -(-1 : ℚ) - 0 + -1 = 0 := by norm_num

theorem majorana_breaks_BL : |2 * (-1 : ℚ)| = 2 := by norm_num

/-- Davidson–Ibarra floor M = Y_B·16π v174²/((28/79)·Y_eq·3 m_atm), v174² = v²/2, Y_eq = 3.9e-3. -/
theorem di_floor :
    5.5e8 * ((28 / 79) * 3.9e-3 * 3 * 5e-11) < 8.70e-11 * (16 * π * (246.22 ^ 2 / 2)) ∧
    8.70e-11 * (16 * π * (246.22 ^ 2 / 2)) < 7e8 * ((28 / 79) * 3.9e-3 * 3 * 5e-11) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- m* = 8π v174² · 1.66 √g* / M_Pl, g* = 106.75, M_Pl = 1.2209e19 GeV. -/
theorem mstar_bounds :
    1.06e-12 < 8 * π * (246.22 ^ 2 / 2) * 1.66 * Real.sqrt 106.75 / 1.2209e19 ∧
    8 * π * (246.22 ^ 2 / 2) * 1.66 * Real.sqrt 106.75 / 1.2209e19 < 1.15e-12 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have s1 : (10.33 : ℝ) < Real.sqrt 106.75 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 106.75 < (10.34 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [mul_lt_mul'' h1 s1 (by norm_num) (by norm_num)]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [mul_lt_mul'' h2 s2 (by positivity) (by positivity)]

/-- For every washout K > 0, with the generous efficiency κ ≤ min(1, 3πK/4), the leptogenesis
    minimum F/κ exceeds the natural maximum (C/(K m))^(1/3) by g (stated cubed):
    g³ C κ³ < F³ K m. One inequality at the kink suffices. -/
theorem gap_all_K (F m C g K : ℝ) (hF : 0 < F) (hm : 0 < m) (hC : 0 < C) (hg : 0 < g)
    (hK : 0 < K) (hkey : g ^ 3 * (3 * π * C) < 4 * m * F ^ 3) :
    g ^ 3 * C * (min 1 (3 * π * K / 4)) ^ 3 < F ^ 3 * K * m := by
  have hp : 0 < π := Real.pi_pos
  have hG : 0 < g ^ 3 * C := by positivity
  rcases le_total 1 (3 * π * K / 4) with h | h
  · rw [min_eq_left h, one_pow, mul_one]
    have hF3 : 0 < F ^ 3 * m := by positivity
    nlinarith
  · rw [min_eq_right h]
    have hk : 0 < 3 * π * K / 4 := by positivity
    have hsq : (3 * π * K / 4) ^ 2 ≤ 1 := by nlinarith
    -- g³C (3πK/4)³ = g³C (3πK/4)² · (3πK/4) ≤ g³C · 3πK/4 < m F³ K
    have e1 : g ^ 3 * C * (3 * π * K / 4) ^ 3 ≤ g ^ 3 * C * (3 * π * K / 4) := by
      have : (3 * π * K / 4) ^ 3 = (3 * π * K / 4) ^ 2 * (3 * π * K / 4) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hsq hk.le
      nlinarith
    have e2 : g ^ 3 * C * (3 * π * K / 4) < F ^ 3 * K * m := by nlinarith
    linarith

/-- The kink inequality with DT's numbers: g = 18, m* ≥ 1.06e-12, F ≥ 6.3e8,
    C = 2π² m_H² v². -/
theorem gap_instance :
    (18 : ℝ) ^ 3 * (3 * π * (2 * π ^ 2 * 125.1 ^ 2 * 246.22 ^ 2)) < 4 * 1.06e-12 * (6.3e8 : ℝ) ^ 3 := by
  have h2 := Real.pi_lt_d2
  have hp := Real.pi_pos
  have h3 : π ^ 3 < 3.15 ^ 3 := pow_lt_pow_left₀ h2 hp.le (by norm_num)
  nlinarith

/-! ## [B5] Resonant leptogenesis -/

theorem resonance_max (x a : ℝ) (ha : 0 < a) : x * a / (x ^ 2 + a ^ 2) ≤ 1 / 2 := by
  have hp : 0 < x ^ 2 + a ^ 2 := by positivity
  rw [div_le_iff₀ hp]
  nlinarith [sq_nonneg (x - a)]

theorem resonance_peak (a : ℝ) (ha : 0 < a) : a * a / (a ^ 2 + a ^ 2) = 1 / 2 := by
  field_simp; ring

/-- Γ/M = y²/(8π), y² = 2 m~ M/v², m~ = 5e-11 GeV, M = 1e6 GeV. -/
theorem width_ratio :
    6.5e-11 * (8 * π) < 2 * 5e-11 * 1e6 / 246.22 ^ 2 ∧
    2 * 5e-11 * 1e6 / 246.22 ^ 2 < 6.7e-11 * (8 * π) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

theorem sphaleron_window : (131.7 : ℝ) < 1100 / 8.27 := by norm_num

end DTWilliams.Baryogenesis
