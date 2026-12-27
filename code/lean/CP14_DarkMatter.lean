/-
  CP14 — Dark matter (classic problem 14)

  SOURCE (primary): renormalisable_uniqueness and Q20 (DT-YM: DT's d ≤ 4 sector is the SM's, no
  partners); partner_stability (without Q20 the lightest partner ν' is a stable Dirac doublet);
  cp4 [E3] (every u⁴ term is parallel to u); cp8b [M2] (the one 5D Majorana bilinear is ψᵀC₅ψ,
  C₅ ∝ Cγ₅); cp13 (L = −51/28 B). Companion Sage script: Layer3/Sage/cp14_dark_matter.sage
  ([D1]–[D5]).
  Context: Planck 2018; NuFIT; Goodman–Witten 1985; LZ 2025; Tucker-Smith–Weiner 2001;
  Dodelson–Widrow 1994; Abazajian 2006; Shi–Fuller 1999; Pal–Wolfenstein 1982; Hawking 1975.

  Results:
    [D1] dm_ratio (Ω_c/Ω_b ∈ (5.3, 5.5)).
    [D2] nu_fraction (Ω_ν < 1.1% of Ω_c), nu_hot (z_nr < 3400), singlet_decay (τ < 1e-10 s for
         every M ≥ 1 TeV).
    [D3] parallel_no_centripetal (a force λ v has zero component along any n ⊥ v), galaxy_need
         (3.0–3.8e-11 m/s²), lambda_negligible (Λc²r/3 < 1e-3 of the need).
    [D4] relic_overclose (×7), dd_exclusion (σ_n > 1e7 × LZ at 2.9 TeV), inelastic_threshold
         (350–450 keV); dt_bilinear_dirac (ψᵀCγ₅ψ: M†M = (m² + |μ|²)·1 for ANY complex μ, so the
         level stays exactly Dirac), plain_bilinear_splits (ψᵀCψ: off-diagonal 2mμ̄ ≠ 0);
         yukawa_charpoly_even (with Yukawa mixing the 4×4 characteristic polynomial is even in λ:
         masses come in ± pairs, ν' stays Dirac), plain_charpoly_odd (ψᵀCψ: odd part
         −2λμ(λ² − m² − d²)).
    [D5] sterile_lifetime, dw_underproduces, shi_fuller_short, lightest_active (Σm ∈ (0.058,
         0.060) eV), pbh_survives.
  Not in Lean: the Bogoliubov spectrum of the 4-component bilinears (Sage, QQbar exact), the
  300-bit numerical splittings, the imported limits and fits (entered as numbers).
-/

import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

namespace DTWilliams.DarkMatter

open Real Matrix

/-! ## [D1] The target -/

theorem dm_ratio : (5.3 : ℝ) < 0.12 / 0.02237 ∧ (0.12 : ℝ) / 0.02237 < 5.5 := by
  constructor <;> norm_num

/-! ## [D2] No candidate in DT's spectrum under Q20 -/

theorem nu_fraction : (0.12 : ℝ) / 93.14 < 0.011 * 0.12 := by norm_num

theorem nu_hot : (0.12 : ℝ) / (3.15 * 1.676e-4) - 1 < 3400 := by norm_num

/-- Γ = y² M/(8π) with y² = 2 m̃ M/v²: τ = ħ/Γ falls as 1/M², so M ≥ 1 TeV gives τ < 1e-10 s. -/
theorem singlet_decay (M : ℝ) (hM : 1e3 ≤ M) :
    (6.582e-25 : ℝ) / ((2 * 0.05e-9 * M / 246.22 ^ 2) * M / (8 * π)) < 1e-10 := by
  have hp := pi_lt_d2
  have hp0 := pi_pos
  have hM0 : (0 : ℝ) < M := by linarith
  have hM2 : (1e6 : ℝ) ≤ M * M := by nlinarith
  have hden : 0 < (2 * 0.05e-9 * M / 246.22 ^ 2) * M / (8 * π) := by positivity
  rw [div_lt_iff₀ hden]
  rw [show (2 * 0.05e-9 * M / 246.22 ^ 2) * M / (8 * π)
      = (2 * 0.05e-9 / 246.22 ^ 2) * (M * M) / (8 * π) by ring]
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at *
  nlinarith

/-! ## [D3] DT's gravity cannot replace dark matter -/

/-- Every u⁴ term is λ·u (cp4 [E3]); its component along any direction n ⊥ v is zero. -/
theorem parallel_no_centripetal (v n : Fin 3 → ℝ) (lam : ℝ) (h : v ⬝ᵥ n = 0) :
    (lam • v) ⬝ᵥ n = 0 := by
  rw [smul_dotProduct, h, smul_zero]

theorem galaxy_need :
    (3.0e-11 : ℝ) < (2.0e5) ^ 2 / (30 * 3.0857e19) - 6.674e-11 * (6e10 * 1.989e30) / (30 * 3.0857e19) ^ 2 ∧
    (2.0e5 : ℝ) ^ 2 / (30 * 3.0857e19) - 6.674e-11 * (6e10 * 1.989e30) / (30 * 3.0857e19) ^ 2 < 3.8e-11 := by
  constructor <;> norm_num

theorem lambda_negligible :
    (1.1056e-52 : ℝ) * 2.99792458e8 ^ 2 * (30 * 3.0857e19) / 3 < 1e-3 * 3.0e-11 := by norm_num

/-! ## [D4] Without Q20: the stable partner ν' is excluded -/

theorem relic_overclose : 5 * (0.12 : ℝ) < 0.12 * (2900 / 1100) ^ 2 := by norm_num

/-- Goodman–Witten Z exchange on xenon vs LZ (3e-47 cm² × M/TeV) at M = 2.9 TeV. -/
theorem dd_exclusion :
    let mu := (0.93957 : ℝ) * 2900 / (0.93957 + 2900)
    let QW := (131 - 54 : ℝ) - (1 - 4 * 0.2312) * 54
    1e7 * (3e-47 * 2.9) < mu ^ 2 * (1.1664e-5) ^ 2 * (QW / 131) ^ 2 / (2 * π) * 0.3894e-27 := by
  intro mu QW
  have hp := pi_lt_d2
  have hp0 := pi_pos
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  simp only [mu, QW]
  norm_num
  nlinarith

theorem inelastic_threshold :
    (350 : ℝ) < 0.5 * (131.29 * 0.93149) * ((544 + 232) / 2.99792458e5) ^ 2 * 1e6 ∧
    (0.5 : ℝ) * (131.29 * 0.93149) * ((544 + 232) / 2.99792458e5) ^ 2 * 1e6 < 450 := by
  constructor <;> norm_num

/-- DT's bilinear ψᵀCγ₅ψ on one partner level (Weyl basis ψ_L, (ψ_R)ᶜ): mass matrix
    [[−μ, m], [m, μ̄]] with m real. Its M†M is (m² + |μ|²)·1 for ANY complex μ: the two
    Weyl components have the same mass, so the level stays exactly Dirac. -/
theorem dt_bilinear_dirac (m : ℝ) (μ : ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![-μ, (m : ℂ); (m : ℂ), (starRingEnd ℂ) μ]
    Mᴴ * M = ((m : ℂ) ^ 2 + (starRingEnd ℂ μ) * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro M
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofReal] <;> ring

/-- The other bilinear ψᵀCψ gives [[μ, m], [m, μ̄]]: M†M has off-diagonal 2 m μ̄, non-zero for
    m, μ ≠ 0, so the level splits (into |m ± |μ||). -/
theorem plain_bilinear_splits (m : ℝ) (μ : ℂ) (hm : m ≠ 0) (hμ : μ ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![μ, (m : ℂ); (m : ℂ), (starRingEnd ℂ) μ]
    (Mᴴ * M) 0 1 ≠ 0 := by
  intro M
  have h : (Mᴴ * M) 0 1 = 2 * (m : ℂ) * (starRingEnd ℂ) μ := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    ring
  rw [h]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hμ' : (starRingEnd ℂ) μ ≠ 0 := by simpa using hμ
  exact mul_ne_zero (mul_ne_zero two_ne_zero hm') hμ'

/-- One partner level with Yukawa mixing, Weyl basis (ν'_L, ν'_Rᶜ, N'_L, N'_Rᶜ), DT's bilinear
    (−μ, +μ on the singlet): the characteristic polynomial is EVEN in λ, so the masses come in
    ± pairs and ν' stays Dirac. -/
theorem yukawa_charpoly_even (m d μ l : ℝ) :
    (!![-l, m, 0, d; m, -l, d, 0; 0, d, -μ - l, m; d, 0, m, μ - l] : Matrix (Fin 4) (Fin 4) ℝ).det
      = l ^ 4 - (2 * d ^ 2 + 2 * m ^ 2 + μ ^ 2) * l ^ 2 + (m ^ 2 - d ^ 2) ^ 2 + m ^ 2 * μ ^ 2 := by
  simp (config := {decide := true}) [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- With ψᵀCψ instead (+μ, +μ) an odd part −2λμ(λ² − m² − d²) appears: the masses split. -/
theorem plain_charpoly_odd (m d μ l : ℝ) :
    (!![-l, m, 0, d; m, -l, d, 0; 0, d, μ - l, m; d, 0, m, μ - l] : Matrix (Fin 4) (Fin 4) ℝ).det
      = l ^ 4 - (2 * d ^ 2 + 2 * m ^ 2 - μ ^ 2) * l ^ 2 + (m ^ 2 - d ^ 2) ^ 2 - m ^ 2 * μ ^ 2
        - 2 * l * μ * (l ^ 2 - m ^ 2 - d ^ 2) := by
  simp (config := {decide := true}) [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-! ## [D5] What DT allows, each with a premise -/

theorem sterile_lifetime : 100 * (4.35e17 : ℝ) <
    6.582e-25 * (192 * π ^ 3) / (2 * (1e-10 / 4) * 1.1664e-5 ^ 2 * 7e-6 ^ 5) := by
  have h : (3 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ pi_gt_three (by norm_num) (by norm_num)
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith [h]

/-- Dodelson–Widrow yield 0.1 (s/3e-9)(m/3 keV)^1.8 at s = 1e-10, m = 7 keV: (7/3)^1.8 < (7/3)^2. -/
theorem dw_underproduces : (0.1 : ℝ) * (1e-10 / 3e-9) * (7 / 3) ^ (1.8 : ℝ) < 0.12 / 5 := by
  have h : (7 / 3 : ℝ) ^ (1.8 : ℝ) ≤ (7 / 3) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (7 / 3 : ℝ) ^ (2 : ℝ) = 49 / 9 := by norm_num
  rw [h2] at h
  nlinarith

theorem shi_fuller_short : (1e6 : ℝ) * (51 / 28) * 8.7e-11 < 1e-3 := by norm_num

theorem lightest_active :
    (1e-10 : ℝ) / 4 * 7 * 1e3 < 1e-5 ∧
    (0.058 : ℝ) < √7.42e-5 + √2.515e-3 ∧ √7.42e-5 + √2.515e-3 < (0.060 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have h1 : (0.0086 : ℝ) < √7.42e-5 := by rw [Real.lt_sqrt] <;> norm_num
    have h2 : (0.0501 : ℝ) < √2.515e-3 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  · have h1 : √7.42e-5 < (0.0087 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : √2.515e-3 < (0.0502 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Photon-only Hawking time of a 1e17 g (1e14 kg) black hole, reduced ×1e-2 for all species. -/
theorem pbh_survives :
    1e3 * (4.35e17 : ℝ) < 1e-2 * (5120 * π * (6.674e-11) ^ 2 * (1e14) ^ 3 / (1.0546e-34 * 2.99792458e8 ^ 4)) := by
  have hp := pi_gt_d2
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
  nlinarith

end DTWilliams.DarkMatter
