/-
  CP11 — The strong CP problem (classic problem 11)

  SOURCE (primary): DT-YM renormalisable_uniqueness.sage (theta-bar = theta_3 − arg det(Y_u Y_d)
  is one of DT's 19 parameters); GR-SM chiral edge zero modes; DT-YM partner_stability.sage
  (vector-like mass-axis partners). Companion Sage script: Layer3/Sage/cp11_strong_cp.sage ([S1]–[S5]).
  Context: 't Hooft 1976; nEDM bound (Abel et al. 2020); d_n/theta (Pospelov–Ritz 1999); PDG
  (CKM delta, m_u); Nelson 1984, Barr 1984.

  Results:
    [S1] theta_bound_lo, theta_bound_hi (theta-bar < 0.75–1.2e-10), ckm_ratio (> 9e9).
    [S2] det_phase_rotation (det(e^{iα} Y) = e^{3iα} det Y, 3 flavours), thetabar_invariant,
         partner_index (N+1 left − N right levels: net phase 3α, index 1 per flavour).
    [S3] reflection_det (x4 → −x4 has det −1, so n·εFF is odd under it).
    [S4] Partner alignment, the algebraic core of the N = 1 Schur reduction:
         herm_det_real (det of a Hermitian matrix is real), yukawa_sandwich (Yᴴ K Y Hermitian),
         heavy_block_det_real (det [[m_Q, cY],[Yᴴ, m_q]] real for Hermitian partner masses),
         light_factor, light_det_real_factor, light_arg (arg det of the light block = arg det Y),
         complex_mass_shift (a complex partner mass e^{iφ} m shifts arg det by 3φ: the alignment
         needs real/Hermitian masses).
    [S5] mu_sigma (m_u = 2.16 MeV is > 8 sigma from 0).
  Not in Lean: the abelian 5D Chern–Simons computation and the total-derivative identity (Sage);
  the assembly of the full (2N+1)·3 mass matrix and its Schur complement for N = 1..3 (Sage,
  numerically exact); here the light block is taken in the Schur form Y (a·1 + c S⁻¹T).
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace DTWilliams.StrongCP

open Matrix

/-! ## [S1] The problem -/

theorem theta_bound_lo : (1.8e-26 : ℝ) / 2.4e-16 = 0.75e-10 := by norm_num
theorem theta_bound_hi : (1.8e-26 : ℝ) / 1.5e-16 = 1.2e-10 := by norm_num
theorem ckm_ratio : (9e9 : ℝ) < 1.144 / 1.2e-10 := by norm_num

/-! ## [S2] Only theta-bar is physical -/

/-- A common chiral phase on 3 flavours multiplies det Y by e^{3iα}. -/
theorem det_phase_rotation (Y : Matrix (Fin 3) (Fin 3) ℂ) (α : ℝ) :
    (Complex.exp (α * Complex.I) • Y).det = Complex.exp (3 * α * Complex.I) * Y.det := by
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The anomaly shifts theta by the same n α: theta − arg det Y is unchanged. -/
theorem thetabar_invariant (θ argY α : ℝ) (n : ℕ) :
    (θ + n * α) - (argY + n * α) = θ - argY := by ring

/-- N+1 left-handed and N right-handed levels per flavour (3 flavours): net phase 3α. -/
theorem partner_index (N : ℕ) (α : ℝ) :
    3 * ((N + 1 : ℝ) * α) - 3 * ((N : ℝ) * α) = 3 * α := by ring

/-! ## [S3] The reflection of the mass axis -/

theorem reflection_det : (Matrix.diagonal ![(1 : ℝ), 1, 1, 1, -1]).det = -1 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_five]

/-! ## [S4] Partners leave arg det M unchanged -/

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma sa_real (c : ℝ) : IsSelfAdjoint (c : ℂ) := by
  rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]

lemma im_mul_zero {x y : ℂ} (hx : x.im = 0) (hy : y.im = 0) : (x * y).im = 0 := by
  simp [Complex.mul_im, hx, hy]

/-- The determinant of a Hermitian matrix is real. -/
theorem herm_det_real {A : Matrix n n ℂ} (hA : A.IsHermitian) : A.det.im = 0 := by
  have h : star A.det = A.det := by rw [← Matrix.det_conjTranspose, hA.eq]
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

omit [DecidableEq n] in
/-- Yᴴ K Y is Hermitian for Hermitian K (K = m⁻¹, a partner propagator). -/
theorem yukawa_sandwich (Y K : Matrix n n ℂ) (hK : K.IsHermitian) : (Yᴴ * K * Y).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul Y hK

/-- The heavy (partner) block [[m_Q, c Y],[Yᴴ, m_q]] has a real determinant when the partner
    masses are Hermitian (real KK masses) and both chiralities couple through one Yukawa Y. -/
theorem heavy_block_det_real (mQ mq Y : Matrix n n ℂ) (c : ℝ) [Invertible mQ]
    (hQ : mQ.IsHermitian) (hq : mq.IsHermitian) :
    (Matrix.fromBlocks mQ ((c : ℂ) • Y) Yᴴ mq).det.im = 0 := by
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_smul]
  apply im_mul_zero (herm_det_real hQ)
  apply herm_det_real
  exact hq.sub ((yukawa_sandwich Y _ hQ.inv).smul (sa_real c))

/-- The light (zero-mode) block in Schur form: Y (a·1 + c S⁻¹T) = Y S⁻¹ (a S + c T). -/
theorem light_factor (Y S T : Matrix n n ℂ) (a c : ℂ) (hS : IsUnit S.det) :
    Y * (a • (1 : Matrix n n ℂ) + c • (S⁻¹ * T)) = Y * S⁻¹ * (a • S + c • T) := by
  symm
  rw [Matrix.mul_assoc Y, Matrix.mul_add S⁻¹, Matrix.mul_smul S⁻¹, Matrix.mul_smul S⁻¹,
    Matrix.nonsing_inv_mul _ hS]

/-- … so det (light block) = det Y · z with z real, for Hermitian S, T and real a, c. -/
theorem light_det_real_factor (Y S T : Matrix n n ℂ) (a c : ℝ) (hS : IsUnit S.det)
    (hSh : S.IsHermitian) (hTh : T.IsHermitian) :
    ∃ z : ℂ, z.im = 0 ∧
      (Y * ((a : ℂ) • (1 : Matrix n n ℂ) + (c : ℂ) • (S⁻¹ * T))).det = Y.det * z := by
  refine ⟨S⁻¹.det * ((a : ℂ) • S + (c : ℂ) • T).det, ?_, ?_⟩
  · exact im_mul_zero (herm_det_real hSh.inv)
      (herm_det_real ((hSh.smul (sa_real a)).add (hTh.smul (sa_real c))))
  · rw [light_factor Y S T _ _ hS, Matrix.det_mul, Matrix.det_mul, mul_assoc]

/-- The phase of the light block is the phase of det Y when the real factor is positive
    (heavy partners: Sage finds the real remainder positive). -/
theorem light_arg (Y S T : Matrix n n ℂ) (a c : ℝ) (hS : IsUnit S.det)
    (hSh : S.IsHermitian) (hTh : T.IsHermitian)
    (hpos : 0 < (S⁻¹.det * ((a : ℂ) • S + (c : ℂ) • T).det).re) :
    Complex.arg (Y * ((a : ℂ) • (1 : Matrix n n ℂ) + (c : ℂ) • (S⁻¹ * T))).det
      = Complex.arg Y.det := by
  set z := S⁻¹.det * ((a : ℂ) • S + (c : ℂ) • T).det with hz
  have him : z.im = 0 := im_mul_zero (herm_det_real hSh.inv)
      (herm_det_real ((hSh.smul (sa_real a)).add (hTh.smul (sa_real c))))
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [light_factor Y S T _ _ hS, Matrix.det_mul, Matrix.det_mul, mul_assoc, ← hz, hzr]
  exact Complex.arg_mul_real hpos _

/-- A complex partner mass e^{iφ} m (3 flavours) multiplies its det by e^{3iφ}: real
    (Hermitian) partner masses are a condition of the alignment. -/
theorem complex_mass_shift (m : Matrix (Fin 3) (Fin 3) ℂ) (φ : ℝ) :
    (Complex.exp (φ * Complex.I) • m).det = Complex.exp (3 * φ * Complex.I) * m.det :=
  det_phase_rotation m φ

/-! ## [S5] No built-in escape -/

theorem mu_sigma : (8 : ℝ) < 2.16 / 0.26 := by norm_num

end DTWilliams.StrongCP
