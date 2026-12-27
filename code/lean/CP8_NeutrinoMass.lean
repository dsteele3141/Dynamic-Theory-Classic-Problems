/-
  CP8 — Neutrino mass and the Majorana question (classic problems 8 and 8b)

  SOURCE (primary): GR-SM (DT's chiral content: one Weyl edge mode per block, SM charges);
  DT-YM (vector-like mass-axis partners, same charges; the Weinberg operator LLHH first at
  d = 5); noflux_boundary_derivation.sage (the edge: J⁴ = ψ†α⁴ψ, no-flux J⁴(0) = 0, the two
  chiral boundary conditions). Companion Sage scripts: Layer3/Sage/cp8_neutrino_mass.sage
  ([N1]–[N5]) and Layer3/Sage/cp8b_majorana_edge.sage ([M1]–[M6]).

  Inputs:
    context        — DT's fermion content = the SM's; gauging and Yukawas adopted (GR-SM).
    identification — mass-axis partners = vector-like copies of each block (DT-YM).
    context        — DT's 5D gamma matrices (Dirac basis, G⁴ = iγ⁵, signature (+,−,−,−,−)).
    ansatz         — a ν_R block (gauge singlet, right-handed edge condition), optionally M_R.

  Results:
    [N1] B − L: every Yukawa conserves it; mixed anomalies with SU(3)², SU(2)², Y², Y vanish;
         gravitational and cubic anomalies are −1 per generation without ν_R, 0 with it.
    [N2] LLHH has B − L = −2, Y = 0; vertices of total B − L zero never sum to −2; a c = 1
         Weinberg term at 2.9 TeV gives 10.4–10.5 GeV.
    [N3] Dirac Yukawa y_ν ∈ (2.87, 2.88)·10⁻¹³ (from m₃² = Δm²₃₁).
    [N4] Seesaw [[0,m],[m,M]]: eigenvalue sum M, product −m²; −m²/M ≤ λ₋ < 0 and
         λ₋ ≤ −m²/M + m⁴/M³; y = 1 needs M ∈ (6.0, 6.1)·10¹⁴ GeV.
    [M1] No U with U Ḡᴹ = −Gᴹ U for all five M (no 5D Majorana spinors): uses G⁰G¹G²G³G⁴ = 1.
         In 4D, U = iγ² works (and gives +G⁴).
    [M2] C₅ is 5D-Lorentz invariant, antisymmetric, nonzero, = −C₄γ⁵ (C₄ = iγ²γ⁰);
         C₄ alone is not 5D-invariant.
    [M3] C₅ has no LR block and a nonzero, antisymmetric RR block (4D Majorana mass N_RᵀCN_R).
    [M5] α⁴ Hermitian; U flips chirality; J⁴(ψᶜ) form (U†α⁴U)ᵀ = −α⁴; both chiral subspaces are
         isotropic for α⁴ (self-adjoint edge conditions).
  Not in Lean: the uniqueness counts (one 5D bilinear, two 4D: Sage kernels), the m_ββ ranges
  of [N5] and the profile integral of [M6] (Sage only).
-/

import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace DTWilliams.NeutrinoMass

/-! ## [N1] B − L anomalies. A block = (colour dim, SU(2) dim, Y, B − L), left-handed Weyl. -/

abbrev Block := ℚ × ℚ × ℚ × ℚ

/-- One SM generation as left-handed Weyl blocks: Q, uᶜ, dᶜ, L, eᶜ. -/
def SM : List Block :=
  [(3, 2, 1/6, 1/3), (3, 1, -2/3, -1/3), (3, 1, 1/3, -1/3), (1, 2, -1/2, -1), (1, 1, 1, 1)]

/-- The ν_R block, as its conjugate νᶜ. -/
def NUC : Block := (1, 1, 0, 1)

def T3 (c : ℚ) : ℚ := if c = 3 then 1/2 else 0
def T2 (w : ℚ) : ℚ := if w = 2 then 1/2 else 0

def aSU3 (F : List Block) : ℚ := (F.map fun b => T3 b.1 * b.2.1 * b.2.2.2).sum
def aSU2 (F : List Block) : ℚ := (F.map fun b => b.1 * T2 b.2.1 * b.2.2.2).sum
def aYY  (F : List Block) : ℚ := (F.map fun b => b.1 * b.2.1 * b.2.2.1 ^ 2 * b.2.2.2).sum
def aY   (F : List Block) : ℚ := (F.map fun b => b.1 * b.2.1 * b.2.2.1 * b.2.2.2 ^ 2).sum
def aGrav (F : List Block) : ℚ := (F.map fun b => b.1 * b.2.1 * b.2.2.2).sum
def aCubic (F : List Block) : ℚ := (F.map fun b => b.1 * b.2.1 * b.2.2.2 ^ 3).sum

theorem mixed_anomalies_vanish :
    aSU3 SM = 0 ∧ aSU2 SM = 0 ∧ aYY SM = 0 ∧ aY SM = 0 := by
  norm_num [aSU3, aSU2, aYY, aY, SM, T3, T2]

theorem grav_cubic_without_nuR : aGrav SM = -1 ∧ aCubic SM = -1 := by
  norm_num [aGrav, aCubic, SM]

theorem grav_cubic_with_nuR : aGrav (SM ++ [NUC]) = 0 ∧ aCubic (SM ++ [NUC]) = 0 := by
  norm_num [aGrav, aCubic, SM, NUC]

theorem nuR_keeps_mixed :
    aSU3 (SM ++ [NUC]) = 0 ∧ aSU2 (SM ++ [NUC]) = 0 ∧ aYY (SM ++ [NUC]) = 0 ∧
      aY (SM ++ [NUC]) = 0 := by
  norm_num [aSU3, aSU2, aYY, aY, SM, NUC, T3, T2]

/-- B − L charges: Q, uᶜ, dᶜ, L, eᶜ, νᶜ; Higgs H and H̃ carry 0. Each Yukawa is neutral. -/
theorem yukawas_conserve_BL :
    (1/3 : ℚ) + (-1/3) + 0 = 0 ∧ (1/3 : ℚ) + (-1/3) + 0 = 0 ∧
      (-1 : ℚ) + 1 + 0 = 0 ∧ (-1 : ℚ) + 1 + 0 = 0 := by norm_num

/-! ## [N2] The Weinberg operator and the partners -/

theorem LLHH_charges : (-1 : ℚ) + (-1) + 0 + 0 = -2 ∧ (-1/2 : ℚ) + (-1/2) + 1/2 + 1/2 = 0 := by
  norm_num

/-- A vector-like (Dirac) partner pair has charges q and −q: its mass term is neutral. -/
theorem partner_mass_neutral (q : ℚ) : q + -q = 0 := by ring

/-- Any diagram built from B − L-neutral vertices has total B − L zero, never −2. -/
theorem no_LLHH_from_neutral (vs : List ℚ) (h : ∀ v ∈ vs, v = 0) : vs.sum ≠ -2 := by
  have : vs.sum = 0 := List.sum_eq_zero h
  rw [this]; norm_num

/-- c = 1 Weinberg term at the 2.9 TeV partner scale: m = v²/(2M) in GeV. -/
theorem weinberg_at_partner_scale :
    (10.4 : ℝ) < 246.22 ^ 2 / (2 * 2900) ∧ (246.22 : ℝ) ^ 2 / (2 * 2900) < 10.5 := by
  norm_num

/-- The data (m ≤ 0.05 eV) need c ≤ 4.8e-12 at that scale. -/
theorem weinberg_coefficient_bound :
    (5e-11 : ℝ) / (246.22 ^ 2 / (2 * 2900)) < 4.8e-12 := by norm_num

/-! ## [N3] Dirac Yukawa (m₃² = Δm²₃₁ = 2.507e-3 eV² = 2.507e-21 GeV²) -/

theorem m3_bounds (m3 : ℝ) (h0 : 0 ≤ m3) (h : m3 ^ 2 = 2.507e-21) :
    5.006e-11 < m3 ∧ m3 < 5.008e-11 := by
  constructor <;> nlinarith [sq_nonneg (m3 - 5.006e-11), sq_nonneg (m3 + 5.008e-11)]

theorem dirac_yukawa (y : ℝ) (h0 : 0 ≤ y) (h : y ^ 2 = 2 * 2.507e-21 / 246.22 ^ 2) :
    2.87e-13 < y ∧ y < 2.88e-13 := by
  have h' : y ^ 2 = 2 * 2.507e-21 / 246.22 ^ 2 := h
  norm_num at h'
  constructor <;> nlinarith [sq_nonneg (y - 2.87e-13), sq_nonneg (y + 2.88e-13)]

/-! ## [N4] Seesaw -/

theorem seesaw_charpoly (m M l : ℝ) :
    Matrix.det !![0 - l, m; m, M - l] = l ^ 2 - M * l - m ^ 2 := by
  simp [Matrix.det_fin_two]; ring

theorem seesaw_sum_product (m M : ℝ) :
    let s := Real.sqrt (M ^ 2 + 4 * m ^ 2)
    (M + s) / 2 + (M - s) / 2 = M ∧ (M + s) / 2 * ((M - s) / 2) = -m ^ 2 := by
  intro s
  have hs : s ^ 2 = M ^ 2 + 4 * m ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · ring
  · nlinarith [hs]

theorem seesaw_light_bounds (m M : ℝ) (hM : 0 < M) (hm : m ≠ 0) :
    let l := (M - Real.sqrt (M ^ 2 + 4 * m ^ 2)) / 2;
    -m ^ 2 / M ≤ l ∧ l < 0 ∧ l ≤ -m ^ 2 / M + m ^ 4 / M ^ 3 := by
  intro l
  set s := Real.sqrt (M ^ 2 + 4 * m ^ 2) with hs_def
  have hs : s ^ 2 = M ^ 2 + 4 * m ^ 2 := Real.sq_sqrt (by positivity)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have m2 : 0 < m ^ 2 := by positivity
  have sM : M < s := by nlinarith
  -- upper: s ≤ M + 2m²/M
  have up : s ≤ M + 2 * m ^ 2 / M := by
    have : 0 ≤ M + 2 * m ^ 2 / M := by positivity
    have hsq : s ^ 2 ≤ (M + 2 * m ^ 2 / M) ^ 2 := by
      rw [hs]; field_simp; nlinarith [sq_nonneg (m ^ 2), pow_pos hM 2]
    nlinarith [sq_nonneg (s - (M + 2 * m ^ 2 / M))]
  -- lower: s ≥ M + 2m²/M − 2m⁴/M³
  have lo : M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3 ≤ s := by
    by_cases hneg : M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3 ≤ 0
    · linarith
    · push Not at hneg
      have hsq : (M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3) ^ 2 ≤ s ^ 2 := by
        rw [hs]
        have key : (M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3) ^ 2 =
            M ^ 2 + 4 * m ^ 2 - 8 * m ^ 6 / M ^ 4 + 4 * m ^ 8 / M ^ 6 := by
          field_simp; ring
        rw [key]
        have : 4 * m ^ 8 / M ^ 6 ≤ 8 * m ^ 6 / M ^ 4 ∨ 8 * m ^ 6 / M ^ 4 < 4 * m ^ 8 / M ^ 6 :=
          le_or_gt _ _
        rcases this with h | h
        · linarith
        · -- then m² > 2M², contradicting hneg
          exfalso
          have hM6 : 0 < M ^ 6 := by positivity
          have : 2 * M ^ 2 < m ^ 2 := by
            rw [div_lt_div_iff₀ (by positivity) hM6] at h
            have p : 0 < 4 * m ^ 6 * M ^ 4 := by positivity
            by_contra hc; push Not at hc
            nlinarith [mul_le_mul_of_nonneg_left hc p.le]
          have : M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3 ≤ 0 := by
            have e : M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3 =
                (M ^ 4 + 2 * m ^ 2 * M ^ 2 - 2 * m ^ 4) / M ^ 3 := by field_simp
            rw [e]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
            nlinarith
          linarith
      nlinarith [sq_nonneg (s - (M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3))]
  refine ⟨?_, ?_, ?_⟩
  · show -m ^ 2 / M ≤ (M - s) / 2
    have : -m ^ 2 / M = (M - (M + 2 * m ^ 2 / M)) / 2 := by field_simp; ring
    rw [this]; linarith
  · show (M - s) / 2 < 0
    linarith
  · show (M - s) / 2 ≤ -m ^ 2 / M + m ^ 4 / M ^ 3
    have : -m ^ 2 / M + m ^ 4 / M ^ 3 = (M - (M + 2 * m ^ 2 / M - 2 * m ^ 4 / M ^ 3)) / 2 := by
      field_simp; ring
    rw [this]; linarith

/-- y = 1 seesaw scale M = v²/(2 m₃) in GeV, from the m₃ bounds. -/
theorem seesaw_scale_y1 (m3 : ℝ) (h0 : 0 ≤ m3) (h : m3 ^ 2 = 2.507e-21) :
    6.0e14 < 246.22 ^ 2 / (2 * m3) ∧ 246.22 ^ 2 / (2 * m3) < 6.1e14 := by
  obtain ⟨l, u⟩ := m3_bounds m3 h0 h
  have hp : 0 < 2 * m3 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## [M1]–[M5] The Majorana question: DT's 5D gamma matrices over ℤ[i] -/

open Matrix

abbrev Z := GaussianInt
abbrev M4 := Matrix (Fin 4) (Fin 4) Z

def I : Z := ⟨0, 1⟩
/-- Complex conjugation on ℤ[i]. -/
def cz (z : Z) : Z := ⟨z.re, -z.im⟩
def cj (A : M4) : M4 := A.map cz

def g0 : M4 := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
def g1 : M4 := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def g2 : M4 := !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]
def g3 : M4 := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]
def g5 : M4 := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
def G4 : M4 := I • g5
def G : Fin 5 → M4 := ![g0, g1, g2, g3, G4]
def eta : Fin 5 → Z := ![1, -1, -1, -1, -1]

theorem g5_def : g5 = I • (g0 * g1 * g2 * g3) := by decide

theorem clifford : ∀ a b : Fin 5,
    G a * G b + G b * G a = if a = b then (2 * eta a) • (1 : M4) else 0 := by decide

theorem product_five : G 0 * G 1 * G 2 * G 3 * G 4 = 1 := by decide

theorem cj_product_five : cj (G 0) * cj (G 1) * cj (G 2) * cj (G 3) * cj (G 4) = 1 := by decide

theorem two_ne_zero_Z : (2 : Z) ≠ 0 := by decide

/-- [M1] No Majorana spinors in 5D: U Ḡᴹ = −Gᴹ U for all five M forces U = 0. -/
theorem no_5D_majorana (U : M4) (h : ∀ a : Fin 5, U * cj (G a) = -(G a * U)) : U = 0 := by
  have h' : ∀ a : Fin 5, ∀ X : M4, U * (cj (G a) * X) = -(G a * (U * X)) := by
    intro a X; rw [← mul_assoc, h a, neg_mul, mul_assoc]
  have key : U * (cj (G 0) * cj (G 1) * cj (G 2) * cj (G 3) * cj (G 4)) =
      -(G 0 * G 1 * G 2 * G 3 * G 4 * U) := by
    simp only [mul_assoc, h', h 4, mul_neg, neg_neg]
  rw [cj_product_five, product_five, mul_one, one_mul] at key
  refine Matrix.ext fun i j => ?_
  have hij := congrFun (congrFun key i) j
  simp only [Matrix.neg_apply] at hij
  have h2 : (2 : Z) * U i j = 0 := by rw [two_mul]; nth_rewrite 2 [hij]; simp
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero_Z
  · simpa using h

/-- [M1] In 4D, U = iγ² is a charge conjugation (and it sends G⁴ to +G⁴). -/
def Uc : M4 := I • g2

theorem charge_conj_4D : (∀ a : Fin 4, Uc * cj (G a.castSucc) = -(G a.castSucc * Uc)) ∧
    Uc * cj G4 = G4 * Uc := by decide

/-! ### [M2] Lorentz-invariant bilinears ψᵀCψ: C Σ + Σᵀ C = 0, Σ ∝ GᵃGᵇ − GᵇGᵃ -/

def Sg (a b : Fin 5) : M4 := G a * G b - G b * G a

def C5 : M4 := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
def C4 : M4 := Uc * g0

theorem C5_invariant : ∀ a b : Fin 5, C5 * Sg a b + (Sg a b)ᵀ * C5 = 0 := by decide

theorem C5_antisymmetric : C5ᵀ = -C5 ∧ C5 ≠ 0 := by decide

theorem C4_invariant_4D : ∀ a b : Fin 4,
    C4 * Sg a.castSucc b.castSucc + (Sg a.castSucc b.castSucc)ᵀ * C4 = 0 ∧
    (C4 * g5) * Sg a.castSucc b.castSucc + (Sg a.castSucc b.castSucc)ᵀ * (C4 * g5) = 0 := by
  decide

theorem C4_not_5D : ¬ ∀ a b : Fin 5, C4 * Sg a b + (Sg a b)ᵀ * C4 = 0 := by decide

theorem C5_is_C4g5 : C5 = -(C4 * g5) := by decide

/-! ### [M3] Chiral blocks (2P_R = 1 + γ⁵, 2P_L = 1 − γ⁵) -/

def QR : M4 := 1 + g5
def QL : M4 := 1 - g5

theorem C5_no_LR : QLᵀ * C5 * QR = 0 ∧ QRᵀ * C5 * QL = 0 := by decide

theorem C5_RR_majorana : QRᵀ * C5 * QR ≠ 0 ∧ (QRᵀ * C5 * QR)ᵀ = -(QRᵀ * C5 * QR) ∧
    QLᵀ * C5 * QL ≠ 0 := by decide

/-! ### [M5] The edge: α⁴ = γ⁰G⁴, J⁴ = ψ†α⁴ψ -/

def a4 : M4 := g0 * G4

theorem a4_hermitian : (cj a4)ᵀ = a4 := by decide

theorem charge_conj_flips_chirality : Uc * cj g5 = -(g5 * Uc) := by decide

/-- J⁴(ψᶜ) with ψᶜ = Uψ*: the form (U†α⁴U)ᵀ = −α⁴, which with the Grassmann swap gives
    J⁴(ψᶜ) = J⁴(ψ). -/
theorem J4_conjugate : ((cj Uc)ᵀ * a4 * Uc)ᵀ = -a4 := by decide

/-- Both chiral subspaces are isotropic for α⁴ (φ†α⁴ψ = 0): the chiral edge conditions are
    self-adjoint, and the Nambu pair (ψ right-handed, ψᶜ left-handed) is too. -/
theorem chiral_isotropic : (cj QR)ᵀ * a4 * QR = 0 ∧ (cj QL)ᵀ * a4 * QL = 0 := by decide

theorem dirac_mass_hermitian : (cj g0)ᵀ = g0 := by decide

/-! ### [M6] The edge term on the zero mode f = √(2μ) e^{−μx}: f(0)² = 2μ -/

theorem edge_mass (μ : ℝ) (hμ : 0 ≤ μ) : (Real.sqrt (2 * μ) * Real.exp (-μ * 0)) ^ 2 = 2 * μ := by
  rw [mul_zero, Real.exp_zero, mul_one, Real.sq_sqrt (by linarith)]

end DTWilliams.NeutrinoMass
