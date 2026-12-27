/-
  CP7 — the Gibbs paradox (classic problem 7)

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980): first law dU = φ dS + F·dx over
  the 5D coordinates (space, time, mass); entropy = proper time. Problem 6 (CP6_LandauerDemon):
  binary entropy H, KL ≥ 0. Companion Sage script: Layer1/Sage/cp7_gibbs_paradox.sage ([G1]–[G6]).

  Inputs:
    context        — classical ideal monatomic gas; an intensive chemical potential.
    identification — the mass coordinate x⁴ is a first-law coordinate: at fixed m its work term
                     is −μ dN, so particle number is a thermodynamic variable.
    identification — entropy = proper time (a scalar).
    context        — Jaynes: entropy relative to what the observer distinguishes.

  Entropies are written with the thermal-wavelength and entropy constants absorbed into C:
    Boltzmann  S_B = N k (log V + 3/2 log(U/N) + C − 1)      (no 1/N!)
    Sackur–Tetrode  S = N k (log V − log N + 3/2 log(U/N) + C).

  Results:
    [G1] S_B(2U, 2V, 2N) − 2 S_B = 2 N k log 2 (not extensive; spurious mixing entropy).
    [G2] μ/T intensive ⇔ g(aN) − g(N) = −k log a (g = f′): forces g N = −k log N + g 1
         (Stirling form of −k log N!); f = 0 fails; f = −k(N log N − N) + cN has f′ = −k log N + c;
         S_B + f = Sackur–Tetrode; Sackur–Tetrode is homogeneous of degree 1;
         ∂S/∂U = 3Nk/(2U) = 1/T, ∂S/∂V = Nk/V = P/T.
    [G3] identical gases (equal density) mix with ΔS = 0; distinct: −k Σ N log x; equal: 2Nk log 2.
    [G4] JS(ε) = log 2 − H(ε), 0 ≤ JS ≤ log 2, JS(½) = 0.
    [G5] ΔS = Q/T invariant under Q, T ↦ φQ, φT.
    [G6] 2 R log 2 ∈ (11.52, 11.53) J/K.
  Not in Lean: the Gaussian JS curve and the argon Sackur–Tetrode value (Sage only).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import CP6_LandauerDemon

namespace DTWilliams.Gibbs

open Real DTWilliams.Landauer

/-! ### [G1] The paradox -/

/-- Boltzmann entropy (no 1/N!). -/
noncomputable def SB (k C U V N : ℝ) : ℝ := N * k * (log V + 3 / 2 * log (U / N) + C - 1)

/-- Sackur–Tetrode entropy. -/
noncomputable def ST (k C U V N : ℝ) : ℝ := N * k * (log V - log N + 3 / 2 * log (U / N) + C)

theorem SB_not_extensive {k C U V N : ℝ} (hV : 0 < V) :
    SB k C (2 * U) (2 * V) (2 * N) - 2 * SB k C U V N = 2 * N * k * log 2 := by
  unfold SB
  rw [mul_div_mul_left _ _ two_ne_zero, log_mul two_ne_zero hV.ne']
  ring

/-! ### [G2] The mass term forces 1/N! -/

/-- Intensivity of μ/T under (U, V, N) ↦ a(U, V, N) forces g N = −k log N + g 1. -/
theorem intensive_forces {k : ℝ} (g : ℝ → ℝ)
    (h : ∀ a N : ℝ, 0 < a → 0 < N → g (a * N) - g N = -k * log a) :
    ∀ N : ℝ, 0 < N → g N = -k * log N + g 1 := by
  intro N hN
  have := h N 1 hN one_pos
  rw [mul_one] at this
  linarith

/-- …and every such g satisfies the intensivity condition. -/
theorem stirling_intensive (k c : ℝ) :
    ∀ a N : ℝ, 0 < a → 0 < N →
      (-k * log (a * N) + c) - (-k * log N + c) = -k * log a := by
  intro a N ha hN
  rw [log_mul ha.ne' hN.ne']; ring

/-- CONTROL: Boltzmann (f = 0, g = 0) is not intensive when k ≠ 0. -/
theorem boltzmann_not_intensive {k : ℝ} (hk : k ≠ 0) :
    ¬ ∀ a N : ℝ, 0 < a → 0 < N → (0 : ℝ) - 0 = -k * log a := by
  intro h
  have := h 2 1 two_pos one_pos
  have hl : 0 < log 2 := log_pos one_lt_two
  have : k * log 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hk h1
  · linarith

/-- f(N) = −k(N log N − N) + cN has f′(N) = −k log N + c. -/
theorem stirling_deriv (k c : ℝ) {N : ℝ} (hN : 0 < N) :
    HasDerivAt (fun x => -k * (x * log x - x) + c * x) (-k * log N + c) N := by
  have h := ((hasDerivAt_id' N).mul (hasDerivAt_log hN.ne')).sub (hasDerivAt_id' N)
  have h2 := (h.const_mul (-k)).add ((hasDerivAt_id' N).const_mul c)
  convert h2 using 1
  field_simp
  ring

/-- Boltzmann + the forced f (c = 0) is Sackur–Tetrode. -/
theorem SB_plus_stirling (k C U V N : ℝ) :
    SB k C U V N + (-k * (N * log N - N)) = ST k C U V N := by
  unfold SB ST; ring

/-- Sackur–Tetrode is homogeneous of degree 1 (so the Euler relation holds). -/
theorem ST_homogeneous {k C U V N a : ℝ} (ha : 0 < a) (hV : 0 < V) (hN : 0 < N) :
    ST k C (a * U) (a * V) (a * N) = a * ST k C U V N := by
  unfold ST
  rw [mul_div_mul_left _ _ ha.ne', log_mul ha.ne' hV.ne', log_mul ha.ne' hN.ne']
  ring

/-- ∂S/∂U = 3Nk/(2U) = 1/T (U = 3/2 N k T). -/
theorem ST_dU {k C V N U : ℝ} (hN : 0 < N) (hU : 0 < U) :
    HasDerivAt (fun x => ST k C x V N) (3 * N * k / (2 * U)) U := by
  unfold ST
  have h1 : HasDerivAt (fun x => log (x / N)) ((1 / N) / (U / N)) U :=
    ((hasDerivAt_id' U).div_const N).log (by positivity)
  have h2 := (((h1.const_mul (3 / 2)).const_add (log V - log N)).add_const C).const_mul (N * k)
  convert h2 using 1
  field_simp

/-- ∂S/∂V = Nk/V = P/T. -/
theorem ST_dV {k C U N V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun x => ST k C U x N) (N * k / V) V := by
  unfold ST
  have h1 := hasDerivAt_log hV.ne'
  have h2 := ((((h1.sub_const (log N)).add_const (3 / 2 * log (U / N))).add_const C)).const_mul
    (N * k)
  convert h2 using 1
  field_simp

/-! ### [G3] Mixing -/

/-- Sackur–Tetrode at fixed temperature (constants in C). -/
noncomputable def S0 (k C V N : ℝ) : ℝ := N * k * (log V - log N + C)

/-- Identical gases at equal density v: ΔS = 0. -/
theorem mix_identical {k C v NA NB : ℝ} (hv : 0 < v) (hA : 0 < NA) (hB : 0 < NB) :
    S0 k C ((NA + NB) * v) (NA + NB) - S0 k C (NA * v) NA - S0 k C (NB * v) NB = 0 := by
  have hAB : 0 < NA + NB := by linarith
  unfold S0
  rw [log_mul hAB.ne' hv.ne', log_mul hA.ne' hv.ne', log_mul hB.ne' hv.ne']
  ring

/-- Distinct species at equal density: ΔS = −k (N_A log x_A + N_B log x_B). -/
theorem mix_distinct {k C v NA NB : ℝ} (hv : 0 < v) (hA : 0 < NA) (hB : 0 < NB) :
    S0 k C ((NA + NB) * v) NA + S0 k C ((NA + NB) * v) NB
      - S0 k C (NA * v) NA - S0 k C (NB * v) NB
      = -k * (NA * log (NA / (NA + NB)) + NB * log (NB / (NA + NB))) := by
  have hAB : 0 < NA + NB := by linarith
  unfold S0
  rw [log_mul hAB.ne' hv.ne', log_mul hA.ne' hv.ne', log_mul hB.ne' hv.ne',
    log_div hA.ne' hAB.ne', log_div hB.ne' hAB.ne']
  ring

/-- Equal amounts: ΔS = 2Nk log 2 (one bit per particle). -/
theorem mix_equal {k N : ℝ} (hN : 0 < N) :
    -k * (N * log (N / (N + N)) + N * log (N / (N + N))) = 2 * N * k * log 2 := by
  rw [show N / (N + N) = 1 / 2 by field_simp; ring, one_div, log_inv]
  ring

/-! ### [G4] Partial distinguishability -/

/-- Jensen–Shannon divergence of the two label distributions (1−ε, ε) and (ε, 1−ε). -/
noncomputable def JS (ε : ℝ) : ℝ := H ((1 - ε + ε) / 2) - (H (1 - ε) + H ε) / 2

lemma H_symm (ε : ℝ) : H (1 - ε) = H ε := by
  unfold H; rw [show (1 : ℝ) - (1 - ε) = ε by ring]; ring

theorem JS_eq (ε : ℝ) : JS ε = log 2 - H ε := by
  unfold JS
  rw [show (1 - ε + ε) / 2 = (1 : ℝ) / 2 by ring, fair_bit, H_symm]
  ring

theorem JS_half : JS (1 / 2) = 0 := by
  rw [JS_eq, fair_bit]; ring

/-- 0 ≤ JS ≤ log 2: the lower bound is Gibbs (KL(ε ‖ ½) ≥ 0), the upper is H ≥ 0. -/
theorem JS_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 ≤ JS ε ∧ JS ε ≤ log 2 := by
  have a : 0 < 1 - ε := by linarith
  have hkl := kl_nonneg (p := ε) (q := 1 / 2) h0 h1 (by norm_num) (by norm_num)
  have e : KL ε (1 / 2) = log 2 - H ε := by
    unfold KL H
    rw [show (1 - ε) / (1 - 1 / 2) = 2 * (1 - ε) by ring, show ε / (1 / 2) = 2 * ε by ring,
      log_mul two_ne_zero a.ne', log_mul two_ne_zero h0.ne']
    ring
  rw [JS_eq]
  exact ⟨by linarith, by linarith [H_nonneg h0 h1]⟩

/-! ### [G5] Frames -/

theorem entropy_invariant {Q0 T0 φ : ℝ} (hφ : φ ≠ 0) (hT : T0 ≠ 0) :
    (Q0 * φ) / (T0 * φ) = Q0 / T0 := by
  field_simp

/-! ### [G6] Number -/

theorem mixing_one_mol :
    (11.52 : ℝ) < 2 * (1.380649e-23 * 6.02214076e23) * log 2 ∧
      2 * (1.380649e-23 * 6.02214076e23) * log 2 < (11.53 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [show (2 : ℝ) * (1.380649e-23 * 6.02214076e23) = 16.62892523630648 by norm_num]
  constructor <;> nlinarith [h1, h2]

end DTWilliams.Gibbs
