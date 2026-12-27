/-
  CP6 — Maxwell's demon and Landauer's principle (classic problem 6)

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980): first law dU = φ dS + F·dx and
  second law dS ≥ 0 (entropy = proper time). DT-FEP Paper A, recovery-spine row 3:
  kT F[q] = G[q] − F_eq, i.e. F(p) − F_eq = kT KL(p ‖ π).
  Companion Sage script: Layer1/Sage/cp6_landauer_demon.sage ([L1]–[L6]).

  Inputs:
    context        — stochastic thermodynamics as recovered in Paper A; one-molecule ideal gas.
    identification — entropy = proper time (a scalar): one bit is k ln 2 for every observer.
    premise        — second law dS ≥ 0.
    context        — problems 1–2: heat and T scale by φ (motion) and by the lapse (Tolman).

  Results:
    [L1] Szilard: ∫_{V/2}^{V} kT/x dx = kT ln 2.
    [L2] F(p) − F_eq = kT KL (two-state); KL ≥ 0 (Gibbs); fair-bit reset ΔF = kT ln 2, so
         W ≥ kT ln 2; a sudden quench dissipates exactly kT KL(before ‖ after).
    [L3] noisy demon: W(q) ≤ W(1 − ε) = kT (ln 2 − H(ε)); cycle net = −kT H(ε) ≤ 0.
    [L4] the Landauer margin scales by φ > 0 under problem 1's rule; a mixed rule breaks it.
    [L5] Szilard low + erase high nets 0 under Tolman; uniform T gives a positive gain.
    [L6] kT ln 2 at 300 K ∈ (2.870, 2.872) × 10⁻²¹ J.
  Not in Lean: the N-step protocol table (Sage only).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace DTWilliams.Landauer

open Real

/-! ### [L1] Szilard engine -/

theorem szilard {k T V : ℝ} (hV : 0 < V) :
    ∫ x in (V / 2)..V, k * T / x = k * T * log 2 := by
  have h : (fun x : ℝ => k * T / x) = fun x => k * T * x⁻¹ := by
    funext x; rw [div_eq_mul_inv]
  rw [h, intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) hV]
  congr 2
  field_simp

/-! ### [L2] Landauer -/

/-- Binary relative entropy KL(p ‖ q) and entropy H(p), in nats. -/
noncomputable def KL (p q : ℝ) : ℝ := (1 - p) * log ((1 - p) / (1 - q)) + p * log (p / q)
noncomputable def H (p : ℝ) : ℝ := -(1 - p) * log (1 - p) - p * log p

/-- Gibbs inequality, two-state: KL(p ‖ q) ≥ 0 for p, q ∈ (0, 1). -/
theorem kl_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ KL p q := by
  have a1 : 0 < 1 - p := by linarith
  have b1 : 0 < 1 - q := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos b1 a1)
  have h2 := log_le_sub_one_of_pos (div_pos hq0 hp0)
  rw [log_div b1.ne' a1.ne'] at h1
  rw [log_div hq0.ne' hp0.ne'] at h2
  have e1 : (1 - p) * (log (1 - q) - log (1 - p)) ≤ p - q := by
    have := mul_le_mul_of_nonneg_left h1 a1.le
    have e : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by field_simp; ring
    rw [e] at this; linarith
  have e2 : p * (log q - log p) ≤ q - p := by
    have := mul_le_mul_of_nonneg_left h2 hp0.le
    have e : p * (q / p - 1) = q - p := by field_simp
    rw [e] at this; linarith
  unfold KL
  rw [log_div a1.ne' b1.ne', log_div hp0.ne' hq0.ne']
  nlinarith [e1, e2]

/-- Gibbs non-equilibrium free energy, two states with Boltzmann factors z₀, z₁:
U − kT H(p) − F_eq = kT KL(p ‖ π), π = z₁/(z₀ + z₁) (Paper A row 3). -/
theorem free_energy_kl {k T p z0 z1 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 < z0) (h1 : 0 < z1) :
    ((1 - p) * (-(k * T) * log z0) + p * (-(k * T) * log z1)) - k * T * H p
      - (-(k * T) * log (z0 + z1)) = k * T * KL p (z1 / (z0 + z1)) := by
  have hZ : 0 < z0 + z1 := by linarith
  have a1 : 0 < 1 - p := by linarith
  have e : 1 - z1 / (z0 + z1) = z0 / (z0 + z1) := by field_simp; ring
  unfold KL H
  rw [e, log_div a1.ne' (div_pos h0 hZ).ne', log_div hp0.ne' (div_pos h1 hZ).ne',
    log_div h0.ne' hZ.ne', log_div h1.ne' hZ.ne']
  ring

/-- A fair degenerate bit has H(½) = ln 2: resetting it raises F by kT ln 2. -/
theorem fair_bit : H (1 / 2) = log 2 := by
  unfold H
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, log_inv]
  ring

/-- Landauer: if W − kT ln 2 = kT KL (dissipated part) with KL ≥ 0, then W ≥ kT ln 2. -/
theorem landauer {W k T D : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (h : W - k * T * log 2 = k * T * D) : k * T * log 2 ≤ W := by
  have : 0 ≤ k * T * D := mul_nonneg (mul_nonneg hk hT) hD
  linarith

/-- Logistic occupation p(x) = 1/(1 + eˣ) (kT = 1, E₀ = 0, E₁ = x). -/
noncomputable def pocc (x : ℝ) : ℝ := 1 / (1 + exp x)

lemma pocc_pos (x : ℝ) : 0 < pocc x := by unfold pocc; positivity
lemma pocc_lt_one (x : ℝ) : pocc x < 1 := by
  unfold pocc; rw [div_lt_one (by positivity)]; linarith [exp_pos x]
lemma log_pocc (x : ℝ) : log (pocc x) = -log (1 + exp x) := by
  unfold pocc; rw [one_div, log_inv]
lemma log_one_sub_pocc (x : ℝ) : log (1 - pocc x) = x - log (1 + exp x) := by
  have hA : 0 < 1 + exp x := by positivity
  have e : 1 - pocc x = exp x / (1 + exp x) := by unfold pocc; field_simp; ring
  rw [e, log_div (exp_pos x).ne' hA.ne', log_exp]
lemma log_one_add_exp_neg (x : ℝ) : log (1 + exp (-x)) = log (1 + exp x) - x := by
  have hA : 0 < 1 + exp x := by positivity
  have e : 1 + exp (-x) = (1 + exp x) * exp (-x) := by
    rw [add_mul, one_mul, ← exp_add]; simp; ring
  rw [e, log_mul hA.ne' (exp_pos _).ne', log_exp]; ring

/-- Sudden quench E₁: a → b at fixed occupation, then relaxation (kT = 1):
W − ΔF = KL(π_a ‖ π_b), the heat dissipated on relaxation. -/
theorem quench (a b : ℝ) :
    pocc a * (b - a) - (-log (1 + exp (-b)) + log (1 + exp (-a))) = KL (pocc a) (pocc b) := by
  unfold KL
  have pa := pocc_pos a; have pb := pocc_pos b
  have qa : 0 < 1 - pocc a := by linarith [pocc_lt_one a]
  have qb : 0 < 1 - pocc b := by linarith [pocc_lt_one b]
  rw [log_div qa.ne' qb.ne', log_div pa.ne' pb.ne', log_one_sub_pocc, log_one_sub_pocc,
    log_pocc, log_pocc, log_one_add_exp_neg, log_one_add_exp_neg]
  ring

/-! ### [L3] Noisy demon -/

/-- Work (units kT) from a Szilard engine whose partition is moved to q after a measurement
with error ε. -/
noncomputable def Wdemon (ε q : ℝ) : ℝ := (1 - ε) * log (2 * q) + ε * log (2 * (1 - q))

/-- The best position q = 1 − ε gives ln 2 − H(ε) = I(X;Y). -/
theorem demon_optimum {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : Wdemon ε (1 - ε) = log 2 - H ε := by
  have a : 0 < 1 - ε := by linarith
  unfold Wdemon H
  rw [show (1 : ℝ) - (1 - ε) = ε by ring, log_mul two_ne_zero a.ne', log_mul two_ne_zero h0.ne']
  ring

/-- …and it is the maximum: W(1 − ε) − W(q) = KL ≥ 0 for every q ∈ (0, 1). -/
theorem demon_max {ε q : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Wdemon ε q ≤ Wdemon ε (1 - ε) := by
  have a : 0 < 1 - ε := by linarith
  have b : 0 < 1 - q := by linarith
  have hkl := kl_nonneg (p := 1 - ε) (q := q) (by linarith) (by linarith) hq0 hq1
  unfold KL at hkl
  rw [show (1 : ℝ) - (1 - ε) = ε by ring, log_div h0.ne' b.ne', log_div a.ne' hq0.ne'] at hkl
  unfold Wdemon
  rw [show (1 : ℝ) - (1 - ε) = ε by ring, log_mul two_ne_zero a.ne', log_mul two_ne_zero h0.ne',
    log_mul two_ne_zero hq0.ne', log_mul two_ne_zero b.ne']
  nlinarith [hkl]

/-- Binary entropy is non-negative on (0, 1). -/
theorem H_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 ≤ H ε := by
  have a : 0 < 1 - ε := by linarith
  have l1 : log ε < 0 := log_neg h0 h1
  have l2 : log (1 - ε) < 0 := log_neg a (by linarith)
  unfold H
  nlinarith [mul_neg_of_pos_of_neg a l2, mul_neg_of_pos_of_neg h0 l1]

/-- Bennett: extract at most ln 2 − H(ε), erase the record at ln 2: net −H(ε) ≤ 0. -/
theorem demon_cycle {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : Wdemon ε (1 - ε) - log 2 ≤ 0 := by
  rw [demon_optimum h0 h1]
  linarith [H_nonneg h0 h1]

/-! ### [L4] Moving memory -/

/-- Problem 1's rule (Q and T both × φ): the margin scales by φ, so its sign is kept. -/
theorem margin_scales {Q0 T0 k φ : ℝ} (hφ : 0 < φ) (h : 0 ≤ Q0 - k * T0 * log 2) :
    Q0 * φ - k * (T0 * φ) * log 2 = φ * (Q0 - k * T0 * log 2) ∧
      0 ≤ Q0 * φ - k * (T0 * φ) * log 2 := by
  refine ⟨by ring, ?_⟩
  have : Q0 * φ - k * (T0 * φ) * log 2 = φ * (Q0 - k * T0 * log 2) := by ring
  rw [this]; exact mul_nonneg hφ.le h

/-- CONTROL: heat × φ but T × 1/φ turns a saturated erasure into an apparent violation. -/
theorem mixed_breaks {k T0 φ : ℝ} (hk : 0 < k) (hT : 0 < T0) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    (k * T0 * log 2) * φ - k * (T0 / φ) * log 2 < 0 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have hkt : 0 < k * T0 * log 2 := by positivity
  have : φ < 1 / φ := by
    rw [lt_div_iff₀ hφ0]; nlinarith
  have e : (k * T0 * log 2) * φ - k * (T0 / φ) * log 2 = (k * T0 * log 2) * (φ - 1 / φ) := by
    field_simp
  rw [e]
  exact mul_neg_of_pos_of_neg hkt (by linarith)

/-! ### [L5] Gravity -/

/-- Szilard at lapse N_b, work lifted to N_t, erasure at N_t: net = 0 under Tolman T N = T∞. -/
theorem tolman_no_engine {k Tinf Nb Nt : ℝ} (hb : 0 < Nb) (ht : 0 < Nt) :
    k * (Tinf / Nb) * log 2 * Nb / Nt - k * (Tinf / Nt) * log 2 = 0 := by
  field_simp; ring

/-- CONTROL: uniform local T, reversed cycle (extract high, lower the work, erase low) gains. -/
theorem uniform_T_engine {k T Nb Nt : ℝ} (hk : 0 < k) (hT : 0 < T) (hb : 0 < Nb) (hbt : Nb < Nt) :
    0 < k * T * log 2 * Nt / Nb - k * T * log 2 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have hc : 0 < k * T * log 2 := by positivity
  have : 1 < Nt / Nb := by rw [one_lt_div hb]; exact hbt
  have e : k * T * log 2 * Nt / Nb - k * T * log 2 = k * T * log 2 * (Nt / Nb - 1) := by
    field_simp
  rw [e]; exact mul_pos hc (by linarith)

/-! ### [L6] Number -/

theorem landauer_300K :
    (2.870e-21 : ℝ) < 1.380649e-23 * 300 * log 2 ∧ 1.380649e-23 * 300 * log 2 < (2.872e-21 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> nlinarith [h1, h2]

end DTWilliams.Landauer
