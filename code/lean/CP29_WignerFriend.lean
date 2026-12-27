/-
  CP29 — Classic problem 29: Wigner's friend (DT-Bayesian-plus capstone)

  SOURCE (primary): bp2, bp12, bp13, bp15 (42_DT-Bayesian-plus); cp27.
  Companion Sage script: Layer3/Sage/cp29_wigner_friend.sage ([W1]–[W7]).
  Context: Wigner 1961; Frauchiger–Renner 2018; Brukner 2018; Englert 1996 (duality).

  Results:
    [W2] visibility_vanishes (|c| < 1 ⇒ |c|^M → 0: a physical friend's lab erases Wigner's
         interference).
    [W3] duality_pure (V = |c|, D = √(1 − c²) ⇒ V² + D² = 1: interference for Wigner and a
         record for the friend are complementary).
    [W5] partial_control (reversing K of M carriers helps only up to |c|^(M−K) ≤ 1, and
         |c|^M ≤ |c|^(M−K)).
  Not in Lean: the state-vector computations (Sage).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

namespace DTWilliams.WignerFriend

/-! ## [W2] The physical friend's lab erases Wigner's interference -/

theorem visibility_vanishes (c : ℝ) (hc : |c| < 1) :
    Filter.Tendsto (fun M : ℕ => |c| ^ M) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc

/-! ## [W3] Duality: V² + D² = 1 for pure record states -/

/-- With overlap `c` of the two record states, Wigner's visibility is `|c|` and the
    distinguishability of the records is `√(1 − c²)`; their squares sum to one. -/
theorem duality_pure (c : ℝ) (hc : c ^ 2 ≤ 1) :
    |c| ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
  rw [sq_abs, Real.sq_sqrt (by linarith)]
  ring

/-! ## [W5] Wigner must control every record carrier -/

/-- Reversing `K` of the `M` carriers leaves visibility `|c|^(M-K)`: at least the
    uncontrolled value `|c|^M`, and never more than 1. -/
theorem partial_control (c : ℝ) (hc : |c| ≤ 1) (K M : ℕ) :
    |c| ^ M ≤ |c| ^ (M - K) ∧ |c| ^ (M - K) ≤ 1 := by
  constructor
  · exact pow_le_pow_of_le_one (abs_nonneg c) hc (Nat.sub_le M K)
  · exact pow_le_one₀ (abs_nonneg c) hc

end DTWilliams.WignerFriend
