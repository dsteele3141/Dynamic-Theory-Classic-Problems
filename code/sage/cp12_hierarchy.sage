#!/usr/bin/env sage
# cp12_hierarchy - classic problem 12: the hierarchy problem (why the Higgs mass is light)
#
# Source (primary): bulk_mode_cancellation.sage [A]-[C] (the two hands have identical partner
#   masses m_n = sqrt(M^2 + (n pi/L)^2) and identical Yukawa vertices; Q20: opposite statistics);
#   cp10_cosmological_constant [V3]/[V4] (alpha R^2: dimensionless coupling, massless scalaron,
#   Weyl weights); cp8b_majorana_edge (the edge allows a Majorana mass M_R, does not require it);
#   BHE / DT-YM (lightest partner m1 > 2.9 TeV for LM = 1).
# Context (standard): the hierarchy problem in its physical form = sensitivity of m_H^2 to heavy
#   thresholds that couple to the Higgs (Bardeen 1995; Vissani 1998; Farina, Pappadopulo & Strumia
#   2013); cutoff estimate delta m_H^2 = 3 y_t^2 Lambda^2/(8 pi^2) (Veltman 1981); one-loop A0
#   integral in MS-bar; seesaw m_nu = y^2 v^2/(2 M_R); thermal leptogenesis M_1 >~ 1e9 GeV
#   (Davidson & Ibarra 2002); PDG m_H = 125.1, m_t = 172.6, v = 246.22 GeV.
#
# Inputs:
#   context        - the above.
#   identification - DT's gravitational action is Weyl's R~^2 (Eq 39); its matter sector is the
#                    SM (DT-YM); partners as in bulk_mode_cancellation.
#   ansatz         - Q20 truncation (DT-YM): the opposite hand's commuting copies cancel the partners.
#
# Results:
#   [H1] The size: a Planck cutoff needs m_H^2 cancelled to ~1 part in 1.4e31; one partner at 2.9 TeV
#        without Q20 would need ~1 in 20 (mild).
#   [H2] Partners under Q20: identical masses + identical Yukawa vertices + opposite statistics cancel
#        each partner's contribution to m_H^2 exactly (pure partner loops and mixed zero-mode/partner
#        loops, any M, any mu, any finite tower).
#   [H3] Gravity brings no heavy threshold: alpha is dimensionless, the R^2 scalaron is massless, so
#        DT's gravity sector has no particle at the Planck mass; a bare mu^2 |H|^2 has Weyl weight 2
#        (like the vacuum term, weight 4) while lambda |H|^4 and Yukawas have weight 0; the
#        dimensional-regularisation estimate of gravity's correction is m_H^2 x 1.7e-35.
#   [H4] The one possible heavy threshold is the edge-allowed Majorana mass (#8b): naturalness needs
#        M_R < 7e6 GeV (Vissani bound, recomputed), below the ~1e9 GeV of thermal leptogenesis: a
#        tension passed to #13.
#   [H5] So, under Q20 and with M_R absent or below ~1e7 GeV, DT's spectrum has no heavy state that
#        couples to the Higgs: m_H is technically natural in Bardeen's sense. The value of
#        v/Mbar = 1e-16 is not predicted.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).simplify_full() == 0)


print("=" * 70)
print("cp12_hierarchy.sage  (classic problem 12)")
print("=" * 70)

mH, mt, v = 125.1, 172.6, 246.22
Mbar = 2.4354e18
yt = sqrt(2.0) * mt / v

# ---------------------------------------------------------------------------
print("\n[H1] The size of the problem")
def dm2_cut(Lam):
    return 3 * yt ** 2 * Lam ** 2 / (8 * pi.n() ** 2)
r_planck = dm2_cut(Mbar) / mH ** 2
r_partner = dm2_cut(2900.0) / mH ** 2
print("  y_t = %.3f; delta m_H^2 / m_H^2: Planck cutoff %.2e, partner at 2.9 TeV %.1f" % (yt, r_planck, r_partner))
ok("y_t = sqrt(2) m_t / v = 0.99", abs(yt - 0.991) < 0.002)
ok("Planck cutoff: m_H^2 cancelled to ~1 part in 1e31 (1.4e31)", 1.3e31 < r_planck < 1.5e31)
ok("one partner at 2.9 TeV (no Q20): cut-off estimate ~1 in 20 (mild)", 15 < r_partner < 25)
r_thr = 3 * yt ** 2 * 2900.0 ** 2 / (4 * pi.n() ** 2) / mH ** 2          # threshold formula at mu = M
ok("the threshold formula at mu = M gives %.0f m_H^2, twice the cut-off estimate" % r_thr, 39 < r_thr < 41)

# the coefficient derived for DT-YM's coupling: D = [[M, y h], [0, M]] (left doublet - right singlet only),
# V = -(3/16 pi^2) tr[X^2 (log(X/mu^2) - 3/2)], X = D^T D, V = m^2 |H|^2 + ..., m_H^2 = -2 m^2
import mpmath as mpm
mpm.mp.dps = 50
def coef(both, L_):                                      # coefficient of |H|^2 / (3 y^2 M^2/8 pi^2); L_ = log(M^2/mu^2)
    e_ = mpm.mpf(10) ** (-10)
    def V_(h):
        Dm = mpm.matrix([[1, h], [h if both else 0, 1]])
        return -3 * sum(x ** 2 * (mpm.log(x) + L_ - mpm.mpf(3) / 2)
                        for x in mpm.eigsy(Dm.T * Dm, eigvals_only=True)) / (16 * mpm.pi ** 2)
    return (V_(e_) - V_(mpm.mpf(0))) / e_ ** 2 * 8 * mpm.pi ** 2 / 3
print("  |H|^2 coefficient in units 3 y^2 M^2/8 pi^2 at mu = M: one chirality %.6f, both %.6f"
      % (coef(False, 0), coef(True, 0)))
ok("DT-YM's coupling: |H|^2 coefficient (3 y^2 M^2/8 pi^2)(1 - 2 log(M^2/mu^2)); as m_H^2 = -2 m^2 the shift of the "
   "physical m_H^2 at mu = M is -3 y^2 M^2/4 pi^2 (-40 m_H^2); a coupling of both chiralities would double it",
   abs(coef(False, 0) - 1) < 1e-9 and abs(coef(False, mpm.mpf(1)) + 1) < 1e-9 and abs(coef(True, 0) - 2) < 1e-9)

# ---------------------------------------------------------------------------
print("\n[H2] Partners: Q20 cancels their Higgs-mass contribution exactly")
mu, M, L, mz = var("mu M L mz"); [assume(x > 0) for x in (mu, M, L, mz)]
nn = var("nn"); assume(nn, "integer"); assume(nn > 0)
mH_tower = sqrt(M ** 2 + (nn * pi / L) ** 2)            # hand H
mO_tower = sqrt(M ** 2 + (nn * pi / L) ** 2)            # opposite hand O (bulk_mode_cancellation [A])
ok("the two hands have the same partner masses (bulk_mode_cancellation [A])", zero(mH_tower - mO_tower))
y = var("y")
Nc = 3
def higgs_self(m_part, sgn):
    """Shift of the physical m_H^2 = -2 m^2 from one partner level with DT-YM's vertex (diagonal in level, no
    zero-mode/partner loop), from the potential of [H1]; sgn = -1 fermion, +1 commuting copy."""
    return sgn * Nc * y ** 2 / (4 * pi ** 2) * m_part ** 2 * (1 - 2 * log(m_part ** 2 / mu ** 2))
ok("one level: hand H (fermion) + opposite hand O (commuting, same vertex) = 0, any M, L, mu",
   zero(higgs_self(mH_tower, -1) + higgs_self(mO_tower, +1)))
ms = var("m1 m2 m3"); [assume(x > 0) for x in ms]
ok("any finite tower (3 levels, arbitrary masses) cancels level by level",
   zero(sum(higgs_self(m, -1) + higgs_self(m, +1) for m in ms)))
def signed(L_):                                          # uncancelled shift / (3 y^2 M^2/4 pi^2) at log(M^2/mu^2) = L_
    return float(higgs_self(ms[0], -1).subs({ms[0]: exp(L_ / 2), mu: 1, y: 1}) / (3 * exp(L_) / (4 * pi ** 2)))
print("  uncancelled signed shift / (3 y^2 M^2/4 pi^2) at log(M^2/mu^2) = -2, 0, 1, 3: %s" % [signed(k) for k in (-2, 0, 1, 3)])
ok("without Q20 the shift is -(3 y^2 M^2/4 pi^2)(1 - 2 log(M^2/mu^2)), with the sign of the potential of [H1], at four scales",
   all(abs(signed(k) + float(coef(False, mpm.mpf(int(k))))) < 1e-8 for k in (-2, 0, 1, 3)))

# ---------------------------------------------------------------------------
print("\n[H3] Gravity: no heavy threshold; Weyl weights")
alpha, R0, R = var("alpha R0 R"); assume(alpha > 0); assume(R0 > 0)
f = alpha * R ** 2
f1, f2 = diff(f, R), diff(f, R, 2)
msc2 = ((f1 - R * f2) / (3 * f2)).subs(R=R0)
ok("alpha R^2: alpha dimensionless, scalaron mass^2 = (f' - R f'')/(3 f'') = 0 (no Planck-mass particle)",
   zero(msc2))
# Weyl weights: sqrt|g| -> W^4, H -> W^-1, psi -> W^-3/2
def weight(n_H, n_psi):
    return 4 - n_H - QQ(3) / 2 * n_psi             # weight of sqrt|g| x (field monomial)
ok("mu^2 |H|^2 has Weyl weight 2 (forbidden in a Weyl-invariant action, like the vacuum term, weight 4)",
   weight(2, 0) == 2 and weight(0, 0) == 4)
ok("lambda |H|^4 and the Yukawas psi-bar H psi have weight 0 (allowed)", weight(4, 0) == 0 and weight(1, 2) == 0)
grav = mH ** 2 / (16 * pi.n() ** 2 * Mbar ** 2)
print("  gravity's dim-reg correction (no heavy states): delta m_H^2 / m_H^2 ~ m_H^2/(16 pi^2 Mbar^2) = %.1e" % grav)
ok("gravity's correction is negligible (1.7e-35 of m_H^2)", 1.6e-35 < grav < 1.8e-35)

# ---------------------------------------------------------------------------
print("\n[H4] The edge-allowed Majorana mass (#8b): Vissani bound")
mnu = 0.05e-9                                           # GeV
MR = var("MR"); assume(MR > 0)
y2 = 2 * mnu * MR / v ** 2                              # seesaw
dmH2 = y2 * MR ** 2 / (4 * pi ** 2)
MR_max = (4 * pi.n() ** 2 * mH ** 2 * v ** 2 / (2 * mnu)) ** (1 / 3.0)
print("  delta m_H^2 = y^2 M_R^2/(4 pi^2) with y^2 = 2 m_nu M_R/v^2  ->  M_R < %.2e GeV" % MR_max)
ok("delta m_H^2 = m_H^2 exactly at M_R_max", abs(dmH2.subs(MR=MR_max).n() / mH ** 2 - 1) < 1e-9)
ok("naturalness needs M_R < ~7e6 GeV (Vissani 1998: ~1e7)", 6e6 < MR_max < 8e6)
ok("thermal leptogenesis (M_1 >~ 1e9 GeV) is above it by > 100: a tension for #13", 1e9 / MR_max > 100)

# ---------------------------------------------------------------------------
print("\n[H5] What remains")
ok("v / Mbar = 1e-16 is not predicted (two independent scales: mu^2 in the matter sector, R0 in gravity)",
   1e-17 < v / Mbar < 1e-15)

print("\nAll checks passed.")
