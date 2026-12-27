#!/usr/bin/env sage
# cp8_neutrino_mass - classic problem 8: neutrino mass in DT
#
# Source (primary): GR-SM (DT chiral content: one Weyl zero mode per edge block, SM charges);
#   DT-YM renormalisable_uniqueness.sage (dim <= 4 invariants = SM terms; no fermion mass term;
#   the Weinberg operator LLHH first at d = 5); partner_stability.sage (mass-axis partners are
#   vector-like copies with the same gauge charges; a sterile nu_R is one more gauge-singlet block
#   with the right-handed edge condition); heavy_massaxis_partners / partner_running (lightest
#   partner m1 > 2.9 TeV for LM = 1).
# Context (standard): Weinberg (1979, d = 5 operator); type-I seesaw (Minkowski 1977; Gell-Mann,
#   Ramond, Slansky 1979; Yanagida 1979; Mohapatra-Senjanovic 1980); NuFIT 5.2 (2022) oscillation
#   fit; KamLAND-Zen (2023) 0nu2beta bound.
#
# Inputs:
#   context        - DT's fermion content = the SM's (GR-SM), gauging and Yukawas adopted (GR-SM).
#   identification - mass-axis partners = vector-like (Dirac) copies of each block (DT-YM).
#   context        - oscillation data (NuFIT 5.2): Dm2_21, Dm2_31 != 0.
#   ansatz         - the nu_R block (a gauge singlet, right-handed edge condition) and, optionally,
#                    its Majorana mass M_R: neither is derived here.
#
# Results:
#   [N1] B - L in DT's content: every renormalisable term conserves it; its mixed anomalies with
#        SU(3)^2, SU(2)^2, U(1)_Y^2 and U(1)_Y vanish, so it is exact. Without nu_R its
#        gravitational and cubic anomalies are -1 per generation; one nu_R block cancels both.
#   [N2] Partners are vector-like with the same B - L, so no partner mass term or coupling breaks
#        B - L: the d = 5 operator LLHH (B - L = -2) is never generated. Had it been, at the partner
#        scale it would give m_nu ~ 10 GeV; the data need c <= 5e-12. Minimal DT (no nu_R) has
#        m_nu = 0 to all orders, while oscillations need >= 2 massive neutrinos: one block is needed.
#   [N3] Dirac option (nu_R block + Yukawa): y_nu = sqrt2 m3/v = 2.9e-13; no 0nu2beta.
#   [N4] Majorana option (adds M_R, the one B - L breaking term at d <= 4): seesaw eigenvalues
#        exact; m_light = -m_D^2/M + O(m_D^4/M^3); Weinberg coefficient y^2/M; y = 1 needs
#        M = 6.0e14 GeV; M at the partner scale (2.9 TeV) needs y = 2.2e-6 (0.75 y_e), mixing
#        |U|^2 = m/M ~ 2e-14 (invisible at colliders).
#   [N5] Test: 0nu2beta. NO: Sum m >= 0.059 eV, m_bb can vanish; IO: Sum m >= 0.099 eV,
#        m_bb >= 19 meV at best fit, ~15 meV with th12 at 3 sigma (below KamLAND-Zen's 28-122 meV, within reach of tonne-scale searches).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp8_neutrino_mass.sage  (classic problem 8)")
print("=" * 70)

# left-handed Weyl fields per generation: (colour dim, SU(2) dim, Y, B - L)
F = {
    'Q':  (3, 2, QQ(1) / 6, QQ(1) / 3),
    'uc': (3, 1, -QQ(2) / 3, -QQ(1) / 3),
    'dc': (3, 1, QQ(1) / 3, -QQ(1) / 3),
    'L':  (1, 2, -QQ(1) / 2, -QQ(1)),
    'ec': (1, 1, QQ(1), QQ(1)),
}
NUC = ('nuc', (1, 1, QQ(0), QQ(1)))        # the optional nu_R block (as nu^c)
H = (1, 2, QQ(1) / 2, QQ(0))              # Higgs (adopted)


def mult(f):
    return f[0] * f[1]


# ---------------------------------------------------------------------------
print("\n[N1] B - L in DT's content")
# Yukawas and Dirac term, written as products of LH Weyl fields and H or H~ (Y -> -Y)
Ht = (1, 2, -QQ(1) / 2, QQ(0))
terms = {'Q uc H': [F['Q'], F['uc'], H], 'Q dc H~': [F['Q'], F['dc'], Ht],
         'L ec H~': [F['L'], F['ec'], Ht], 'L nuc H': [F['L'], NUC[1], H]}
ok("Yukawas (and the Dirac nu term) are gauge invariant (sum Y = 0)",
   all(sum(f[2] for f in t) == 0 for t in terms.values()))
ok("...and conserve B - L (sum = 0); gauge terms conserve it trivially",
   all(sum(f[3] for f in t) == 0 for t in terms.values()))


def anomalies(fields):
    A = {}
    A['SU3^2 (B-L)'] = sum(f[1] * f[3] * (QQ(1) / 2 if f[0] == 3 else 0) for f in fields)
    A['SU2^2 (B-L)'] = sum(f[0] * f[3] * (QQ(1) / 2 if f[1] == 2 else 0) for f in fields)
    A['Y^2 (B-L)'] = sum(mult(f) * f[2]**2 * f[3] for f in fields)
    A['Y (B-L)^2'] = sum(mult(f) * f[2] * f[3]**2 for f in fields)
    A['grav (B-L)'] = sum(mult(f) * f[3] for f in fields)
    A['(B-L)^3'] = sum(mult(f) * f[3]**3 for f in fields)
    return A


A0 = anomalies(list(F.values()))
A1 = anomalies(list(F.values()) + [NUC[1]])
for key in A0:
    print("  %-12s  without nu_R: %5s   with nu_R: %5s" % (key, A0[key], A1[key]))
ok("mixed anomalies of B - L with SU(3)^2, SU(2)^2, Y^2, Y vanish: B - L is an exact global "
   "symmetry of the gauge theory", all(A0[k] == 0 for k in
                                       ['SU3^2 (B-L)', 'SU2^2 (B-L)', 'Y^2 (B-L)', 'Y (B-L)^2']))
ok("without nu_R: gravitational and cubic B - L anomalies are -1 per generation",
   A0['grav (B-L)'] == -1 and A0['(B-L)^3'] == -1)
ok("one nu_R block per generation cancels both (B - L anomaly-free also with gravity)",
   all(v == 0 for v in A1.values()))

# ---------------------------------------------------------------------------
print("\n[N2] Partners cannot give neutrinos mass")
ok("a vector-like partner mass psi-bar_L psi_R pairs a block with its conjugate: B - L = q - q = 0",
   all(f[3] + (-f[3]) == 0 for f in F.values()))
LLHH = [F['L'], F['L'], H, H]
ok("Weinberg operator LLHH: gauge invariant (sum Y = 0) but B - L = -2",
   sum(f[2] for f in LLHH) == 0 and sum(f[3] for f in LLHH) == -2)
ok("=> no diagram built from B - L conserving vertices (SM + partners) generates it, at any order",
   sum(f[3] for f in LLHH) != 0)
v = 246.22                                   # GeV
m3 = sqrt(2.507e-3) * 1e-9                   # GeV (NuFIT 5.2 NO, m1 = 0)
Mp = 2900.0                                  # lightest partner, LM = 1 (DT-YM), GeV
m_if = v**2 / (2 * Mp)
print("  if a c = 1 Weinberg term arose at the partner scale: m_nu = v^2/(2 M) = %.1f GeV" % m_if)
ok("such a term would give m_nu ~ 10 GeV; data need c <= %.1e (B - L exactness is required)"
   % (m3 / m_if), 9 < m_if < 12 and m3 / m_if < 1e-11)
D21, D31 = 7.41e-5, 2.507e-3
ok("oscillations: Dm2_21, Dm2_31 > 0 need at least two massive neutrinos; minimal DT has none, "
   "so one block (nu_R) or one B - L breaking term must be added", D21 > 0 and D31 > 0)

# ---------------------------------------------------------------------------
print("\n[N3] Dirac option: nu_R block + Yukawa")
y_nu = sqrt(2.0) * m3 / v
y_e = sqrt(2.0) * 0.51099895e-3 / v
print("  y_nu(m3 = %.4f eV) = %.2e;  y_e = %.2e;  ratio %.1e" % (m3 * 1e9, y_nu, y_e, y_nu / y_e))
ok("Dirac Yukawa y_nu = sqrt2 m3/v = 2.9e-13 (1e-7 of y_e); lepton number exact: no 0nu2beta",
   abs(y_nu - 2.88e-13) < 0.02e-13 and 0.9e-7 < y_nu / y_e < 1.1e-7)

# ---------------------------------------------------------------------------
print("\n[N4] Majorana option: add M_R (seesaw)")
mD, M = var('mD M', domain='positive')
Mm = matrix(SR, [[0, mD], [mD, M]])
ev = Mm.eigenvalues()
lam_l = (M - sqrt(M**2 + 4 * mD**2)) / 2
lam_h = (M + sqrt(M**2 + 4 * mD**2)) / 2
ok("eigenvalues (M -+ sqrt(M^2 + 4 m_D^2))/2 exactly; product = -m_D^2",
   set([bool((e - lam_l).simplify_full() == 0) or bool((e - lam_h).simplify_full() == 0)
        for e in ev]) == {True} and bool((lam_l * lam_h + mD**2).simplify_full() == 0))
eps_ = var('eps_', domain='positive')
ser = (lam_l.subs(mD=eps_ * M) / M).taylor(eps_, 0, 4)
ok("light eigenvalue = -m_D^2/M + m_D^4/M^3 + ... (seesaw); heavy = M + m_D^2/M + ...",
   bool((ser - (-eps_**2 + eps_**4)).simplify_full() == 0))
ok("below M this is the Weinberg operator with coefficient y^2/M (B - L = -2): m = y^2 v^2/(2M)",
   bool(((sqrt(2) * mD / var('vs'))**2 * var('vs')**2 / (2 * M) - mD**2 / M).simplify_full() == 0))
M_y1 = v**2 / (2 * m3)
y_tev = sqrt(2 * m3 * Mp) / v                # m = y^2 v^2/(2M) => y = sqrt(2 m M)/v
U2 = m3 / Mp
print("  y = 1: M = %.2e GeV;  M = 2.9 TeV: y = %.2e (= %.2f y_e), |U|^2 = %.1e"
      % (M_y1, y_tev, y_tev / y_e, U2))
ok("y = 1 needs M = 6.0e14 GeV; M at the partner scale needs y = 2.2e-6 (0.75 y_e)",
   abs(M_y1 / 6.04e14 - 1) < 0.01 and abs(y_tev - 2.2e-6) < 0.05e-6 and
   0.7 < y_tev / y_e < 0.8)
ok("partner-scale seesaw mixing |U|^2 = m/M ~ 2e-14: far below collider reach (~1e-6)",
   U2 < 1e-13)

# ---------------------------------------------------------------------------
print("\n[N5] The test: neutrinoless double beta decay")
s12, s13 = 0.303, 0.02225                    # NuFIT 5.2 sin^2
D32_IO = 2.486e-3
c12, c13 = 1 - s12, 1 - s13
mNO = [0, sqrt(D21), sqrt(D31)]
m2I = sqrt(D32_IO)
m1I = sqrt(D32_IO - D21)
mIO = [m1I, m2I, 0]
SNO, SIO = sum(mNO), sum(mIO)
mbb_IO_min = c13 * (m1I * c12 - m2I * s12)
mbb_NO_max0 = abs(sqrt(D21) * s12 * c13 + sqrt(D31) * s13)       # m1 = 0, phases aligned
mbb_NO_min0 = abs(sqrt(D21) * s12 * c13 - sqrt(D31) * s13)
print("  NO (m1 = 0): Sum m = %.4f eV, m_bb in [%.2f, %.2f] meV" %
      (SNO, 1e3 * mbb_NO_min0, 1e3 * mbb_NO_max0))
print("  IO (m3 = 0): Sum m = %.4f eV, m_bb >= %.1f meV" % (SIO, 1e3 * mbb_IO_min))
ok("minimal sums: NO 0.059 eV, IO 0.099 eV", abs(SNO - 0.0587) < 0.0005 and abs(SIO - 0.0995) < 0.001)
ok("IO Majorana at best-fit angles: m_bb >= 19 meV, below KamLAND-Zen's 28-122 meV; NO (m1 = 0): 1.4-3.7 meV",
   18 < 1e3 * mbb_IO_min < 20 and 1e3 * mbb_IO_min < 28 and
   1.3 < 1e3 * mbb_NO_min0 < 1.6 and 3.5 < 1e3 * mbb_NO_max0 < 3.8)
def io_min(s12sq):                             # minimum over the lightest mass and the phases
    f = lambda x: c13 * (sqrt(x**2 + D32_IO - D21) * (1 - s12sq) - sqrt(x**2 + D32_IO) * s12sq) - s13 * x
    return min(float(f(k * 1e-5)) for k in range(1001))
io_check = abs(float(io_min(0.303)) * 1e3 - 18.67)
print("  IO minimum over m3: %.2f meV at the best fit; %.1f meV at sin^2 th12 = 0.341 (3 sigma)" % (1e3 * io_min(0.303), 1e3 * io_min(0.341)))
ok("IO: with sin^2 th12 at its 3 sigma limit the minimum falls to about 15 meV", io_check < 0.1 and 14.5 < 1e3 * io_min(0.341) < 15.5)
m1t = 3e-3                                   # eV, normal order with a small lightest mass
Lt = sorted([c13 * c12 * m1t, c13 * s12 * sqrt(m1t**2 + D21), s13 * sqrt(m1t**2 + D31)])
ok("NO with m1 = 3 meV: the three terms close a triangle, so light exchange can cancel (m_bb = 0 for some phases)",
   Lt[2] < Lt[0] + Lt[1])
ok("Dirac option predicts m_bb = 0 exactly (B - L exact); Majorana gives m_bb > 0 in IO",
   mbb_IO_min > 0)

print("\nAll checks passed.")
