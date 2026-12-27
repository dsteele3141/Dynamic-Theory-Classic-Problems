#!/usr/bin/env sage
# cp14_dark_matter - classic problem 14: dark matter
#
# Source (primary): renormalisable_uniqueness (DT-YM: DT's d <= 4 sector is the SM's); Q20 (DT-YM:
#   truncation, no partners); partner_stability [A]-[D] (without Q20: partner parity exact for one
#   native M, the lightest partner nu' is a Dirac SU(2)-doublet fermion, Goodman-Witten cross
#   section); bh_hawking_routes (lightest partner m_1 > 2.9 TeV for LM = 1); cp4_equivalence_principle
#   [E3] (every u4 term is parallel to u); cp8b_majorana_edge [M2] (the one 5D Majorana bilinear is
#   psi^T C5 psi with C5 ~ C gamma5); cp10 (Lambda); cp13 (eta_B, resonant leptogenesis at
#   1 TeV - 7.2e6 GeV, L = -51/28 B); BHE bh_evaporation (Hawking emission exact, SM species only).
# Context (standard, indicative imported numbers): Planck 2018 (Omega_c h^2 = 0.120, Omega_b h^2 =
#   0.0224, Sum m_nu < 0.12 eV); NuFIT (Dm^2_21 = 7.42e-5, Dm^2_31 = 2.515e-3 eV^2); Goodman-Witten
#   1985; LZ 2025 (~3e-47 cm^2 at 1 TeV, scaling as M); Dirac-doublet thermal relic 0.12 at 1.1 TeV
#   (scaling as M^2); Tucker-Smith & Weiner 2001 (inelastic DM); Dodelson-Widrow 1994, Abazajian
#   2006 (DW yield), Shi-Fuller 1999, Pal-Wolfenstein 1982 (N -> nu gamma), X-ray limit
#   sin^2 2theta < 1e-10 at 7 keV (indicative); Hawking 1975, Page 1976, Carr et al. (PBH window);
#   Milgrom 1983 (a0 = 1.2e-10 m/s^2).
#
# Inputs:
#   context        - the above.
#   identification - DT's d <= 4 matter sector = SM + nu_R singlets (DT-YM, #8); GR's field
#                    equations recovered at u4 = 0 (GR-SM).
#   ansatz         - Q20 truncation (DT-YM); [D4] examines DT with Q20 relaxed.
#   premise        - one native M for every block (partner_stability: makes partner parity exact).
#
# Results:
#   [D1] Target: Omega_c h^2 = 0.120 = 5.4 x baryons; cold, neutral, stable, non-baryonic.
#   [D2] Under Q20 DT's spectrum has no candidate that direct searches could see (a heavy singlet that lives to
#        today is coupled too weakly): active neutrinos give < 1.1% and are hot;
#        the leptogenesis singlets of #13 decay in < 1e-10 s; no partners.
#   [D3] DT's gravity cannot replace dark matter: u4 = 0 gives Einstein's equations; every u4
#        departure acts along u (cp4), so its centripetal part is exactly 0 against the 3.4e-11
#        m/s^2 a galaxy needs at 30 kpc; Lambda adds 3e-15 m/s^2 outward. c H0/2 pi ~ a0 (Milgrom)
#        is a coincidence DT cannot use.
#   [D4] Without Q20 the neutral partner nu' (Dirac doublet, m_1 > 2.9 TeV) is stable only if no charged
#        partner is lighter (the Yukawa lowers one by d/2: 53 MeV for mu, 888 MeV for tau; premise). If stable,
#        it is excluded as the dark matter at 2.9 TeV: thermal relic overcloses (x7); Z exchange exceeds LZ by 2.6e7, so
#        it can be at most 4e-8 of the dark matter. The inelastic escape needs a splitting
#        > 400 keV; DT's only Delta L = 2 term, psi^T C gamma5 psi, keeps every partner level
#        exactly Dirac (|E| = sqrt(m^2 + mu^2) twice, any phase; psi^T C psi would split to m +- mu).
#   [D7] With DT-YM's Yukawa (one chirality) the doublet acquires a small splitting: <= m_nu for one singlet.
#        Several singlets could exceed the threshold only by cancelling in the light mass (example given).
#   [D5] What DT allows (each needs a premise DT does not supply): a third singlet N1 as keV
#        sterile dark matter (lifetime OK; Dodelson-Widrow underproduces at the X-ray limit, and
#        #13's lepton asymmetry is 1e4 too small for Shi-Fuller), which would leave the lightest
#        active neutrino ~massless (Sum m = 0.059 eV); primordial black holes (Hawking exact,
#        window 1e17-1e22 g open as in GR); a QCD axion as an added field (#11: no Wilson-line axion).

from sage.all import *
import math


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp14_dark_matter.sage  (classic problem 14)")
print("=" * 70)

PI = float(pi)
c_ms = 2.99792458e8
G_N = 6.674e-11
hbar_Js = 1.0546e-34
GeV_s = 6.582e-25          # hbar in GeV s
cm2_per_GeV2 = 0.3894e-27  # (hbar c)^2 in cm^2 GeV^2
t_U = 4.35e17              # age of the universe, s

# ---------------------------------------------------------------------------
print("\n[D1] The target")
Och2, Obh2 = 0.1200, 0.02237
print("  Omega_c h^2 = %.4f, Omega_b h^2 = %.5f, ratio %.2f" % (Och2, Obh2, Och2 / Obh2))
ok("dark matter is 5.4 x the baryons (Planck 2018); baryons are fixed by eta_B (#13), so it is non-baryonic",
   5.3 < Och2 / Obh2 < 5.5)

# ---------------------------------------------------------------------------
print("\n[D2] Under Q20 DT's spectrum (SM + nu_R) has no candidate")
Sm_max = 0.12                      # eV, Planck + BAO
Onuh2 = Sm_max / 93.14
print("  active neutrinos: Omega_nu h^2 <= %.2e = %.2f%% of the dark matter" % (Onuh2, 100 * Onuh2 / Och2))
ok("active neutrinos give < 1.1% of the dark matter", Onuh2 / Och2 < 0.011)
p_nu0 = 3.15 * 1.676e-4            # mean momentum today, eV (T_nu = 1.945 K)
z_nr = Sm_max / p_nu0 - 1          # no single state is heavier than the sum
ok("each active neutrino (m < 0.12 eV) is still relativistic at matter-radiation equality (z_nr = %.0f < 3400): hot"
   % z_nr, z_nr < 3400)
v_ew, mt = 246.22, 0.05e-9         # GeV
taus = []
for M in [1e3, 1e6, 7.2e6]:
    y2 = 2 * mt * M / v_ew ** 2
    Gam = y2 * M / (8 * PI)
    taus.append(GeV_s / Gam)
print("  #13 singlets (m~ = 0.05 eV): tau = %s s at M = 1e3, 1e6, 7.2e6 GeV" % ", ".join("%.1e" % t for t in taus))
ok("the leptogenesis singlets of #13 decay in < 1e-10 s (before BBN): not dark matter", max(taus) < 1e-10)
# any singlet of 1 TeV or more that survives to today: tau = 8 pi hbar/(y^2 M) > age bounds its coupling and mixing
age_s = 4.35e17
y2max = [8 * PI * GeV_s / (M * age_s) for M in [1e3, 1e6, 1e10]]
th2 = [yy * v_ew ** 2 / (2 * M ** 2) for yy, M in zip(y2max, [1e3, 1e6, 1e10])]
print("  a singlet with tau > age needs y^2 < %.0e, mixing^2 < %.0e at 1 TeV (y = 1e-25: tau = %.1e s)"
      % (y2max[0], th2[0], 8 * PI * GeV_s / (1e-50 * 1e3)))
ok("a singlet of 1 TeV or more can be long-lived only with mixing^2 < 1e-44: its Z exchange, ~ mixing^4, is unobservable",
   max(th2) < 1e-44)
print("  partners: absent under Q20 (DT-YM). DT's d <= 4 sector has no other field.")

# ---------------------------------------------------------------------------
print("\n[D3] DT's gravity cannot stand in for dark matter")
lam, u0, u1, u2 = var("lam u0 u1 u2")
u = vector([u0, u1, u2, 0])        # 4-velocity of a body on an orbit in the x-y plane
F = lam * u                        # every u4 term of DT's equation of motion (cp4 [E3])
# at the instant the body moves along x (u2 = 0) the centre lies along -y: radial unit e_r = (0, 0, 1, 0)
e_r = vector([0, 0, 1, 0])
cent = (F * e_r).subs(u2=0)
ok("a force parallel to u has zero centripetal component (it changes the mass and the path parameter, not the orbit)",
   bool(cent == 0))
Msun, kpc = 1.989e30, 3.0857e19
Mb, r, vobs = 6e10 * Msun, 30 * kpc, 2.0e5
a_need = vobs ** 2 / r - G_N * Mb / r ** 2
print("  galaxy (M_b = 6e10 M_sun, v = 200 km/s flat): extra centripetal needed at 30 kpc = %.2e m/s^2" % a_need)
ok("a Milky-Way-like rotation curve needs ~3.4e-11 m/s^2 extra at 30 kpc; DT's u4 terms supply 0",
   3.0e-11 < a_need < 3.8e-11)
Lam = 1.1056e-52                   # m^-2
a_L = Lam * c_ms ** 2 * r / 3
ok("Lambda (#10) gives %.1e m/s^2 OUTWARD at 30 kpc: wrong sign, 1e-4 of the need" % a_L,
   a_L < 1e-3 * a_need)
H0 = 67.4e3 / 3.0857e22
print("  c H0 / 2 pi = %.2e m/s^2 vs Milgrom a0 = 1.2e-10: a coincidence; DT's drift (velocity along x4 ~ H0 x4)" % (c_ms * H0 / (2 * PI)))
print("  is a rescaling of gamma, acts along u, and cannot supply it.")
print("  u4 = 0 gives Einstein's equations (GR-SM): Newtonian galaxy dynamics, as in GR.")

# ---------------------------------------------------------------------------
print("\n[D4] Without Q20: the partner nu', if stable, is excluded as the dark matter however it was made")
m1 = 2900.0                        # GeV, lightest partner for LM = 1 (bh_hawking_routes / DT-YM)
Om_th = 0.12 * (m1 / 1100.0) ** 2
ok("thermal relic at m_1 = 2.9 TeV: Omega h^2 = %.2f, overcloses by x%.0f" % (Om_th, Om_th / 0.12), Om_th / 0.12 > 5)
GF, mn = 1.1664e-5, 0.93957
Zx, Ax = 54, 131
sw2 = 0.2312
QW = (Ax - Zx) - (1 - 4 * sw2) * Zx
mu_n = mn * m1 / (mn + m1)
sig = mu_n ** 2 * GF ** 2 * (QW / Ax) ** 2 / (2 * PI) * cm2_per_GeV2
LZ = 3e-47 * (m1 / 1000.0)
print("  Z exchange (Dirac doublet, vector coupling): sigma_n = %.2e cm^2; LZ at 2.9 TeV %.1e; ratio %.1e"
      % (sig, LZ, sig / LZ))
ok("direct detection excludes nu' by > 1e7", sig / LZ > 1e7)
ok("so nu' at 2.9 TeV can be at most %.0e of the dark matter (the limit grows with mass), whatever the production (thermal or not)" % (LZ / sig),
   LZ / sig < 5e-8)
def light_charged(d_, m_=2900.0):                                 # m - (lighter singular value of [[m, d], [0, m]]), MeV
    return 1e3 * (m_ - (math.sqrt(m_ ** 2 + d_ ** 2 / 4) - d_ / 2))
print("  charged partners lie below m by %.0f MeV (mu) and %.0f MeV (tau) at tree level; electroweak loops raise them"
      % (light_charged(0.10566), light_charged(1.77686)))
ok("so partner parity alone does not make nu' stable: the lighter tau partner is below it by d/2 at tree level",
   abs(light_charged(1.77686) - 888) < 1 and abs(light_charged(0.10566) - 52.8) < 0.1)
mXe = 131.29 * 0.93149
vmax = (544 + 232) / 2.99792458e5
dmax = 0.5 * mXe * vmax ** 2 * 1e6   # keV
print("  inelastic escape (Tucker-Smith-Weiner): needs a Majorana splitting delta > %.0f keV (xenon)" % dmax)
ok("the inelastic threshold is ~400 keV", 350 < dmax < 450)

# 4-component check: the two Lorentz-invariant Delta L = 2 bilinears, psi^T C psi and psi^T C g5 psi,
# added to a Dirac mass m. Bogoliubov spectrum at rest.
Qb = QQbar
I2, Z2 = identity_matrix(Qb, 2), zero_matrix(Qb, 2)
sx = matrix(Qb, [[0, 1], [1, 0]]); sy = matrix(Qb, [[0, -I], [I, 0]]); sz = matrix(Qb, [[1, 0], [0, -1]])
blk = lambda a, b, c, d: block_matrix([[a, b], [c, d]])
g0 = blk(Z2, I2, I2, Z2)
gs = [blk(Z2, s, -s, Z2) for s in (sx, sy, sz)]
g5 = I * g0 * gs[0] * gs[1] * gs[2]
Cc = I * gs[1] * g0
mD4 = 3


def spectrum(A, mu):
    B = Cc * A
    K = g0 * B.conjugate_transpose() * g0.transpose()
    H = block_matrix([[mD4 * g0, mu.conjugate() * g0 * K * g0.transpose()],
                      [-mu * g0.conjugate() * K.conjugate() * g0, -mD4 * g0.conjugate()]])
    return sorted(set(abs(e) for e in H.eigenvalues()))


ok("both bilinears are antisymmetric (non-zero for anticommuting fields)",
   (Cc).transpose() == -Cc and (Cc * g5).transpose() == -(Cc * g5))
sp1 = [spectrum(identity_matrix(Qb, 4), mu) for mu in (Qb(1), Qb(I))]
sp5 = [spectrum(g5, mu) for mu in (Qb(1), Qb(I))]
print("  m = 3, |mu| = 1:  psi^T C psi -> |E| = %s;  psi^T C g5 psi -> |E| = %s"
      % ([RR(e) for e in sp1[0]], [RR(e) for e in sp5[0]]))
ok("psi^T C psi splits a Dirac level into m +- mu (pseudo-Dirac), for either phase of mu",
   all(s == [2, 4] for s in sp1))
ok("psi^T C gamma5 psi (DT's C5, #8b) keeps it EXACTLY Dirac: |E| = sqrt(m^2 + mu^2) twice, any phase",
   all(len(s) == 1 and s[0] ** 2 == 10 for s in sp5))

# one partner level with Yukawa mixing: Weyl basis (nu'_L, nu'_R^c, N'_L, N'_R^c), 300-bit arithmetic
R = RealField(300)
mnu = R(0.05e-9)
worst5, ratio1 = R(0), []
for mlev in [R(2900), R(1e4)]:
    for MR in [R(1e3), R(1e4), R(1e6), R(7.2e6)]:
        mD = sqrt(mnu * MR)
        for (sa, sb, tag) in [(-1, 1, "g5"), (1, 1, "1")]:
            A = matrix(R, [[0, mlev, 0, mD], [mlev, 0, mD, 0], [0, mD, sa * MR, mlev], [mD, 0, mlev, sb * MR]])
            ev = sorted([abs(z) for z, _ in A.charpoly().roots(R)], key=lambda x: abs(x - mlev))
            d = abs(ev[0] - ev[1])
            if tag == "g5":
                worst5 = max(worst5, d)
            else:
                ratio1.append(d / mnu)
print("  with Yukawa mixing (m_D^2 = m_nu M_R, m_nu = 0.05 eV; M_R = 1e3-7.2e6 GeV; level 2.9-10 TeV):")
print("    DT's bilinear: largest nu' splitting %.1e GeV;  psi^T C psi instead: delta/m_nu = %.3f-%.3f"
      % (float(worst5), float(min(ratio1)), float(max(ratio1))))
ok("comparison model, Yukawa in BOTH chiral channels (not DT-YM's, see [D7]): exactly Dirac (< 1e-60 GeV)", worst5 < R(1e-60))
ok("even psi^T C psi would give only delta = 2 m_nu ~ 0.1 eV, 1e7 short of 400 keV",
   all(abs(x - 2) < 1e-6 for x in ratio1))
print("  coloured partners are stable too (partner_stability [C]): strongly interacting relics, a further")
print("  problem. Q20 is required anyway (asymptotic freedom, DT-YM).")

# ---------------------------------------------------------------------------
print("\n[D5] What DT allows, each with a premise DT does not supply")
mN1, s2t = 7.0, 1e-10             # keV, sin^2 2theta at the X-ray limit (indicative)
GamN = 2 * (s2t / 4) * GF ** 2 * (mN1 * 1e-6) ** 5 / (192 * PI ** 3)      # N -> 3 nu, Majorana, |U|^2 = sin^2 2theta / 4
tauN = GeV_s / GamN
ok("a third singlet N1 (7 keV, sin^2 2theta = 1e-10) lives %.0e s (three neutrinos) >> age (%.1e s)" % (tauN, t_U), tauN > 100 * t_U)
O_DW = 0.1 * (s2t / 3e-9) * (mN1 / 3.0) ** 1.8
ok("Dodelson-Widrow production at the X-ray limit gives Omega h^2 = %.3f < 0.12: underproduced x%.0f"
   % (O_DW, 0.12 / O_DW), O_DW < 0.12 / 5)
Y_B = 8.7e-11
L6 = 1e6 * (51.0 / 28.0) * Y_B
ok("#13 leaves |L| = 51/28 |B|: L6 = 1e6 n_L/s = %.1e, far below the L6 ~ 1-10 Shi-Fuller needs" % L6, L6 < 1e-3)
dm21, dm31 = 7.42e-5, 2.515e-3
m_light = (s2t / 4) * mN1 * 1e3   # eV
Sm = math.sqrt(dm21) + math.sqrt(dm31)
ok("if N1 is the dark matter, the lightest active neutrino gets <= %.0e eV: Sum m_nu = %.4f eV (normal order)"
   % (m_light, Sm), m_light < 1e-5 and 0.058 < Sm < 0.060)
Mpbh = 1e14                        # kg = 1e17 g
tau_pbh = 5120 * PI * G_N ** 2 * Mpbh ** 3 / (hbar_Js * c_ms ** 4)
ok("a 1e17 g black hole outlives the universe (photon-only Hawking time %.0e s; still >> t_U with x1e-2 for"
   " all SM species; DT emission is Hawking's, BHE)" % tau_pbh, tau_pbh * 1e-2 > 1e3 * t_U)
print("  PBH window ~1e17-1e22 g is open in DT exactly as in GR; formation needs a premise.")
print("  A QCD axion would be an added 4D field (#11: no Wilson-line axion in DT).")

# ---------------------------------------------------------------------------
print("\n[D7] The partner doublet mixed with its singlet by the Higgs value: how large can its Majorana splitting be?")
exec(r"""
import mpmath as mpm
mpm.mp.dps = 60
def doublet_split(mu, m=mpm.mpf(2900), mnu=mpm.mpf('0.05e-9')):
    # basis (nu'_L, nu'_R^c, N'_L, N'_R^c), GeV; Yukawa entry d only between nu'_L and N'_R (DT-YM), d^2 = m_nu mu
    d = mpm.sqrt(mnu * mu)
    LL = mu                                               # bulk bilinear: (mu, -mu), diagonal in level
    M = mpm.matrix([[0, m, 0, d], [m, 0, 0, 0], [0, 0, LL, m], [d, 0, m, -mu]])
    E, V = mpm.eigsy(M)
    st = sorted(((V[0, i] ** 2 + V[1, i] ** 2), abs(E[i])) for i in range(4))
    return float(abs(st[3][1] - st[2][1]) * mpm.mpf(10) ** 6)          # keV
spl = [(e10, doublet_split(mpm.mpf(10) ** (mpm.mpf(e10) / 4))) for e10 in range(-12, 61)]
worst = max(spl, key=lambda t: t[1])
# two singlets whose contributions to the light mass (GeV) cancel: m = 3000, Majorana masses 1200 and -12000
def two_singlets():
    m, a, b, d, e = [mpm.mpf(x) for x in ('3000', '1200', '-12000', '25', '5e-11')]
    f = mpm.sqrt((e + b) * (e - d ** 2 / (e + a)))
    light = min(abs(x) for x in mpm.eigsy(mpm.matrix([[0, d, f], [d, -a, 0], [f, 0, -b]]), eigvals_only=True))
    M = mpm.matrix([[0, m, 0, d, 0, f], [m, 0, 0, 0, 0, 0], [0, 0, a, m, 0, 0], [d, 0, m, -a, 0, 0],
                    [0, 0, 0, 0, b, m], [f, 0, 0, 0, m, -b]])
    E, V = mpm.eigsy(M)
    st = sorted((V[0, i] ** 2 + V[1, i] ** 2, abs(E[i])) for i in range(6))
    return float(light * 10 ** 9), float(abs(st[5][1] - st[4][1]) * 10 ** 6), float(d ** 2 / a / e)
lt, sp2, canc = two_singlets()
""", globals())
print("  one singlet, Majorana mass 1 MeV to 1e15 GeV: largest splitting %.2e keV at 10^%.2f GeV"
      % (worst[1], worst[0] / 4.0))
ok("one singlet: the splitting never exceeds the light mass, 0.05 eV, against the ~400 keV needed", worst[1] < 5.1e-5)
print("  two singlets: light mass %.3f eV, doublet splitting %.0f keV, cancellation in the light mass 1 in %.0e" % (lt, sp2, canc))
ok("control: two singlets that cancel in the light mass to 1 part in 1e10 can exceed the threshold", abs(lt - 0.05) < 1e-6
   and sp2 > 1000 and canc > 1e10)

print("\nAll checks passed.")
