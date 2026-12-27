#!/usr/bin/env sage
# cp16_weyl_curvature - classic problem 16: Penrose's Weyl curvature hypothesis
#
# Source (primary): cp3_arrow_of_time (the sign of dS = dtau is DT's one T-odd input; the low-entropy
#   start is needed and not supplied); cp10_cosmological_constant ([V2] alpha R^p has de Sitter of
#   ANY curvature iff p = n/2; [V3] Lambda != 0 required); weyl_ghilencea_comparison (Williams'
#   Eqs 39/67 = Weyl's R~^2 + F^2, no C^2 term; natural gauge = Einstein + Lambda + Proca);
#   gr_on_4d_surface (selected case: g_a4 = 0, g44 = -1, metric independent of x4); DT-BHE
#   (S = A/4 per ell); cp15 (Page curve, late physics).
# Context (standard, cited): Penrose 1979, 1989 (Weyl curvature hypothesis, 10^(10^123));
#   Egan & Lineweaver 2010 (entropy budget, SMBHs ~3e104 k_B); Goode & Wainwright 1985, Tod 2003
#   (isotropic singularities); Stelle 1977 (C^2 gravity ghost); Planck 2018 (T_CMB, n_gamma).
#
# Inputs:
#   context        - the above; the observed universe (~1e80 baryons, T_CMB = 2.7255 K).
#   identification - DT's gravitational action is Weyl's R~^2 + F^2 (Eqs 39/67); u4 = 0 selected
#                    case (GR-SM): a DT cosmology is FRW x mass axis.
#   ansatz         - none beyond the selected case.
#   premise        - [W3] the hypothesis applied to DT's 5D Weyl tensor (a reading, stated as such);
#                    [W4] a C^2 term, if added.
#
# Results:
#   [W1] The target: S_CMB ~ 5e89 now, S_max (all ~1e80 baryons in one hole) ~ 7e122; the initial
#        state sits at 1e-33 of the maximum, a phase-space fraction ~10^(-3e122) (Penrose).
#   [W2] Flat FRW is conformally flat (4D Weyl = 0 for every a(t)); Schwarzschild has
#        C^2 = 48 M^2/r^6. A solar mass as a hole has 1e19 x the entropy of the same mass as gas:
#        gravitational entropy grows as Weyl curvature concentrates.
#   [W3] On DT's 5D geometry (FRW x mass axis, g44 = -1) the Weyl tensor is NOT zero: its
#        components are proportional to a a'' - a'^2 = a^2 dH/dt (the 4D traceless Ricci,
#        rho + p). So the hypothesis stated in 5D holds iff dH/dt = 0: a de Sitter (vacuum) start,
#        the family DT's R~^2 admits at any curvature (cp10 [V2]); radiation and matter FRW
#        (a ~ t^p) fail it.
#   [W4] DT's action does not supply the hypothesis: R~^2 + F^2 (natural gauge: Einstein + Lambda +
#        Proca) has both conformally flat and Weyl-curved solutions. A C^2 term has Weyl weight
#        n - 4: allowed in 4D (an added premise, with Stelle's ghost), forbidden as a polynomial in
#        DT's 5D parent.
#   [W5] DT's arrow (cp3) orients it: the low-Weyl, low-entropy end is the past for every observer;
#        the hypothesis is the boundary condition cp3 found missing, now sharpened to rho + p = 0.

from sage.all import *
import math


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp16_weyl_curvature.sage  (classic problem 16)")
print("=" * 70)

m_P = 2.176e-8          # kg
m_p = 1.6726e-27        # kg
M_sun = 1.989e30        # kg

# ---------------------------------------------------------------------------
print("\n[W1] The target: how special the beginning was")
n_gam = 410.7                                  # cm^-3 at T_CMB = 2.7255 K
s_gam = (2 * math.pi**4 / (45 * 1.2020569)) * n_gam   # s = (2 pi^4/45 zeta3) n = 3.60 n
R_obs = 4.40e28                                # cm, comoving radius of the observable universe
S_cmb = s_gam * (4 / 3) * math.pi * R_obs**3
N_b = 1e80
S_max = 4 * math.pi * (N_b * m_p / m_P)**2
print("  S_CMB = %.2e k_B, S_max (1e80 baryons in one hole) = %.2e k_B, ratio %.1e" % (S_cmb, S_max, S_cmb / S_max))
ok("photon entropy now ~5e89 k_B", 4e89 < S_cmb < 6e89)
ok("maximum (one hole of all the baryons) ~7e122 k_B (Penrose's 10^123)", 5e122 < S_max < 1e123)
ok("the start sits below 1e-33 of the maximum entropy", S_cmb / S_max < 1e-33)
print("  phase-space fraction ~ exp(-S_max) = 10^(-%.1e)  (Penrose: 10^(-10^123))" % (S_max / math.log(10)))

# ---------------------------------------------------------------------------
print("\n[W2] Weyl curvature: zero for FRW, large for black holes")
M4 = Manifold(4, 'M4', structure='Lorentzian')
X4 = M4.chart(r't x y z')
t, x, y, z = X4[:]
a = function('a')(t)
g4 = M4.metric('g4')
g4[0, 0] = 1
g4[1, 1] = -a**2
g4[2, 2] = -a**2
g4[3, 3] = -a**2
W4 = g4.weyl()
ok("flat FRW: every component of the 4D Weyl tensor vanishes, for any a(t)",
   all(W4[i, j, k, l].expr().simplify_full() == 0 for i in range(4) for j in range(4) for k in range(4) for l in range(4)))

S4 = Manifold(4, 'S4', structure='Lorentzian')
Xs = S4.chart(r't r th:\theta ph:\phi')
ts, r, th, ph = Xs[:]
Mb = var('Mb', domain='positive')
gs = S4.metric('gs')
gs[0, 0] = 1 - 2 * Mb / r
gs[1, 1] = -1 / (1 - 2 * Mb / r)
gs[2, 2] = -r**2
gs[3, 3] = -r**2 * sin(th)**2
Cs = gs.weyl()
Cd = Cs.down(gs)
Cu = Cs.up(gs)
C2 = sum(Cd[i, j, k, l].expr() * Cu[i, j, k, l].expr()
         for i in range(4) for j in range(4) for k in range(4) for l in range(4)).simplify_full()
print("  Schwarzschild: C_abcd C^abcd =", C2)
ok("Schwarzschild: C^2 = 48 M^2/r^6 (all its curvature is Weyl)", bool((C2 - 48 * Mb**2 / r**6).simplify_full() == 0))
S_gas = 20 * M_sun / m_p                      # ~20 k_B per baryon (solar interior, generous)
S_hole = 4 * math.pi * (M_sun / m_P)**2
print("  one solar mass: as gas ~%.1e k_B, as a hole %.2e k_B" % (S_gas, S_hole))
ok("collapsing a solar mass into a hole raises its entropy by > 1e18", S_hole / S_gas > 1e18)

# ---------------------------------------------------------------------------
print("\n[W3] On DT's 5D geometry: FRW x mass axis (selected case, g44 = -1)")
M5 = Manifold(5, 'M5', structure='Lorentzian')
X5 = M5.chart(r't x y z x4')
t5, x5, y5, z5, x45 = X5[:]
b = function('b')(t5)
g5 = M5.metric('g5')
g5[0, 0] = 1
g5[1, 1] = -b**2
g5[2, 2] = -b**2
g5[3, 3] = -b**2
g5[4, 4] = -1
W5 = g5.weyl().down(g5)
comps = [W5[i, j, k, l].expr().simplify_full()
         for i in range(5) for j in range(5) for k in range(5) for l in range(5)]
nonzero = [c for c in comps if c != 0]
key = b * diff(b, t5, 2) - diff(b, t5)**2
ratios = set((c / key).simplify_full() for c in nonzero)
print("  %d nonzero components; each / (b b'' - b'^2) is one of" % len(nonzero), sorted(str(q) for q in ratios))
ok("5D Weyl of FRW x axis is NOT zero for general b(t)", len(nonzero) > 0)
ok("every nonzero component is (b b'' - b'^2) x a factor free of derivatives of b",
   all(not q.has(diff(b, t5)) and not q.has(diff(b, t5, 2)) for q in ratios))
H = var('H')
Fb = function('b')
for name, sol in [("de Sitter e^(Ht)", exp(H * t5)), ("radiation t^(1/2)", sqrt(t5)), ("matter t^(2/3)", t5**(QQ(2) / 3))]:
    kv = key.substitute_function(Fb, sol.function(t5)).simplify_full()
    print("  %-18s: b b'' - b'^2 = %s" % (name, kv))
ok("de Sitter b = e^(Ht): b b'' - b'^2 = 0, so the 5D Weyl tensor vanishes",
   bool(key.substitute_function(Fb, exp(H * t5).function(t5)).simplify_full() == 0))
p = var('p')
kp = (key.substitute_function(Fb, (t5**p).function(t5)) / t5**(2 * p - 2)).simplify_full()
print("  power law b = t^p: (b b'' - b'^2)/t^(2p-2) =", kp)
ok("power-law FRW (radiation p = 1/2, matter p = 2/3) has b b'' - b'^2 = -p t^(2p-2) != 0",
   bool(kp == -p))
# 4D traceless Ricci of FRW is the same combination: rho + p ~ -dH/dt
Ric4 = g4.ricci()
trR = g4.ricci_scalar().expr()
TL00 = (Ric4[0, 0].expr() - trR * g4[0, 0].expr() / 4).simplify_full()
key4 = a * diff(a, t, 2) - diff(a, t)**2
print("  4D traceless Ricci (00) =", TL00)
ok("the 4D traceless Ricci (rho + p) of FRW is the same combination: (00) = -(3/2)(a a'' - a'^2)/a^2",
   bool((TL00 + (QQ(3) / 2) * key4 / a**2).simplify_full() == 0))
ok("so the hypothesis on DT's 5D Weyl tensor holds iff dH/dt = 0 (rho + p = 0: de Sitter start)",
   bool((diff(diff(a, t) / a, t) - key4 / a**2).simplify_full() == 0))

# ---------------------------------------------------------------------------
print("\n[W4] DT's action does not supply it; the C^2 term and Weyl weights")
n = var('n')
w_C2 = n - 4                # sqrt|g| ~ Omega^n, C_abcd C^abcd ~ Omega^-4 (C^a_bcd invariant)
w_R = n - 2 * (n / 2)       # sqrt|g| R~^(n/2): R~ ~ Omega^-2
print("  Weyl weight of sqrt|g| C^2 = n - 4; of sqrt|g| R~^(n/2) = %s" % w_R)
ok("sqrt|g| C^2 is Weyl-invariant only in n = 4", solve(w_C2 == 0, n) == [n == 4])
ok("sqrt|g| R~^(n/2) is Weyl-invariant in every n (cp10 [V2])", w_R == 0)
ok("in DT's 5D parent a polynomial C^2 term has weight 1: forbidden; (C^2)^(5/4) would be needed",
   w_C2.subs(n=5) == 1 and (n - 4 * QQ(5) / 4).subs(n=5) == 0)
print("  Williams' Eqs 39/67 contain R~^2 + F^2 and no C^2 (weyl_ghilencea_comparison); in the natural")
print("  gauge they are Einstein + Lambda + Proca, which admit FRW (C = 0) and Schwarzschild-de Sitter")
print("  (C != 0) alike: the action selects neither, so the hypothesis remains a boundary condition.")
# Schwarzschild-de Sitter solves Einstein + Lambda: check R_ab = Lambda g_ab
L = var('L')
SdS = Manifold(4, 'SdS', structure='Lorentzian')
Xd = SdS.chart(r't r th:\theta ph:\phi')
td, rd, thd, phd = Xd[:]
gd = SdS.metric('gd')
f = 1 - 2 * Mb / rd - L * rd**2 / 3
gd[0, 0] = f
gd[1, 1] = -1 / f
gd[2, 2] = -rd**2
gd[3, 3] = -rd**2 * sin(thd)**2
Rd = gd.ricci()
ok("Schwarzschild-de Sitter (C != 0) solves the vacuum equations R_ab = -Lambda g_ab (signature (+,-,-,-), Sage's Ricci)",
   all(bool((Rd[i, j].expr() + L * gd[i, j].expr()).simplify_full() == 0) for i in range(4) for j in range(4)))

# ---------------------------------------------------------------------------
print("\n[W5] DT's arrow orients the hypothesis")
print("  cp3: the sign of dS = dtau is DT's one T-odd input and is the same for every observer;")
print("  the Kac ring showed the low-entropy start is needed and not supplied. The hypothesis supplies")
print("  it as C = 0 at the past end; [W3] sharpens it on DT's geometry to rho + p = 0 there.")
S_seq = [S_cmb, 3.1e104, S_max]      # start (CMB order), now (SMBHs, Egan-Lineweaver), maximum
ok("entropy ordered start < now (SMBH-dominated, ~3e104) < maximum: the arrow points from low to high Weyl",
   S_seq[0] < S_seq[1] < S_seq[2])

print("\n" + "=" * 70)
print("SUMMARY: DT does not derive the Weyl curvature hypothesis: its action (R~^2 + F^2) allows")
print("conformally flat and Weyl-curved solutions alike, and the C^2 term that could suppress Weyl")
print("curvature is an added premise in 4D and forbidden as a polynomial in 5D. Stated on DT's 5D")
print("geometry the hypothesis is sharper: C_5 = 0 on FRW x axis iff dH/dt = 0, a de Sitter")
print("(vacuum) beginning, the family DT's R~^2 admits at any curvature.")
print("=" * 70)
