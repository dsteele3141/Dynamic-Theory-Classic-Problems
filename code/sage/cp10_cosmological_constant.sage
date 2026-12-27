#!/usr/bin/env sage
# cp10_cosmological_constant - classic problem 10: the cosmological constant problem
#
# Source (primary): weyl_lambda_reading.sage (on Weyl's procedure, which the Report invokes for
#   Eqs 39/67, lambda is a constant, the natural gauge is R~ = -lambda and |Lambda| = lambda/4 != 0);
#   weyl_ghilencea_comparison.sage (Eq 39 = gauge-fixed Weyl R~^2 gravity); t44_normal_equation.sage
#   (T_44 = Lambda/kappa - T/2, the multiplier reaction); gr_on_4d_surface.sage (u4 = 0 gives the
#   full 4D Einstein equations); bulk_mode_cancellation.sage (Q20: the opposite hand cancels the
#   partner continuum mode by mode, vacuum energy included).
# Context (standard): Weinberg 1989 (RMP 61, 1) on the problem; Planck 2018 VI (A&A 641, A6)
#   for H0 and Omega_Lambda; PDG for m_H, v, m_t; f(R) gravity and its scalaron (Sotiriou &
#   Faraoni 2010, RMP 82, 451); pure R^2 gravity = GR + Lambda + a massless scalar (Alvarez-Gaume
#   et al. 2016, Fortschr. Phys. 64, 176); Weyl quadratic gravity (Ghilencea 2019, JHEP 03, 049);
#   unimodular gravity (Weinberg 1989, sec. VII).
#
# Inputs:
#   context        - the observed Lambda (Planck 2018); SM vacuum energies; one-loop
#                    Coleman-Weinberg vacuum energy.
#   identification - DT's gravitational action is Weyl's R~^2 (Eq 39), linearised in the natural
#                    gauge R~ = -lambda (weyl_lambda_reading).
#   ansatz         - Q20 truncation (DT-YM): the opposite hand cancels the partner continuum.
#
# Results:
#   [V1] The size of the problem: rho_Lambda = (2.24 meV)^4; reduced-Planck^4 / rho_Lambda = 1.4e120,
#        electroweak vacuum (m_H^2 v^2 / 8) / rho_Lambda = 4.7e54, top-quark loop 6.7e53, one DT
#        partner at 2.9 TeV 1.8e58.
#   [V2] Weyl's weight selects the vacuum: f(R) = alpha R^p has de Sitter solutions of ANY
#        curvature iff p = n/2 (R^2 in 4D, R^(5/2) in 5D), checked on the explicit de Sitter metric;
#        the same p = n/2 is the weight that makes sqrt|g| R^p Weyl-invariant.
#   [V3] Lambda and G from one scale: expanding alpha R^2 about R0 gives (Mbar^2/2)(R - 2 Lambda) with
#        Mbar^2 = 4 alpha R0, Lambda = R0/4 (= lambda/4); f'(0) = 0, so with R0 = 0 there is no Planck
#        mass: Lambda != 0 is required for gravity. |Lambda|/Mbar^2 = 1/(16 |alpha|), so the observed
#        Lambda needs |alpha| = 8.7e118: the problem becomes the size of one dimensionless coupling.
#        Scalaron mass (f' - R0 f'')/(3 f'') = 0 for R^2 (calibrated on Starobinsky: = M^2). 5D
#        parent R^(5/2): same structure, Lambda = 3 R0/10.
#   [V4] No bare vacuum term in the gravitational action: sqrt|g| rho has Weyl weight n != 0, so a
#        vacuum energy can enter only through alpha (or phi^n); a loop-size shift delta alpha moves
#        Lambda by delta alpha / alpha ~ 7e-120 (relative): the gravity sector is stable.
#   [V5] The matter sector is not: the SM (which DT recovers, masses from the Higgs) still
#        contributes rho_EW ~ 4.7e54 rho_Lambda, and DT's restriction does not make gravity
#        trace-free (u4 = 0 gives the full Einstein equations; T_44 = Lambda/kappa - T/2 only absorbs
#        the vacuum: T_44 -> Lambda/kappa - 2 rho_v), so unlike unimodular gravity the vacuum
#        gravitates. The tuning of 1 part in ~1e55 remains, as in the SM.
#   [V6] Partners: under Q20 the opposite hand's commuting copies cancel each partner level's
#        Coleman-Weinberg vacuum energy exactly (any masses, any cutoff); without Q20 the first
#        partner alone would add 1.8e58 rho_Lambda. Conditional on the ansatz, DT's new sector does
#        not worsen the problem.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).simplify_full() == 0)


def ricci_scalar(g, X):
    """Ricci scalar of a metric matrix g in coordinates X (convention R^a_bcd = d_c Gamma^a_bd - ...)."""
    n = len(X)
    gi = g.inverse()
    Gam = [[[sum(gi[a, d] * (diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d]))
                 for d in range(n)) / 2 for c in range(n)] for b in range(n)] for a in range(n)]
    def Ric(b, d):
        return sum(diff(Gam[a][b][d], X[a]) - diff(Gam[a][b][a], X[d])
                   + sum(Gam[a][a][e] * Gam[e][b][d] - Gam[a][d][e] * Gam[e][b][a] for e in range(n))
                   for a in range(n))
    Rm = matrix(SR, n, n, lambda b, d: Ric(b, d))
    return (gi * Rm).trace().simplify_full(), Rm


print("=" * 70)
print("cp10_cosmological_constant.sage  (classic problem 10)")
print("=" * 70)

# ---------------------------------------------------------------------------
print("\n[V1] The size of the problem")
hbar_GeVs = 6.582119569e-25
hbarc_GeVm = 1.973269804e-16
G_SI, hbar_SI, c_SI = 6.67430e-11, 1.054571817e-34, 299792458.0
GeV_J = 1.602176634e-10
M_Pl = sqrt(hbar_SI * c_SI / G_SI) * c_SI ** 2 / GeV_J          # GeV
Mbar = M_Pl / sqrt(8 * pi.n())
H0 = 67.36e3 / 3.0856775814913673e22 * hbar_GeVs                # GeV
OmL = 0.6847
rho_crit = 3 * H0 ** 2 * Mbar ** 2
rho_L = OmL * rho_crit
print("  M_Pl = %.5e GeV, Mbar = %.5e GeV, H0 = %.4e GeV" % (M_Pl, Mbar, H0))
print("  rho_crit = %.4e GeV^4, rho_Lambda = %.4e GeV^4 = (%.3f meV)^4" % (rho_crit, rho_L, rho_L ** 0.25 * 1e12))
ok("rho_Lambda = (2.24 meV)^4 (Planck 2018: H0 = 67.36, Omega_Lambda = 0.6847)", abs(rho_L ** 0.25 * 1e12 - 2.24) < 0.01)
mH, v, mt, m1 = 125.25, 246.22, 172.69, 2900.0
V_EW = mH ** 2 * v ** 2 / 8                                     # depth of the Higgs potential
rho_top = 12 * mt ** 4 / (64 * pi.n() ** 2)                     # Dirac x colour, loop size
rho_partner = 4 * m1 ** 4 / (64 * pi.n() ** 2)                  # one Dirac partner, loop size
r_Pl, r_EW, r_t, r_p = Mbar ** 4 / rho_L, V_EW / rho_L, rho_top / rho_L, rho_partner / rho_L
print("  ratios to rho_Lambda: Mbar^4 %.2e, EW %.2e, top loop %.2e, DT partner (2.9 TeV) %.2e" % (r_Pl, r_EW, r_t, r_p))
ok("Mbar^4/rho_Lambda = 1.4e120", abs(r_Pl / 1.4e120 - 1) < 0.02)
ok("electroweak vacuum m_H^2 v^2/8 = 4.7e54 rho_Lambda", abs(r_EW / 4.7e54 - 1) < 0.02)
ok("top-quark loop 12 m_t^4/64pi^2 = 6.7e53 rho_Lambda", abs(r_t / 6.7e53 - 1) < 0.02)
ok("one DT partner (Dirac, 2.9 TeV), 4 m^4/64pi^2 = 1.8e58 rho_Lambda", abs(r_p / 1.8e58 - 1) < 0.02)

# ---------------------------------------------------------------------------
print("\n[V2] Weyl's weight selects a vacuum of arbitrary curvature")
H, p, alpha = var("H p alpha")
assume(H > 0)
for n in (4, 5):
    X = list(var(" ".join("x%d" % i for i in range(n))))
    g = diagonal_matrix(SR, [1] + [-exp(2 * H * X[0])] * (n - 1))
    R, Rm = ricci_scalar(g, X)
    print("  dS_%d: R = %s" % (n, R))
    ok("dS_%d is an Einstein space: R_ab = (R/n) g_ab, |R| = n(n-1) H^2" % n,
       all(zero(Rm[i, j] - R / n * g[i, j]) for i in range(n) for j in range(n)) and zero(R ** 2 - (n * (n - 1) * H ** 2) ** 2))
    # f(R) field equations on a constant-R Einstein space: E_ab = f'(R) R_ab - f/2 g_ab
    RR = var("RR")
    fR = alpha * RR ** p
    E00 = (diff(fR, RR) * RR / n - fR / 2).subs(RR == R)            # coefficient of g_ab
    sol = solve(E00 / (alpha * R ** p) == 0, p)
    print("  f = alpha R^p on dS_%d: E_ab = 0 for all H iff %s" % (n, sol))
    ok("dS of ANY curvature solves alpha R^p in %dD iff p = n/2 = %s" % (n, QQ(n) / 2),
       len(sol) == 1 and sol[0].rhs() == QQ(n) / 2)
    # Weyl weight: constant rescaling g -> W^2 g gives R -> R/W^2, sqrt|g| -> W^n sqrt|g|
    W = var("W"); assume(W > 0)
    R_W, _ = ricci_scalar(W ** 2 * g, X)
    ok("%dD: R -> R/W^2, so sqrt|g| R^p has weight n - 2p: invariant iff p = n/2 (the same p)" % n,
       zero(R_W - R / W ** 2) and solve(n - 2 * p == 0, p)[0].rhs() == QQ(n) / 2)

# ---------------------------------------------------------------------------
print("\n[V3] Lambda and G from one scale")
R, R0, Mb2, Lam = var("R R0 Mb2 Lam")
assume(R0 > 0)
f2 = alpha * R ** 2
lin = (f2.subs(R == R0) + diff(f2, R).subs(R == R0) * (R - R0)).expand()
sol = solve([(Mb2 / 2 - lin.coefficient(R, 1)), (-Mb2 * Lam - lin.coefficient(R, 0))], [Mb2, Lam], solution_dict=True)[0]
print("  alpha R^2 about R0: %s = (Mbar^2/2)(R - 2 Lambda) with %s" % (lin, sol))
ok("Mbar^2 = 4 alpha R0, Lambda = R0/4 (= lambda/4 with R0 = lambda)",
   zero(sol[Mb2] - 4 * alpha * R0) and zero(sol[Lam] - R0 / 4))
ok("GR de Sitter check: R = 4 Lambda reproduces R0", zero(4 * sol[Lam] - R0))
ok("f'(0) = 0: at R0 = 0 the Planck mass vanishes, so Lambda != 0 is required for gravity",
   zero(diff(f2, R).subs(R == 0)) and zero(sol[Mb2].subs(R0 == 0)))
ratio = (sol[Lam] / sol[Mb2]).simplify_full()
ok("Lambda / Mbar^2 = 1/(16 alpha): independent of R0", zero(ratio - 1 / (16 * alpha)))
LoverM2 = rho_L / Mbar ** 4                                      # Lambda/Mbar^2 = rho_L/Mbar^4
alpha_obs = 1 / (16 * LoverM2)
print("  observed Lambda/Mbar^2 = %.3e  =>  |alpha| = %.3e" % (LoverM2, alpha_obs))
ok("the observed Lambda needs |alpha| = 8.7e118 (one dimensionless coupling)", abs(alpha_obs / 8.7e118 - 1) < 0.02)
# scalaron: m^2 = (f' - R0 f'')/(3 f'')
Ms = var("Ms"); assume(Ms > 0)
def scalaron(f):
    return ((diff(f, R) - R * diff(f, R, 2)) / (3 * diff(f, R, 2))).subs(R == R0).simplify_full()
ok("calibration: Starobinsky R + R^2/(6M^2) has scalaron mass^2 = M^2", zero(scalaron(R + R ** 2 / (6 * Ms ** 2)) - Ms ** 2))
ok("pure alpha R^2: scalaron massless (Alvarez-Gaume et al.; eaten by the Weyl vector in Weyl gravity)",
   zero(scalaron(f2)))
# 5D parent alpha R^(5/2): Einstein form c (R - 2 Lambda5) with 5D de Sitter R = 2 n Lambda/(n - 2)
f5 = alpha * R ** (QQ(5) / 2)
lin5 = (f5.subs(R == R0) + diff(f5, R).subs(R == R0) * (R - R0)).expand()
c5 = lin5.coefficient(R, 1)
L5 = (-lin5.coefficient(R, 0) / (2 * c5)).simplify_full()
ok("5D parent R^(5/2): Lambda5 = 3 R0/10, consistent with 5D de Sitter R = (10/3) Lambda5",
   zero(L5 - 3 * R0 / 10) and zero(2 * 5 * L5 / 3 - R0))

# ---------------------------------------------------------------------------
print("\n[V4] No bare vacuum term; the gravity sector is stable")
rv0, ph = var("rho0 phi")
gW = diagonal_matrix(SR, [1, -1, -1, -1])
sq = sqrt(abs((W ** 2 * gW).det()))                               # sqrt|g| after g -> W^2 g
ok("4D: sqrt|g| -> W^4 sqrt|g|; sqrt|g| R^2 and sqrt|g| phi^4 (phi -> phi/W) are invariant",
   zero(sq - W ** 4) and zero(sq * (R / W ** 2) ** 2 - R ** 2) and zero(sq * (ph / W) ** 4 - ph ** 4))
ok("... but a bare vacuum term sqrt|g| rho0 is not (weight 4): it cannot appear in the Weyl action",
   not zero(sq * rv0 - rv0))
da = var("da")
rel = (diff(1 / (16 * alpha), alpha) * da / (1 / (16 * alpha))).simplify_full()
ok("delta(Lambda/Mbar^2)/(Lambda/Mbar^2) = -delta alpha/alpha", zero(rel + da / alpha))
shift = 100 / (16 * pi.n() ** 2) / alpha_obs
print("  a loop-size shift delta alpha = 100/(16 pi^2) moves Lambda by %.1e (relative)" % shift)
ok("loop-size delta alpha moves Lambda by ~7e-120 relative", abs(shift / 7.2e-120 - 1) < 0.05)

# ---------------------------------------------------------------------------
print("\n[V5] The matter sector is not: DT's restriction is not unimodular")
rv, kap, Lb = var("rho_v kappa Lambda_b")
g4 = diagonal_matrix(SR, [1, -1, -1, -1])
Tvac = rv * g4
T = (g4.inverse() * Tvac).trace()
ok("vacuum T_ab = rho_v g_ab has trace 4 rho_v", zero(T - 4 * rv))
T44 = Lb / kap - T / 2                                            # t44_normal_equation [B]
ok("44 equation: T_44 = Lambda/kappa - 2 rho_v (the multiplier absorbs it, no condition on Lambda)",
   zero(T44 - (Lb / kap - 2 * rv)))
tracefree = Tvac - T / 4 * g4
ok("unimodular gravity would drop it (trace-free part of rho_v g_ab = 0) ...", tracefree == 0)
# full Einstein (gr_on_4d_surface): G_ab = kappa T_ab - Lambda_b g_ab => effective Lambda
Leff = Lb - kap * rv
ok("... but u4 = 0 gives the FULL Einstein equations: Lambda_eff = Lambda_b - kappa rho_v (vacuum gravitates)",
   zero((kap * Tvac - Lb * g4) + Leff * g4))
ok("so the electroweak vacuum must be cancelled to 1 part in ~5e54, as in the SM", r_EW > 1e54)

# ---------------------------------------------------------------------------
print("\n[V6] Partners: Q20 cancels their vacuum energy exactly")
mu = var("mu"); assume(mu > 0)
def cw(m, N, sgn):                                                # sgn = -1 fermion, +1 boson
    return sgn * N * m ** 4 / (64 * pi ** 2) * (log(m ** 2 / mu ** 2) - QQ(3) / 2)
ms = var("m1 m2 m3"); [assume(x > 0) for x in ms]
tower = sum(cw(m, 4, -1) + cw(m, 4, +1) for m in ms)
ok("each partner level: fermion + opposite-hand commuting copy (same mass, same count) = 0, any m, any mu",
   zero(tower))
ok("without Q20 the first partner alone adds ~1.8e58 rho_Lambda (V1)", r_p > 1e58)

print("\nAll checks passed.")
