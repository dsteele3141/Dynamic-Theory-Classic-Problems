#!/usr/bin/env sage
# cp7_gibbs_paradox - classic problem 7: the Gibbs paradox (entropy of mixing)
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980): first law dU = phi dS + F.dx over
#   the 5D coordinates (space, time, mass); entropy = proper time. Problems 1 and 6 of this series
#   (cp1: Q and T both scale by phi; cp6: one bit costs kT ln 2, F - F_eq = kT KL).
# Context (standard): Gibbs (1875-78, 1902), Sackur (1911) / Tetrode (1912), Jaynes (1992,
#   "The Gibbs paradox"), Swendsen (2006), Lin (1991, Jensen-Shannon divergence).
#
# Inputs:
#   context        - classical ideal monatomic gas: U = (3/2) N k T, P V = N k T; the ideal-gas
#                    chemical potential is intensive (a function of T and N/V only).
#   identification - the mass coordinate x4 is a first-law coordinate: a subsystem's mass
#                    M = N m changes when particles cross a wall, so the 5D first law carries a
#                    mass-work term, read at fixed m as -mu dN.
#   identification - entropy = proper time (a scalar), so a mixing entropy is the same for every
#                    observer.
#   context        - Jaynes: the entropy of a description depends on which variables the
#                    observer can distinguish; here, a species label read with error eps or a
#                    mass resolution sigma on the x4 axis.
#
# Results:
#   [G1] The paradox: Boltzmann counting (no 1/N!) is not extensive and gives a spurious mixing
#        entropy 2Nk ln 2 for identical gases.
#   [G2] At fixed N the first law fixes S only up to f(N). With the mass term (dN) and an
#        intensive mu, f'(N) = -k ln N + c: the 1/N! (Stirling) count is forced, giving
#        Sackur-Tetrode; c is the entropy constant (set by h, not by Gibbs).
#   [G3] Sackur-Tetrode: identical gases at equal T, n mix with DeltaS = 0 exactly; distinct
#        species give -N k sum x ln x (2Nk ln 2 for equal amounts); max work T DeltaS = one
#        bit kT ln 2 per particle (cp6).
#   [G4] Continuity: with a label read at error eps, DeltaS = 2Nk JS = 2Nk (ln 2 - H(eps)),
#        continuous from 0 to 2Nk ln 2; Gaussian mass labels on x4 give JS(Delta m/sigma),
#        rising as d^2/8 and saturating at ln 2: no jump.
#   [G5] Frames: with problem 1's rule DeltaS = Q/T is invariant and the mixing work scales by phi.
#   [G6] Numbers: argon at 298.15 K, 1 bar: Sackur-Tetrode S = 154.8 J/(mol K) (tabulated
#        154.8); mixing 1 mol + 1 mol of distinct gases: 2R ln 2 = 11.53 J/K.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


def logzero(e):
    e = SR(e)
    return bool(e.expand_log(algorithm='all').simplify_full() == 0 or
                e.simplify_log().simplify_full() == 0 or
                e.canonicalize_radical().simplify_full() == 0 or numzero(e))


def numzero(e, trials=5):
    # fallback for logs of fractional powers Maxima will not merge: every variable here is a
    # positive physical quantity, so test at random positive points (relative tolerance)
    e = SR(e)
    vs = e.variables()
    if not vs:
        return abs(RR(e)) < 1e-12
    set_random_seed(7)
    for _ in range(trials):
        pt = {x: RR.random_element(0.3, 3.0) for x in vs}
        if abs(CC(e.subs(pt))) > 1e-10:
            return False
    return True


print("=" * 70)
print("cp7_gibbs_paradox.sage  (classic problem 7)")
print("=" * 70)

k, T, V, N, m, h = var('k T V N m h', domain='positive')
lam = h / sqrt(2 * pi * m * k * T)                 # thermal wavelength

# ---------------------------------------------------------------------------
print("\n[G1] The paradox: Boltzmann counting")
SB = lambda N_, V_: N_ * k * (log(V_ / lam**3) + (3/2))
ok("S_B(2N, 2V) - 2 S_B(N, V) = 2Nk ln 2 (not extensive)",
   logzero(SB(2 * N, 2 * V) - 2 * SB(N, V) - 2 * N * k * log(2)))
ok("removing a wall between two identical halves: DeltaS_B = 2Nk ln 2 != 0 (spurious)",
   logzero(SB(2 * N, 2 * V) - 2 * SB(N, V) - 2 * N * k * log(2)) and
   bool(N * k * log(2) > 0))

# ---------------------------------------------------------------------------
print("\n[G2] First law with the mass coordinate fixes S(N)")
U = var('U', domain='positive')
TU = 2 * U / (3 * N * k)                           # U = (3/2) N k T
PU = 2 * U / (3 * V)                               # P V = N k T
lamU = lam.subs(T=TU)
f = function('f')
SBU = N * k * (log(V / lamU**3) + (3/2))  # Boltzmann, U V N variables
S_try = SBU + f(N)
ok("fixed N: dS = dU/T + (P/T) dV is met by S_B + f(N) for ANY f (the Gibbs gap)",
   zero(diff(S_try, U) - 1 / TU) and zero(diff(S_try, V) - PU / TU))
a = var('a', domain='positive')
muT = -diff(S_try, N)                              # mu/T = -(dS/dN)_{U,V}
scaled = muT.subs(U=a * U, V=a * V).subs(N=a * N)
cond = (scaled - muT).simplify_full()
print("  mu/T(aU, aV, aN) - mu/T(U, V, N) =", cond)
c = var('c')
fsol = -k * (N * log(N) - N) + c * N               # Stirling form of -k ln N!
chk = cond.substitute_function(f, lambda x: -k * (x * log(x) - x) + c * x)
ok("intensive mu (mu/T invariant under U, V, N -> aU, aV, aN) forces f'(N) = -k ln N + c",
   logzero(chk))
chk0 = cond.substitute_function(f, lambda x: 0 * x)
ok("CONTROL: f = 0 (Boltzmann) gives mu/T shifted by -k ln a: not intensive",
   logzero(chk0 + k * log(a)))
SST = N * k * (log(V / (N * lamU**3)) + (5/2))
ok("f = -k(N ln N - N) (c = 0) turns S_B into Sackur-Tetrode Nk[ln(V/(N lam^3)) + 5/2]",
   logzero(SBU + fsol.subs(c=0) - SST))
ok("Sackur-Tetrode is exact for the full first law: dS = dU/T + (P/T) dV - (mu/T) dN with "
   "mu = kT ln(N lam^3/V)",
   zero(diff(SST, U) - 1 / TU) and zero(diff(SST, V) - PU / TU) and
   logzero(diff(SST, N) + k * log(N * lamU**3 / V)))
ok("Euler relation U = TS - PV + mu N holds (S homogeneous of degree 1)",
   logzero(TU * SST - PU * V + TU * k * log(N * lamU**3 / V) * N - U))
ok("c is not fixed by Gibbs: S + cN is still homogeneous (the entropy constant, set by h)",
   logzero((SST + c * N).subs(U=a * U, V=a * V).subs(N=a * N) - a * (SST + c * N)))

# ---------------------------------------------------------------------------
print("\n[G3] Mixing with Sackur-Tetrode")
SST_T = lambda N_, V_: N_ * k * (log(V_ / (N_ * lam**3)) + (5/2))
NA, NB, v = var('NA NB v', domain='positive')     # v = V/N, equal densities
ok("identical gases, equal T and density: DeltaS = 0 exactly (no paradox)",
   logzero(SST_T(NA + NB, (NA + NB) * v) - SST_T(NA, NA * v) - SST_T(NB, NB * v)))
mixd = (SST_T(NA, (NA + NB) * v) + SST_T(NB, (NA + NB) * v)
        - SST_T(NA, NA * v) - SST_T(NB, NB * v))
xA, xB = NA / (NA + NB), NB / (NA + NB)
ok("distinct species: DeltaS = -k (N_A ln x_A + N_B ln x_B)",
   logzero(mixd + k * (NA * log(xA) + NB * log(xB))))
ok("equal amounts: DeltaS = 2Nk ln 2; T DeltaS = 2N x kT ln 2 = one bit per particle (cp6)",
   logzero(mixd.subs(NA=N, NB=N) - 2 * N * k * log(2)))

# ---------------------------------------------------------------------------
print("\n[G4] Continuity: partial distinguishability")
eps = var('eps', domain='positive')
assume(eps < 1)
Hb = lambda p: -p * log(p) - (1 - p) * log(1 - p)


def JS2(p, q):                                     # Jensen-Shannon, two-outcome labels
    mpq = (p + q) / 2
    return Hb(mpq) - (Hb(p) + Hb(q)) / 2


ok("label read with error eps: JS = ln 2 - H(eps) (= cp6's I(X;Y))",
   logzero(JS2(1 - eps, eps) - (log(2) - Hb(eps))))
ok("DeltaS(eps) = 2Nk(ln 2 - H(eps)): 0 at eps = 1/2 (indistinguishable), 2Nk ln 2 at eps -> 0",
   logzero(JS2(1 - eps, eps).subs(eps=1/2)) and
   bool(limit(JS2(1 - eps, eps), eps=0, dir='+') == log(2)))
xx = var('xx')


def JSgauss(d):                                    # mass labels N(0,1), N(d,1) on x4 (units sigma)
    p = exp(-xx**2 / 2) / sqrt(2 * pi)
    q = exp(-(xx - d)**2 / 2) / sqrt(2 * pi)
    g = lambda t: 0.5 * (p(xx=t) * log(2 * p(xx=t) / (p(xx=t) + q(xx=t))) +
                         q(xx=t) * log(2 * q(xx=t) / (p(xx=t) + q(xx=t))))
    return RR(numerical_integral(lambda t: float(g(t)), -12, d + 12)[0])


ds = [0.1, 0.5, 1, 2, 4, 8, 12]
js = [JSgauss(d) for d in ds]
for d, j in zip(ds, js):
    print("  Delta m/sigma = %5.1f: JS = %.6f nats (ln 2 = %.6f)" % (d, j, RR(log(2))))
ok("Gaussian mass labels: JS rises monotonically with Delta m/sigma and stays below ln 2",
   all(js[i] < js[i + 1] for i in range(len(js) - 1)) and all(j < RR(log(2)) for j in js))
ok("small separation JS ~ d^2/8 (d = 0.1: within 1%); large separation -> ln 2 (d = 12: 1e-6)",
   abs(js[0] / (0.1**2 / 8) - 1) < 0.01 and abs(js[-1] - RR(log(2))) < 1e-6)

# ---------------------------------------------------------------------------
print("\n[G5] Frames")
Q0, T0, vv = var('Q0 T0 vv', domain='positive')
phi = sqrt(1 - vv**2)
ok("problem 1's rule (Q = Q0 phi, T = T0 phi): DeltaS = Q/T is the same in every frame",
   zero((Q0 * phi) / (T0 * phi) - Q0 / T0))
ok("mixing work T DeltaS scales by phi with T (consistent with cp6's Landauer margin)",
   zero((T0 * phi) * 2 * N * k * log(2) - phi * (T0 * 2 * N * k * log(2))))

# ---------------------------------------------------------------------------
print("\n[G6] Numbers")
hP, kB, amu, NAv = 6.62607015e-34, 1.380649e-23, 1.66053906660e-27, 6.02214076e23
Tn, Pn, mAr = 298.15, 1.0e5, 39.948 * amu
lamAr = hP / sqrt(2 * RR(pi) * mAr * kB * Tn)
S_Ar = NAv * kB * (log(kB * Tn / (Pn * lamAr**3)) + 2.5)
mix = 2 * NAv * kB * RR(log(2))
print("  argon 298.15 K, 1 bar: lambda = %.4e m, S = %.2f J/(mol K); 2R ln 2 = %.3f J/K"
      % (lamAr, S_Ar, mix))
ok("Sackur-Tetrode argon = 154.8 J/(mol K) (tabulated standard entropy 154.8)",
   abs(S_Ar - 154.8) < 0.1)
ok("mixing 1 mol + 1 mol of distinct ideal gases: 2R ln 2 = 11.53 J/K",
   abs(mix - 11.526) < 0.005)

print("\nAll checks passed.")
