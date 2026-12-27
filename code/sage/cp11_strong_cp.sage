#!/usr/bin/env sage
# cp11_strong_cp - classic problem 11: the strong CP problem
#
# Source (primary): DT-YM renormalisable_uniqueness.sage (DT's dim <= 4 invariants are exactly the
#   SM's: 19 parameters, theta-bar = theta_3 - arg det(Y_u Y_d) one of them); GR-SM chiral edge zero
#   modes on the half-line x4 >= 0; DT-YM partner_stability.sage (mass-axis partners = vector-like
#   copies of each block, masses fixed by the mass-axis geometry, lightest > 2.9 TeV for LM = 1);
#   bulk_mode_cancellation.sage (couplings to A_4 and g_mu4 are absent in DT; Q20); cp8b (real
#   edge profile sqrt(2 mu) e^(-mu x4)).
# Context (standard): 't Hooft 1976; Callan-Dashen-Gross / Jackiw-Rebbi 1976 (theta vacua);
#   neutron EDM bound |d_n| < 1.8e-26 e cm (Abel et al. 2020, PRL 124, 081803); d_n/theta-bar =
#   (1.5-2.4)e-16 e cm (Pospelov-Ritz 1999; lattice Dragos et al. 2021); CKM delta = 1.144 rad,
#   J = 3.08e-5 (PDG); m_u = 2.16(+0.49,-0.26) MeV (PDG/FLAG); Peccei-Quinn 1977; Nelson 1984,
#   Barr 1984 (real heavy masses, aligned phases); Choi 2004 (5D Wilson-line axion).
#
# Inputs:
#   context        - theta vacua; the nEDM bound; CKM phase; m_u.
#   identification - DT's renormalisable sector = the SM's (DT-YM); chiral zero modes on the edge;
#                    partners vector-like with REAL masses set by the mass-axis geometry, all
#                    levels fed by ONE 5D Yukawa matrix, and REAL overlap integrals (real profiles);
#                    gauge fields independent of x4 with A_4 absent (recovered sector).
#   ansatz         - Q20 truncation (DT-YM), where partners are not emitted.
#
# Results:
#   [S1] The problem: theta-bar < 0.75-1.2e-10 from the nEDM, against an O(1) CKM phase
#        (delta = 1.144): one CP phase must be 1e10 times smaller than the other.
#   [S2] theta-bar in DT: a chiral rotation of the quark zero modes shifts arg det Y and theta
#        equally (one unpaired chiral mode per flavour), so only theta-bar is physical, and DT
#        carries it as one of its 19 parameters, exactly as the SM.
#   [S3] The geometry does not remove it: the 5D Chern-Simons term vanishes identically in the
#        recovered sector (A_4 = 0, d_4 = 0), so a bulk CS term cannot generate theta; but
#        dx4 ^ F ^ F, built from DT's preferred mass direction, is gauge invariant (a total
#        derivative locally) and non-zero, so theta is allowed. It is odd under x4 -> -x4, a
#        reflection the half-line edge does not have.
#   [S4] The partners do not add to it at tree level in DT's case: DT-YM's Yukawa is diagonal in partner
#        level and joins only the left-handed doublet to the right-handed singlet, and the partner
#        masses are positive and equal for all flavours, so each level gives det = m_n^6 > 0. For
#        general Hermitian masses each level's determinant is real, and positive if m_Q and m_q are
#        positive definite and heavy against the Yukawa entries (a negative mass can give a shift of pi).
#        With the one-sided coupling the matrix is block triangular, so this survives any mixing of levels
#        and flavour-dependent positive masses. With BOTH chiralities coupled it fails for a complex partner
#        mass, independent Yukawas, or levels mixed with flavour-dependent masses. Under Q20: no partners.
#   [S5] No built-in escape: DT has no A_4, so no Wilson-line (extra-dimensional) axion; the
#        massless up quark is excluded (m_u = 2.16 MeV, ~8 sigma from 0); an axion is a new field,
#        outside DT's dim <= 4 sector. So DT's strong CP problem is the SM's, unchanged.

from sage.all import *
import itertools


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp11_strong_cp.sage  (classic problem 11)")
print("=" * 70)

# ---------------------------------------------------------------------------
print("\n[S1] The problem")
dn_bound = 1.8e-26
th_lo, th_hi = dn_bound / 2.4e-16, dn_bound / 1.5e-16
print("  theta-bar < %.2e to %.2e  (|d_n| < 1.8e-26 e cm, d_n/theta = 1.5-2.4e-16 e cm)" % (th_lo, th_hi))
ok("theta-bar < 0.75e-10 to 1.2e-10", abs(th_lo - 0.75e-10) < 0.01e-10 and abs(th_hi - 1.2e-10) < 0.01e-10)
delta = 1.144
ok("against the CKM phase delta = 1.144 rad: ratio > 9e9", delta / th_hi > 9e9)

# ---------------------------------------------------------------------------
print("\n[S2] theta-bar: only the combination theta - arg det Y is physical")
set_random_seed(11)
def rnd_c(n):
    return matrix(CDF, n, n, lambda i, j: CDF(normalvariate(0, 1), normalvariate(0, 1)))
def arg(z):
    return CDF(z).arg()
def wrap(x):
    import math
    return (float(x) + math.pi) % (2 * math.pi) - math.pi
Yu, Yd = rnd_c(3), rnd_c(3)
theta = 0.37
thbar = wrap(theta - arg(Yu.det()) - arg(Yd.det()))
al = 0.81
# u_R zero modes -> e^{i al} u_R: Y_u -> Y_u e^{i al}; anomaly: theta -> theta + 3 al (3 flavours, index 1 each)
Yu2 = Yu * CDF(exp(I * al))
thbar2 = wrap(theta + 3 * al - arg(Yu2.det()) - arg(Yd.det()))
ok("chiral rotation of the zero modes shifts arg det Y_u and theta by 3 alpha: theta-bar unchanged",
   abs(wrap(thbar2 - thbar)) < 1e-12)
ok("theta-bar cannot be rotated away (it is one of DT-YM's 19 parameters, as in the SM)",
   abs(wrap(theta + 3 * al - arg(Yu2.det()) - arg(Yd.det()))) > 1e-3)

# ---------------------------------------------------------------------------
print("\n[S3] The 5D geometry: Chern-Simons vanishes, dx4 ^ F ^ F is allowed")
X = var("x0 x1 x2 x3 x4")
Af = [function("A%d" % i)(*X[:4]) for i in range(4)] + [0]       # A_4 = 0, no x4 dependence
F = matrix(SR, 5, 5, lambda M, N: diff(Af[N], X[M]) - diff(Af[M], X[N]))
def eps(p):
    return Permutation([i + 1 for i in p]).sign()
CS5 = sum(eps(p) * Af[p[0]] * F[p[1], p[2]] * F[p[3], p[4]] for p in itertools.permutations(range(5)))
ok("abelian CS5 = eps A F F vanishes identically with A_4 = 0, d_4 = 0", bool(SR(CS5).expand() == 0))
FF = sum(eps(p) * F[p[1], p[2]] * F[p[3], p[4]] for p in itertools.permutations(range(5)) if p[0] == 4)
# a concrete non-trivial configuration: A = (0, -x2 * b, x1 * e... ) giving parallel E and B
cfg = {Af[0]: 0}
Aconc = [0, X[2] * X[0], X[3] * X[0], X[1] * X[3], 0]
Fc = matrix(SR, 5, 5, lambda M, N: diff(Aconc[N], X[M]) - diff(Aconc[M], X[N]))
FFc = sum(eps(p) * Fc[p[1], p[2]] * Fc[p[3], p[4]] for p in itertools.permutations(range(5)) if p[0] == 4)
print("  eps^{4abcd} F_ab F_cd on a sample field: %s" % FFc.expand())
ok("dx4 ^ F ^ F (DT's mass direction supplies the 1-form) is non-zero: a theta term is allowed",
   bool(FFc.expand() != 0))
Kc = [sum(eps(p) * Aconc[p[2]] * Fc[p[3], p[4]] * (1 if p[0] == 4 else 0) for p in itertools.permutations(range(5)) if p[1] == b)
      for b in range(5)]
ok("... and locally a total derivative: eps^{4abcd} F_ab F_cd = 2 d_b (eps^{4bcde} A_c F_de) (gauge-invariant action)",
   bool((FFc - 2 * sum(diff(Kc[b], X[b]) for b in range(4))).expand() == 0))
def nFF(nvec):
    return sum(eps(p) * nvec[p[0]] * Fc[p[1], p[2]] * Fc[p[3], p[4]] for p in itertools.permutations(range(5)))
Rf = diagonal_matrix(QQ, [1, 1, 1, 1, -1])
nref = list(Rf * vector(QQ, [0, 0, 0, 0, 1]))
ok("it is odd under the reflection x4 -> -x4 (det R = -1; n.eps.F.F changes sign): only a reflection of "
   "the mass axis would forbid it, and the half-line edge (chirality) has none",
   Rf.det() == -1 and bool((nFF(nref) + nFF([0, 0, 0, 0, 1])).expand() == 0) and bool(nFF([0, 0, 0, 0, 1]).expand() != 0))

# ---------------------------------------------------------------------------
print("\n[S4] Partners: arg det of the full quark mass matrix = arg det Y")
def full_mass(Y, Yd_, N, mQ, mq, A, B):
    """Rows: Q_L modes 0..N, q_L modes 1..N; columns: Q_R modes 1..N, q_R modes 0..N (3 flavours each).
    Q_L Q_R: KK masses mQ (real, per level, flavour matrix); Q_L q_R: Y * A[i][j] (real overlaps);
    q_L Q_R: Y^dagger * B[i][j]; q_L q_R: KK masses mq."""
    n = 3
    R = (2 * N + 1) * n
    M = matrix(CDF, R, R)
    def rQL(i): return i * n                         # i = 0..N
    def rqL(i): return (N + 1 + i - 1) * n           # i = 1..N
    # columns paired with rows (q_R0 with Q_L0, Q_Rj with Q_Lj, q_Rj with q_Lj): no permutation sign
    def cQR(j): return j * n                         # j = 1..N
    def cqR(j): return 0 if j == 0 else (N + j) * n  # j = 0..N
    for i in range(1, N + 1):
        M.set_block(rQL(i), cQR(i), mQ[i - 1])
        M.set_block(rqL(i), cqR(i), mq[i - 1])
    for i in range(N + 1):
        for j in range(N + 1):
            M.set_block(rQL(i), cqR(j), Y * A[i][j])
    for i in range(1, N + 1):
        for j in range(1, N + 1):
            M.set_block(rqL(i), cQR(j), Yd_ * B[i - 1][j - 1])
    return M
vev = 0.1                                            # y v small against partner masses (units of m1)
results, posdet = [], []
for N in (1, 2, 3):
    for trial in range(3):
        for sector in ("up", "down"):
            Y = rnd_c(3) * vev
            A = [[RDF(normalvariate(0, 1)) for _ in range(N + 1)] for _ in range(N + 1)]
            B = [[RDF(normalvariate(0, 1)) for _ in range(N)] for _ in range(N)]
            A[0][0] = RDF(abs(A[0][0]) + 0.5)
            mQ = [identity_matrix(CDF, 3) * (k + 1) for k in range(N)]       # universal, real
            mq = [identity_matrix(CDF, 3) * (k + 1.3) for k in range(N)]
            M = full_mass(Y, Y.conjugate_transpose(), N, mQ, mq, A, B)
            d = wrap(arg(M.det()) - arg(Y.det()))
            results.append(abs(d))
            # real remainder: replace Y by its singular values (Y = U D V^dagger)
            U, S, V = Y.SVD()
            Mr = full_mass(S, S, N, mQ, mq, A, B)
            posdet.append(Mr.det().real() > 0 and abs(Mr.det().imag()) < 1e-9 * abs(Mr.det()))
print("  max |arg det M_full - arg det Y| over N = 1..3, up/down, 3 trials: %.2e" % max(results))
ok("arg det M_full = arg det Y exactly (universal real partner masses, real overlaps)", max(results) < 1e-9)
ok("the real remainder has det > 0 for heavy partners: no extra pi", all(posdet))
# what the alignment needs: Hermitian partner masses + one 5D Yukawa matrix (Y and Y^dagger)
Y = rnd_c(3) * vev
N = 1
A = [[RDF(0.9), RDF(0.4)], [RDF(-0.7), RDF(0.3)]]
B = [[RDF(0.6)]]
Yh = Y.conjugate_transpose()
def dev(Y_, Ydg, mQ_, mq_):
    return abs(wrap(arg(full_mass(Y_, Ydg, N, mQ_, mq_, A, B).det()) - arg(Y_.det())))
mQd, mqd = [diagonal_matrix(CDF, [1.0, 1.7, 2.9])], [diagonal_matrix(CDF, [1.3, 0.8, 2.2])]
H1 = rnd_c(3); H1 = (H1 + H1.conjugate_transpose()) / 2 + 6 * identity_matrix(CDF, 3)
H2 = rnd_c(3); H2 = (H2 + H2.conjugate_transpose()) / 2 + 6 * identity_matrix(CDF, 3)
d_flav = dev(Y, Yh, mQd, mqd)
d_herm = dev(Y, Yh, [H1], [H2])
d_cplx = dev(Y, Yh, [mQd[0] * CDF(exp(0.4 * I))], mqd)
d_twoY = dev(Y, rnd_c(3) * vev, mQd, mqd)
print("  |arg det M_full - arg det Y|: flavour-dependent real masses %.1e; Hermitian masses %.1e;"
      % (d_flav, d_herm))
print("    complex partner mass %.2e; independent second Yukawa %.2e" % (d_cplx, d_twoY))
ok("one level: the determinant factor is REAL for Hermitian partner masses (positive for the heavy ones tested here): "
   "Y^dagger m^-1 Y is Hermitian, so each Schur complement has a real determinant",
   d_flav < 1e-9 and d_herm < 1e-9)
ok("it fails for a complex partner mass, or if the two chiralities couple through independent Yukawas: "
   "the conditions are real KK masses and ONE 5D Yukawa matrix", d_cplx > 1e-4 and d_twoY > 1e-4)
# several levels: DT-YM's Yukawa is diagonal in partner level (both fields share one native mass)
def herm(shift):
    h = rnd_c(3)
    return (h + h.conjugate_transpose()) / 2 + shift * identity_matrix(CDF, 3)
dd = []
for N in (1, 2, 3):
    for trial in range(10):
        Y = rnd_c(3) * vev
        Al = [[RDF(1 if i == j else 0) for j in range(N + 1)] for i in range(N + 1)]
        Bl = [[RDF(1 if i == j else 0) for j in range(N)] for i in range(N)]
        M = full_mass(Y, Y.conjugate_transpose(), N, [herm(6 + 3 * l) for l in range(N)],
                      [herm(7 + 3 * l) for l in range(N)], Al, Bl)
        dd.append(abs(wrap(arg(M.det()) - arg(Y.det()))))
ok("comparison, both chiralities coupled and diagonal in level: alignment for 1-3 levels with any heavy Hermitian masses (max %.1e)"
   % max(dd), max(dd) < 1e-9)
# DT-YM's own case: one chirality, one positive mass for all flavours
def lev(Mq, mq_, both):
    Yq = matrix(QQbar, [[1, 2 + I, 0], [3 * I, 1, 1], [0, 1, 5]])
    I3 = identity_matrix(QQbar, 3)
    return block_matrix([[Mq * I3, Yq], [both * Yq.conjugate_transpose(), mq_ * I3]]).det()
ok("DT-YM's coupling (left doublet to right singlet, one positive mass): each level gives exactly m^6 > 0; "
   "control: a negative mass with both chiralities gives a real negative determinant (shift of pi)",
   lev(7, 7, 0) == 7**6 and lev(100, -100, 1) < 0 and lev(100, 100, 1) > 0)
# one-sided coupling with every level mixed and flavour-dependent masses: block triangular, no phase
one = []
for N1 in (1, 2, 3):
    for trial in range(3):
        Y1 = rnd_c(3) * vev
        A1 = [[RDF(normalvariate(0, 1)) for _ in range(N1 + 1)] for _ in range(N1 + 1)]
        A1[0][0] = RDF(abs(A1[0][0]) + 0.5)
        B1 = [[RDF(0) for _ in range(N1)] for _ in range(N1)]
        m1Q = [diagonal_matrix(CDF, [k + 1.0, k + 1.7, k + 2.9]) for k in range(N1)]
        m1q = [diagonal_matrix(CDF, [k + 1.3, k + 0.8, k + 2.2]) for k in range(N1)]
        one.append(abs(wrap(arg(full_mass(Y1, Y1, N1, m1Q, m1q, A1, B1).det()) - arg(Y1.det()))))
print("  one-sided coupling, levels mixed, flavour-dependent masses: max phase shift %.1e" % max(one))
ok("the one-sided coupling adds no phase even if it mixes levels and the positive masses depend on flavour", max(one) < 1e-9)
# control: levels mixed by the Yukawa AND flavour-dependent masses give a phase (exact integers)
KI = QuadraticField(-1, 'im'); im = KI.gen()
Yc = matrix(KI, [[1, 1], [1, im]]); Ych = matrix(KI, [[1, 1], [1, -im]])
def mixed(Q_, swap):
    return block_matrix([[Q_, identity_matrix(KI, 2).tensor_product(Yc)],
                         [matrix(KI, swap).tensor_product(Ych), Q_]]).det()
d_mix = mixed(diagonal_matrix(KI, [10, 20, 30, 40]), [[0, 1], [1, 0]])
d_uni = mixed(diagonal_matrix(KI, [10, 10, 30, 30]), [[0, 1], [1, 0]])
print("  mixed levels: flavour-dependent masses det = %s; universal masses det = %s" % (d_mix, d_uni))
ok("control: a two-sided Yukawa that mixes levels, with flavour-dependent masses, does shift the phase; with universal "
   "masses it does not", d_mix == 57596590004 - 40000 * im and d_uni[1] == 0 and d_uni[0] > 0
   and mixed(diagonal_matrix(KI, [10, 20, 30, 40]), [[0, 0], [0, 0]]) == 240000**2)
ok("chirality index per flavour: Q has (N+1) L - N R = 1, q has N L - (N+1) R = -1",
   all(((n + 1) - n == 1) and (n - (n + 1) == -1) for n in (1, 2, 3)))

# ---------------------------------------------------------------------------
print("\n[S5] No built-in escape")
mu_c, mu_lo = 2.16, 0.26
ok("massless up quark excluded: m_u = 2.16 MeV, %.1f sigma (lower error) from zero" % (mu_c / mu_lo), mu_c / mu_lo > 8)
ok("no Wilson-line axion: A_4 is absent in DT's recovered sector (theta_eff = int A_4 dx4 = 0)", Af[4] == 0)

print("\nAll checks passed.")
