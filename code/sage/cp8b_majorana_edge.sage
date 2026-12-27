#!/usr/bin/env sage
# cp8b_majorana_edge - classic problem 8b: does DT's edge allow a Majorana mass M_R?
#
# Source (primary): noflux_boundary_derivation.sage (DT's edge: J^4 = psi^dag alpha^4 psi is the
#   Dirac form of u^4; 4D norm conserved iff J^4(0) = 0; 4D Lorentz invariance leaves exactly the
#   two chiral boundary conditions; one normalisable zero mode); partner_stability.sage [E] (a
#   sterile nu_R = one more gauge-singlet block with the right-handed edge condition);
#   cp8_neutrino_mass.sage (B - L exact without M_R; the M_R question left open).
# Context (standard): 5D Clifford algebra and charge conjugation (no Majorana spinors in 5D, a
#   Lorentz-invariant bilinear psi^T C5 psi does exist); Kato-Rellich (bounded symmetric terms
#   do not change a self-adjoint domain).
#
# Inputs:
#   context        - DT's 5D gamma matrices (as in noflux_boundary_derivation), signature
#                    (+,-,-,-,-); the chiral edge condition (GR-SM, noflux_boundary_derivation).
#   ansatz         - the nu_R block (gauge singlet, right-handed edge condition), as in cp8.
#
# Results:
#   [M1] 5D has no Majorana (reality) condition: no U with U G^M* U^-1 = -G^M for all five M
#        (4D has one, i gamma^2). So the singlet block cannot be a 5D Majorana spinor.
#   [M2] 5D Lorentz invariance allows exactly one bilinear psi^T C5 psi, with C5 antisymmetric,
#        so it does NOT vanish for an anticommuting field: a bulk Majorana-type mass exists.
#        C5 = one of the two 4D invariants (C4 gamma5 up to a factor).
#   [M3] On the edge zero mode (right-handed at x4 = 0) it reduces to the pure 4D Majorana mass
#        N_R^T C N_R: its RR block is nonzero, its LR block zero; the left-handed piece has no
#        zero mode. A localised edge term delta(x4) N_R^T C N_R gives the same operator.
#   [M4] Gauge: psi^T C psi carries twice each charge, so among DT's blocks only the singlet
#        (Y = 0, colour and SU(2) singlet) admits it. It carries B - L = 2: M_R is the one term
#        that breaks cp8's exact B - L.
#   [M5] Edge compatibility: charge conjugation maps the right-handed edge condition to the
#        left-handed one and J^4(psi^c) = J^4(psi), so the Nambu pair (psi, psi^c) obeys a
#        maximal isotropic (self-adjoint) boundary condition; mass terms are bounded and
#        pointwise Hermitian, so they add no boundary flux. M_R leaves J^4(0) = 0 intact:
#        it is NOT DT mass non-conservation (u4 = 0 holds).
#   [M6] Zero-mode mass: bulk M gives M_4D = M (normalised real profile); an edge term M_b
#        gives 2 mu M_b for the profile sqrt(2 mu) exp(-mu x4).
#   => The edge allows M_R and does not require it: Dirac vs Majorana is not fixed by DT's
#      geometry but by whether B - L is exact (a premise), and 0nu2beta remains the test (cp8 [N5]).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp8b_majorana_edge.sage  (classic problem 8b)")
print("=" * 70)

# DT gamma matrices (as in noflux_boundary_derivation.sage): Dirac basis, G4 = i gamma5
K = CyclotomicField(4)
i_ = K.gen()
I2, Z2, I4 = identity_matrix(K, 2), zero_matrix(K, 2), identity_matrix(K, 4)
s = [matrix(K, [[0, 1], [1, 0]]), matrix(K, [[0, -i_], [i_, 0]]), matrix(K, [[1, 0], [0, -1]])]
B = lambda a, b, c, d: block_matrix([[a, b], [c, d]], subdivide=False)
g = [B(I2, Z2, Z2, -I2)] + [B(Z2, si, -si, Z2) for si in s]
g5 = i_ * g[0] * g[1] * g[2] * g[3]
G = g + [i_ * g5]
eta = diagonal_matrix(K, [1, -1, -1, -1, -1])
cj = lambda X: X.apply_map(lambda z: z.conjugate())
PL, PR = (I4 - g5) / 2, (I4 + g5) / 2
ok("Clifford algebra {G^M, G^N} = 2 eta^MN, signature (+,-,-,-,-)",
   all(G[a] * G[b] + G[b] * G[a] == 2 * eta[a, b] * I4 for a in range(5) for b in range(5)))

R = PolynomialRing(K, 16, "u")
Uv = matrix(R, 4, 4, R.gens())


def solve_lin(blocks):
    """Kernel of the linear map X -> list of blocks(X), as 4x4 matrices over K."""
    eqs = []
    for f in blocks:
        eqs += f(Uv).list()
    M = matrix(K, [[e.coefficient(v) for v in R.gens()] for e in eqs])
    return [matrix(K, 4, 4, list(b)) for b in M.right_kernel().basis()]


# ---------------------------------------------------------------------------
print("\n[M1] Reality condition (Majorana spinor): U G^M* U^-1 = -G^M")
U5 = solve_lin([lambda X, k=k: X * cj(G[k]).change_ring(R) + G[k].change_ring(R) * X for k in range(5)])
U4 = solve_lin([lambda X, k=k: X * cj(G[k]).change_ring(R) + G[k].change_ring(R) * X for k in range(4)])
print("  solutions: 5D %d, 4D %d" % (len(U5), len(U4)))
ok("5D: no U for all five G^M (no Majorana spinors in 5D); 4D: exactly one", len(U5) == 0 and len(U4) == 1)
Uc = i_ * g[2]
ok("the 4D one is U = i gamma^2 (and it maps G4 to +G4, breaking the 5D condition)",
   all(Uc * cj(G[k]) * Uc.inverse() == -G[k] for k in range(4)) and Uc * cj(G[4]) * Uc.inverse() == G[4])

# ---------------------------------------------------------------------------
print("\n[M2] Lorentz-invariant bilinears psi^T C psi: C Sigma + Sigma^T C = 0")
Sig5 = [(G[a] * G[b] - G[b] * G[a]) / 4 for a in range(5) for b in range(a + 1, 5)]
Sig4 = [(G[a] * G[b] - G[b] * G[a]) / 4 for a in range(4) for b in range(a + 1, 4)]
C5s = solve_lin([lambda X, S=S: X * S.change_ring(R) + S.transpose().change_ring(R) * X for S in Sig5])
C4s = solve_lin([lambda X, S=S: X * S.change_ring(R) + S.transpose().change_ring(R) * X for S in Sig4])
print("  invariant bilinears: 5D %d, 4D %d" % (len(C5s), len(C4s)))
ok("5D: exactly one invariant C5; 4D: two (C and C gamma5)", len(C5s) == 1 and len(C4s) == 2)
C5 = C5s[0]
# Grassmann: sum_ab C_ab th_a th_b = sum_{a<b} (C_ab - C_ba) th_a th_b, nonzero iff C - C^T != 0
ok("C5 is antisymmetric, so psi^T C5 psi does NOT vanish for an anticommuting psi",
   C5 == -C5.transpose() and C5 != 0)
C4 = Uc * g[0]                                   # psi^T C4 psi with C4 = i gamma^2 gamma^0 (up to factor)
inv4 = lambda C: all(C * S + S.transpose() * C == 0 for S in Sig4)
inv5 = lambda C: all(C * S + S.transpose() * C == 0 for S in Sig5)
ok("4D invariants are C4 = i g2 g0 and C4 g5; C4 alone is not 5D-invariant",
   inv4(C4) and inv4(C4 * g5) and not inv5(C4))
ratio = None
for c in [C4 * g5, C4]:
    nz = [(a, b) for a in range(4) for b in range(4) if c[a, b] != 0]
    a, b = nz[0]
    r = C5[a, b] / c[a, b]
    if C5 == r * c:
        ratio = (c == C4 * g5, r)
ok("C5 is proportional to C4 gamma5 (the 5D Majorana-type mass is the 'gamma5' 4D bilinear)",
   ratio is not None and ratio[0])

# ---------------------------------------------------------------------------
print("\n[M3] Reduction to the edge zero mode (right-handed at x4 = 0)")
RR, LL, LR = PR.transpose() * C5 * PR, PL.transpose() * C5 * PL, PL.transpose() * C5 * PR
print("  RR block nonzero: %s, LL block nonzero: %s, LR block zero: %s" % (RR != 0, LL != 0, LR == 0))
ok("C5 has RR and LL blocks and no LR block: it is a pure Majorana (not Dirac) pairing",
   RR != 0 and LL != 0 and LR == 0 and PR.transpose() * C5 * PL == 0)
ok("on the right-handed zero mode it is the 4D Majorana mass N_R^T C N_R (RR block antisymmetric, nonzero)",
   RR == -RR.transpose() and RR != 0)
print("  the LL piece multiplies the left-handed component, which has no zero mode (edge condition)")

# ---------------------------------------------------------------------------
print("\n[M4] Gauge invariance: psi^T C psi carries twice each charge")
# LH Weyl blocks (colour dim, SU(2) dim, Y, B-L), as cp8; nuc = conjugate of nu_R
F = {"Q": (3, 2, 1/6, 1/3), "uc": (3, 1, -2/3, -1/3), "dc": (3, 1, 1/3, -1/3),
     "L": (1, 2, -1/2, -1), "ec": (1, 1, 1, 1), "nuc": (1, 1, 0, 1)}
# a Majorana mass for one block needs R x R to contain a singlet, Y = 0 and, for a single
# generation, the singlet in the symmetric part of the gauge product (Lorentz part antisymmetric).
# 3 x 3 has no singlet; 2 x 2 has its singlet antisymmetric; Y must vanish.
allowed = [n for n, (c, w, Y, BL) in F.items() if c == 1 and w == 1 and Y == 0]
print("  blocks admitting psi^T C psi:", allowed)
ok("only the gauge-singlet nu_R block admits a Majorana mass", allowed == ["nuc"])
ok("the term carries B - L = 2: M_R is the one term that breaks cp8's exact B - L",
   2 * F["nuc"][3] == 2)

# ---------------------------------------------------------------------------
print("\n[M5] Compatibility with the no-flux edge condition J^4(0) = 0")
a4 = g[0] * G[4]                                 # alpha^4 = gamma^0 G^4
ok("alpha^4 is Hermitian (J^4 = psi^dag alpha^4 psi is real)", a4 == cj(a4).transpose())
ok("charge conjugation flips chirality: U g5* U^-1 = -g5 (right-handed edge -> left-handed edge)",
   Uc * cj(g5) * Uc.inverse() == -g5)
# J^4(psi^c) with psi^c = U psi^*:  psi^T U^dag a4 U psi^* = psi^dag (U^dag a4 U)^T psi  (bosonic
# amplitude; for the field operator the reordering gives the sign of the Grassmann swap)
Mc = (cj(Uc).transpose() * a4 * Uc).transpose()
ok("J^4(psi^c) = -psi^dag (U^dag a4 U)^T psi with (U^dag a4 U)^T = -a4: so J^4(psi^c) = J^4(psi)",
   Mc == -a4)


def isotropic(P):
    """phi^dag a4 psi = 0 for all phi, psi in the range of projector P, and dim = 2 (maximal)."""
    return cj(P).transpose() * a4 * P == 0 and P.rank() == 2


ok("right-handed and left-handed subspaces are maximal isotropic for alpha^4 (self-adjoint BCs)",
   isotropic(PR) and isotropic(PL))
# Nambu doubling: Psi = (psi, psi^c), boundary form diag(a4, a4); BC: P_L psi(0) = 0, P_R psi^c(0) = 0
Z4 = zero_matrix(K, 4)
A_N = block_matrix([[a4, Z4], [Z4, a4]], subdivide=False)
P_N = block_matrix([[PR, Z4], [Z4, PL]], subdivide=False)
ok("Nambu pair (psi right-handed, psi^c left-handed at x4 = 0) is maximal isotropic: self-adjoint",
   cj(P_N).transpose() * A_N * P_N == 0 and P_N.rank() == 4)
# Mass terms: Hermitian, pointwise, no derivative -> no boundary form; Majorana in Nambu form
m, mb = var("m mb")
VD = block_matrix([[g[0], Z4], [Z4, -g[0].transpose()]], subdivide=False)     # Dirac mass (Nambu)
VM = block_matrix([[Z4, I4], [I4, Z4]], subdivide=False)                     # Majorana pairing (real M)
ok("Dirac and Majorana mass terms are Hermitian matrices (bounded: by Kato-Rellich the "
   "self-adjoint domain, hence the edge condition, is unchanged)",
   VD == cj(VD).transpose() and VM == cj(VM).transpose())
print("  so M_R leaves J^4(0) = 0 at the edge intact and breaks B - L; u4 = 0 along the axis is a separate input")

# ---------------------------------------------------------------------------
print("\n[M6] The 4D mass of the zero mode")
x, mu, M, Mb = var("x mu M Mb")
assume(mu > 0)
f = sqrt(2 * mu) * exp(-mu * x)
ok("profile normalised: int_0^oo f^2 = 1", integrate(f ** 2, x, 0, oo) == 1)
ok("bulk M gives M_4D = M int f^2 = M", (M * integrate(f ** 2, x, 0, oo) - M).simplify_full() == 0)
ok("edge term Mb delta(x4) gives M_4D = Mb f(0)^2 = 2 mu Mb", (Mb * f.subs(x=0) ** 2 - 2 * mu * Mb).simplify_full() == 0)

# ---------------------------------------------------------------------------
print("\nCONSEQUENCE")
print("  DT's edge neither forbids nor requires M_R. Dirac (M_R = 0, B - L exact) and Majorana")
print("  (M_R != 0) completions are both consistent with the chiral edge and with u4 = 0, so")
print("  neutrinoless double beta decay remains the test (cp8 [N5]): IO m_bb >= 18.7 meV at best-fit angles if Majorana.")

print("\nAll checks passed.")
