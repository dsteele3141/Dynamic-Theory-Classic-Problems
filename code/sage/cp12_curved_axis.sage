#!/usr/bin/env sage
# cp12_curved_axis - classic problem 12 (hierarchy) and the action step of 15 on a curved mass axis
#
# Source (primary): cp12_hierarchy.sage [H1]-[H4]; cp_curved_axis.sage [X10] (M_5); DT-conformal paper,
#   51_Mannheim_Conformal-Gravity (exact edge kernel K2/K1; Einstein's gravity at the edge).
# Inputs:
#   context        - ds^2 = e^{2A(y)} g_ab dx^a dx^b - dy^2; Ismail's integral for K0/K1; l < 14 um
#                    (Adelberger et al. 2007); one-loop power counting; PDG m_H, m_t, v.
#   ansatz         - 5D Einstein action, A = -y/l (DT-conformal).
#   identification - the Higgs field is bound to the edge.
#   premise        - [H9] whatever completes 5D gravity at M_5 adds no large net correction to m_H^2, from its own
#                    states or from effects that mix gravity with the top quark.
# Results:
#   [H6] Gravity seen at the edge = one massless graviton + a gapless positive continuum: no heavy particle.
#   [H7] Gravity couples to T_ab, so its one-loop shift is proportional to m_H^2 itself: ~1e-3 of m_H^2 even
#        when the continuum is counted all the way to M_5 (estimate).
#   [H8] Sizes of what would matter (estimates): an order-one state at M_5; the mixed top-gravity term.
#   [H9] So the result of cp12 stands with one premise, stated at M_5 instead of the Planck mass.
#   [I7] sqrt(g5) R5 = e^{2A} sqrt(g4) R4 + (terms without curvature), any g_ab: 1/G = L_A/G5 off shell (15).

from sage.all import *
import math
from scipy.special import jv, yv, kv
from scipy.integrate import quad


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label), flush=True)
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp12_curved_axis.sage  (classic problems 12 and 15 on a curved axis)")
print("=" * 70)
mH, mt, vev, Mbar, ell = 125.1, 172.6, 246.22, 2.4354e18, float(14e-6/1.97327e-16)      # GeV; ell in 1/GeV
yt = math.sqrt(2)*mt/vev
M5 = (Mbar**2/(ell/2))**(1/3)
loop = 16*math.pi**2

print("\n[H6] Spectrum of gravity at the edge")
w = lambda s: 2/math.pi**2/float(jv(int(1), float(s))**2 + yv(int(1), float(s))**2)/float(s)           # weight per dt, t = m l, massless graviton = 1


def cont(z):
    g = lambda q: w(math.exp(q))*math.exp(q)/(math.exp(2*q) + z*z)
    return sum(quad(g, a, a + 2, limit=200)[0] for a in range(-24, 16, 2))


dev = max(abs(2*cont(z)/(kv(int(0), float(z))/(float(z)*kv(int(1), float(z)))) - 1) for z in (0.1, 0.5, 1.0, 3.0, 10.0))
print("  K2/(z K1) = 2/z^2 + continuum: largest deviation over z = p l = 0.1..10: %.1e" % dev)
ok("edge propagator = massless graviton (1/Mbar^2 p^2) + continuum with weight w(m l) (Ismail's integral)", dev < 1e-5)
ts = [10**(k/20) for k in range(-80, 61)]
ok("w > 0 at every sampled mass (no ghost), rising from 0 at m = 0 (no gap, no isolated heavy particle)",
   all(w(s) > 0 for s in ts) and w(1e-4) < 1e-4)
ok("w -> 1/pi for m l >> 1: five-dimensional flat-space behaviour", abs(w(1e3)*math.pi - 1) < 1e-3)
print("  the only scale in the spectrum: 1/l = %.1e eV (l = 14 um); M_5 = %.2e GeV" % (1e9/ell, M5))

print("\n[H7] One-loop gravity")
var('m2 h d0 d1 xi_', domain='real')
eta = diagonal_matrix(SR, [1, -1, -1, -1]); dh = vector(SR, [d0, d1, 0, 0])
lag = (d0**2 - d1**2)/2 - m2*h**2/2
Tab = matrix(SR, 4, 4, lambda a, b: dh[a]*dh[b] - eta[a, b]*lag)
ok("T_ab of a constant Higgs field is eta_ab m^2 h^2/2: zero when m = 0, so the shift is proportional to m_H^2",
   (Tab.subs({d0: 0, d1: 0}) - eta*m2*h**2/2).is_zero())
frac = ell*M5**3/(3*math.pi*loop*Mbar**2)
num = sum(quad(lambda s: w(s)*s*s, a, b, limit=400)[0] for a, b in ((1e-6, 1), (1, 10), (10, 100)))
ok("Int w t^2 dt = T^3/(3 pi) for T >> 1 (checked at T = 100)", abs(num/(1e6/(3*math.pi)) - 1) < 1e-2)
print("  power counting: delta m_H^2/m_H^2 ~ Int w m^2/(16 pi^2 Mbar^2) up to M_5 = 2/(48 pi^3) = %.1e" % frac)
ok("this is ~1e-3 for every l, since M_5^3 l = 2 Mbar^2", abs(frac - 2/(48*math.pi**3)) < 1e-9 and frac < 2e-3)

print("\n[H8] What would matter (estimates, l = 14 um)")
r1 = 3*yt**2*M5**2/(8*math.pi**2)/mH**2
r2 = yt**2*ell*M5**5/(5*math.pi*loop**2*Mbar**2)/mH**2
print("  a state at M_5 with a top-like coupling to the Higgs: %.1e m_H^2 (Planck scale: 1.4e31)" % r1)
print("  mixed top-gravity term, two loops, continuum cut off at M_5: %.1e m_H^2" % r2)
Lam = (mH**2*5*math.pi*loop**2*Mbar**2/(yt**2*ell))**0.2
print("  that term equals m_H^2 for a cut-off of %.1e GeV" % Lam)
ok("a new state at M_5 coupled to the Higgs would need 1 part in 1e11-1e12, against 1e31 at the Planck mass", 1e11 < r1 < 1e12)
ok("the mixed term is a pure power of the cut-off (no threshold), of size > 1 at M_5: the premise [H9] is needed", r2 > 1 and Lam < M5)

print("\n[I7] The action on a curved axis, for any four-dimensional metric of the class tested")
var('t r th ph y')
A = function('A')(y); f = function('f')(r); q = function('q')(t)
def scal(g, X):
    n = len(X); gi = g.inverse()
    G = [[[sum(gi[a, d]*(diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d])) for d in range(n))/2
           for c in range(n)] for b in range(n)] for a in range(n)]
    Ric = lambda b, d: sum(diff(G[a][b][d], X[a]) - diff(G[a][b][a], X[d]) + sum(G[a][a][e]*G[e][b][d] - G[a][d][e]*G[e][b][a]
                           for e in range(n)) for a in range(n))
    return sum(gi[a, a]*Ric(a, a) for a in range(n)).simplify_full()
g4 = diagonal_matrix(SR, [f, -q**2/f, -q**2*r**2, -q**2*r**2*sin(th)**2])          # not Ricci-flat, time dependent
g5 = diagonal_matrix(SR, [exp(2*A)*g4[i, i] for i in range(4)] + [-1])
R4, R5 = scal(g4, [t, r, th, ph]), scal(g5, [t, r, th, ph, y])
rest = (exp(4*A)*R5 - exp(2*A)*R4).simplify_full()
ok("the test metric is curved: R4 != 0", not bool(R4 == 0))
ok("e^{4A} R5 = e^{2A} R4 + e^{4A}(8 A'' + 20 A'^2) up to the sign convention: the rest contains no four-dimensional curvature",
   any(bool((rest - s*exp(4*A)*(8*diff(A, y, 2) + 20*diff(A, y)**2)).simplify_full() == 0) for s in (1, -1)))
print("\n[H9] The result of cp12 stands: no isolated Planck-mass particle in the spectra examined. Premise: the completion")
print("     of five-dimensional gravity at M_5 adds no large net correction to m_H^2, mixed top-gravity effects included.")
print("\nALL cp12_curved_axis CHECKS PASS")
