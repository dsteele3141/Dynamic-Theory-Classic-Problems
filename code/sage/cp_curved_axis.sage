#!/usr/bin/env sage
# cp_curved_axis - classic problems 2, 4, 10, 14, 16 on a curved mass axis
#
# Source (primary): DT-conformal paper, 51_Mannheim_Conformal-Gravity (public code v1): Einstein's gravity at the
#   edge, conformal gravity on the axis without the edge. Supersedes, where stated, the flat-axis results of
#   cp2, cp4, cp10, cp14, cp16.
# Inputs:
#   context        - ds^2 = e^{2A(y)} g_ab dx^a dx^b - dy^2, y >= 0, A(0) = 0; Mannheim's fit constants
#                    (Mannheim & O'Brien 2012); Adelberger et al. 2007 (l < 14 um); MICROSCOPE 2022; Planck 2018.
#   ansatz         - 5D Einstein action plus one scalar along the axis (DT-conformal).
#   identification - ordinary matter = the field modes bound to the edge; P = stress along the axis.
#   premise        - [X14] galaxies are described by the axis without the edge (Mannheim's theory).
# Results:
#   [X2]  Tolman's rule extends along the axis (T sqrt(g00) uniform) and is unchanged at the edge.
#   [X4]  The equivalence principle holds for any A(y): the x4 term is parallel to u, one mass per body.
#   [X10] Gravity exists with Lambda = 0; at the edge Lambda is the pressure at zero density.
#   [X14] Edge: Einstein's rotation curves. Without the edge: Mannheim's, of the observed size with no dark matter.
#   [X16] The 5D result C5 = 0 iff dH/dt = 0 holds for every A(y).

from sage.all import *
import math


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label), flush=True)
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).simplify_full() == 0)


def geom(g, X):
    """Christoffel G[a][b][c], Riemann R^a_bcd as a function, Ricci, scalar."""
    n = len(X)
    gi = g.inverse().apply_map(lambda e: e.simplify_full())
    G = [[[(sum(gi[a, d]*(diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d])) for d in range(n))/2).simplify_full()
           for c in range(n)] for b in range(n)] for a in range(n)]

    def riem(a, b, c, d):
        return diff(G[a][b][d], X[c]) - diff(G[a][b][c], X[d]) + sum(G[a][c][e]*G[e][b][d] - G[a][d][e]*G[e][b][c] for e in range(n))
    Ric = matrix(SR, n, n, lambda b, d: sum(riem(a, b, a, d) for a in range(n)).simplify_full())
    R = sum(gi[a, a]*Ric[a, a] for a in range(n)).simplify_full()       # diagonal metrics only
    return G, riem, Ric, R, gi


print("=" * 70)
print("cp_curved_axis.sage  (classic problems 2, 4, 10, 14, 16)")
print("=" * 70)
var('t r th ph x1 x2 x3 y H kap', domain='real')
A = function('A')(y)
f = function('f')(r)
E = exp(2*A)
c = 2.99792458e8; GN = 6.6743e-11; Msun = 1.989e30; kpc = 3.0857e19; ell = 14e-6
Xs = [t, r, th, ph, y]
gs = diagonal_matrix(SR, [E*f, -E/f, -E*r**2, -E*r**2*sin(th)**2, -1])     # signature (+,-,-,-,-)

print("\n[X2] Tolman-Ehrenfest along a curved axis (static body, any f(r), any A(y))")
T0 = var('T0')
T = T0/sqrt(gs[0, 0])
p = T**5; rho = 4*p                       # radiation in five dimensions, p = rho/4
lng = log(gs[0, 0])/2
ok("hydrostatic equilibrium in r: dp + (rho + p) d ln sqrt(g00) = 0 for T sqrt(g00) = const", zero(diff(p, r) + (rho + p)*diff(lng, r)))
ok("hydrostatic equilibrium along the axis: the same rule, T ~ e^{-A}", zero(diff(p, y) + (rho + p)*diff(lng, y)))
Gs = geom(gs, Xs)[0]
acc = sqrt(-gs[1, 1]*Gs[1][0][0]**2)/gs[0, 0]        # radial proper acceleration at fixed y
ok("local surface-gravity factor sqrt(g00) a = f'/2 on every slice: kappa, and T = kappa/2pi, do not depend on y",
   zero(((sqrt(gs[0, 0])*acc)**2 - (diff(f, r)/2)**2)))

print("\n[X4] Equivalence principle on a curved axis")
flat = all(zero(Gs[i][j][4] - (diff(A, y) if i == j else 0)) for i in range(4) for j in range(4))
ok("Gamma^a_{b y} = A' delta^a_b: the term from motion along the axis, -2 A' u^y u^a, is parallel to u", flat)
u0, u1, uy, L1 = var('u0 u1 uy L1')
ax = [-2*diff(A, y)*uy*v for v in (u0, u1)]
ok("so it leaves the 3-velocity unchanged: d(u1/u0) = 0", zero((ax[1]*u0 - ax[0]*u1)/u0**2))
sc = [zero((gs[a, a]/E).diff(y)) for a in range(4)]
ok("ds on every slice = e^{A} ds_4: a bound mode of any profile chi(y) has the action -m_eff Int ds_4, m_eff = m <e^A>; one number per body, so it cancels", all(sc))
r_ms = 6.371e6 + 7.1e5
print("  short-distance term of the edge potential: force correction 2 l^2/r^2 = %.1e at MICROSCOPE's orbit (l = 14 um)" % (2*ell**2/r_ms**2))
ok("any composition dependence of that term is below 1e-23, against MICROSCOPE's 1e-15", 2*ell**2/r_ms**2 < 1e-23)

print("\n[X10] Cosmological constant on a curved axis")
Xc = [t, x1, x2, x3, y]
gH = diagonal_matrix(SR, [E, -E*exp(2*H*t), -E*exp(2*H*t), -E*exp(2*H*t), -1])
_, _, Rc, R5, gi = geom(gH, Xc)
Gm = [(gi[i, i]*Rc[i, i] - R5/2).simplify_full() for i in range(5)]
Ap = diff(A, y)
P = Gm[4] if zero(Gm[4].subs({H: 0}) - 6*Ap**2) else -Gm[4]      # overall sign: kappa^2 P = 6 A'^2 at H = 0 (DT-conformal)
ok("kappa^2 P = 6 A'^2 - 6 H^2 e^{-2A}", zero(P - (6*Ap**2 - 6*H**2*exp(-2*A))))
ok("at a smooth edge (A = A' = 0): kappa^2 P(0) = -6 H^2, so zero pressure at zero density is H = 0", zero((6*Ap**2 - 6*H**2*exp(-2*A)).subs({Ap: 0}).subs({A: 0}) + 6*H**2))
l = var('l', domain='positive')
LA = integrate(exp(-2*y/l), y, 0, oo)
ok("with H = 0 and A = -y/l gravity still exists: 1/G = L_A/G5, L_A = Int e^{2A} dy = l/2 finite and non-zero", zero(LA - l/2))
H0 = 67.36e3/3.0857e22
print("  size needed for the observed value: |P(0)|/P_1 = Omega_L (H0 l/c)^2 = %.1e at l = 14 um" % (0.6847*(H0*ell/c)**2))
Mbar = 2.435e18; M5 = (Mbar**2/(ell/2)*1.97327e-16)**(1/3)
print("  five-dimensional gravity scale: M_5 = (Mbar^2/L_A)^(1/3) > %.1e GeV for l < 14 um" % M5)
ok("M_5 is an intermediate scale, 1e8-1e9 GeV (bears on problem 12)", 1e8 < M5 < 1e9)

print("\n[X14] Rotation curves")
print("  edge: relative change of Newton's potential at 30 kpc, 2 l^2/3 r^2 = %.1e" % (2*ell**2/3/(30*kpc)**2))
ok("at the edge rotation curves are Einstein's", 2*ell**2/3/(30*kpc)**2 < 1e-40)
gam_s, gam0, kap0 = 5.42e-39, 3.06e-28, 9.54e-50          # 1/m per solar mass, 1/m, 1/m^2 (Mannheim & O'Brien 2012)
print("  axis without the edge (Mannheim): v^2/c^2 = N beta/r + N gam_s r/2 + gam0 r/2 - kap0 r^2")
print("     r(kpc)  Newton  own-linear  universal  quadratic   [1e-11 m/s^2]   v(km/s)  v_Newton")
N = 6e10; v = {}
for R in (10, 20, 30, 50):
    d = R*kpc
    a = [GN*N*Msun/d**2, N*gam_s*c**2/2, gam0*c**2/2, -kap0*d*c**2]
    v[R] = (math.sqrt(sum(a)*d)/1e3, math.sqrt(a[0]*d)/1e3)
    print("     %5d   %6.2f  %8.2f  %9.2f  %9.2f %22.0f %9.0f" % ((R,) + tuple(1e11*q for q in a) + v[R]))
d = 30*kpc
extra = N*gam_s*c**2/2 + gam0*c**2/2 - kap0*d*c**2; need = (2.0e5)**2/d - GN*N*Msun/d**2
print("  extra inward acceleration at 30 kpc: %.2e m/s^2; needed for a flat 200 km/s: %.2e (ratio %.2f, no fit made here)" % (extra, need, extra/need))
ok("the extra acceleration is of the size needed (within a factor 2) with no dark matter", 0.5 < extra/need < 2)
ok("Mannheim's curve is flat to 15% from 20 to 50 kpc while Newton's falls by 37%", abs(v[50][0]/v[20][0] - 1) < 0.15 and v[50][1]/v[20][1] < 0.64)
ok("the universal term alone is an acceleration gam0 c^2/2 of about 1.4e-11 m/s^2 for every galaxy", 1.3e-11 < gam0*c**2/2 < 1.45e-11)

print("\n[X16] Weyl curvature of FRW on a curved axis")
b = function('b')(t)
gF = diagonal_matrix(SR, [E, -E*b**2, -E*b**2, -E*b**2, -1])
_, riem, Rc, R5, gi = geom(gF, Xc)
n = 5


def weyl(i, j, k, m):
    e = gF[i, i]*riem(i, j, k, m)
    e -= (gF[i, k]*Rc[j, m] - gF[i, m]*Rc[j, k] - gF[j, k]*Rc[i, m] + gF[j, m]*Rc[i, k])/(n - 2)
    return (e + R5*(gF[i, k]*gF[j, m] - gF[i, m]*gF[j, k])/((n - 1)*(n - 2))).simplify_full()


key = b*diff(b, t, 2) - diff(b, t)**2
pairs = [(i, j) for i in range(5) for j in range(i)]
nz = 0; scale = True; prop = True
for u, (i, j) in enumerate(pairs):
    for (k, m) in pairs[u:]:
        w = weyl(i, j, k, m)
        if zero(w):
            continue
        nz += 1
        w0 = w.substitute_function(function('A'), lambda q: SR(0)).simplify_full()       # the flat axis
        ny = [i, j, k, m].count(4)                                  # indices along the axis: 0 or 2
        scale = scale and ny in (0, 2) and zero(w - (E if ny == 0 else 1)*w0)
        q = (w0/key).simplify_full()
        prop = prop and not q.has(diff(b, t)) and not q.has(diff(b, t, 2))
print("  independent non-zero components:", nz)
ok("each equals its flat-axis value times e^{2A} (no index along the axis) or 1 (two indices), for any A(y)", scale and nz == 10)
ok("each flat-axis value is (b b'' - b'^2) times a factor free of derivatives", prop)
ok("so C5 = 0 iff d/dt(b'/b) = 0: a de Sitter start, on the flat and on every curved axis", zero(diff(diff(b, t)/b, t) - key/b**2))
rh = var('r_h'); Sg = diagonal_matrix(SR, [1 - rh/r, -1/(1 - rh/r), -r**2, -r**2*sin(th)**2])
ok("Schwarzschild is Ricci-flat, hence also a vacuum solution of the Weyl action (Bach = 0), as FRW is: the C^2 term does not select C = 0",
   geom(Sg, [t, r, th, ph])[2] == 0)
print("\nALL cp_curved_axis CHECKS PASS")
