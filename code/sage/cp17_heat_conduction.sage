#!/usr/bin/env sage
# cp17_heat_conduction - classic problem 17: relativistic heat conduction
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980): the first law dU = phi dS + F.dx and
#   the second law dS = dtau >= 0 (entropy = proper time, a Lorentz scalar). Problems of this
#   series: T = T0 phi with T0 invariant (cp1), Tolman T sqrt(g00) = const (cp2), one arrow
#   (cp3), the premise "a first-law force is a function of the state (x, u)" that reduces order
#   and selects Landau-Lifshitz radiation reaction (cp5).
# Context (standard): Fourier (1822); Eckart (1940); Landau-Lifshitz (1959); Cattaneo (1958);
#   Israel-Stewart (1976-79); Hiscock-Lindblom (1983, 1985: generic instabilities of first-order
#   theories); Bemfica-Disconzi-Noronha-Kovtun (BDNK, 2018-22); Gavassino-Antonelli-Haskell
#   (2022: thermodynamic stability implies causality).
#
# Inputs:
#   context        - linearised relativistic hydrodynamics (c = 1) of a simple fluid with
#                    conserved particle number (Eckart frame); ideal-gas equation of state
#                    p = nT, e = n m + (3/2) n T; a rigid conductor for the minimal model.
#   identification - entropy = proper time (cp3), so the entropy and the equilibrium state are the
#                    same for every observer (with T0 invariant, cp1).
#   premise        - [H4] the cp5 premise: a first-law force is a function of the state, so the
#                    acceleration cannot appear in the heat-flux law.
#   premise        - [H5] an equilibrium (entropy maximum) is stable for every observer.
#   ansatz         - [H5] Maxwell-Cattaneo relaxation, tau dq/dt + q = -kappa X (Israel-Stewart
#                    type), with q an extra non-equilibrium variable.
#
# Results:
#   [H1] Fourier is acausal: the heat kernel puts erfc(ct/sqrt(4Dt)) > 0 of the heat beyond the
#        light cone at every t > 0 (48% at t = D/c^2). Fourier's driving force grad T also
#        violates Tolman: it makes heat flow in DT's gravitational equilibrium.
#   [H2] DT's Tolman rule (cp2) selects Eckart's driving force X = grad T + T a (the inertia of
#        heat): X = 0 exactly in Tolman equilibrium and in a uniformly accelerated body. The
#        second law (cp3 orientation) gives q = -kappa X with kappa >= 0, entropy production
#        kappa X^2/T^2 >= 0.
#   [H3] Eckart is unstable for the observer at rest: a k = 0 mode grows at (e + p)/(kappa T)
#        (Hiscock-Lindblom); for water the e-folding time is 2.2e-35 s.
#   [H4] Reduction of order (cp5 premise): replacing T a by its ideal-fluid value
#        -T grad p/(e + p) gives Landau's form X = -(n T^2/(e + p)) grad(mu/T) (Gibbs-Duhem,
#        exact). Tolman equilibrium is unchanged and the rest-frame instability is removed.
#   [H5] Every first-order (parabolic) law is still unstable for a moving observer: a diffusive
#        mode seen from speed v grows at 1/(gamma D v^2), and the reduced fluid theory has
#        growing modes at v = 0.1, 0.5, 0.9. Since DT's equilibrium is the same state for every
#        observer, the [H5] premise needs hyperbolic transport. Cattaneo relaxation is stable for
#        every observer iff tau >= D/c^2 (front speed sqrt(D/tau) <= c); in the fluid the
#        stability and causality thresholds coincide (tau_c = 0.0299 in the test units).
#        The extended entropy s - tau q^2/(2 kappa T^2) keeps production q^2/(kappa T^2) >= 0.
#   [H6] Numbers: water D = 1.43e-7 m^2/s, tau >= D/c^2 = 1.6e-24 s: Fourier is exact in
#        practice; the bound matters only for relativistic fluids.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


print("=" * 70)
print("cp17_heat_conduction.sage  (classic problem 17)")
print("=" * 70)

# Spacetime signature of the parent geometry (+,-,-,-,-): the mass axis is spacelike.
g = diagonal_matrix(QQ, [1, -1, -1, -1, -1])
ok("parent signature (+,-,-,-,-), g44 = -1", g[4, 4] == -1 and g.det() == 1)

# ---------------------------------------------------------------------------
print("\n[H1] Fourier is acausal")
x, t, D, c = var('x t D c', domain='positive')
kern = exp(-x^2 / (4 * D * t)) / sqrt(4 * pi * D * t)
ok("heat kernel solves dT/dt = D d2T/dx2", zero(diff(kern, t) - D * diff(kern, x, 2)))
frac = lambda tt: erfc(c * tt / sqrt(4 * D * tt))     # fraction beyond |x| > ct (both sides)
f1 = frac(D / c^2).simplify_full()
ok("fraction beyond the light cone at t = D/c^2 is erfc(1/2) = %.4f > 0" % erfc(0.5).n(),
   zero(f1 - erfc(QQ(1) / 2)) and erfc(0.5).n() > 0.47)
ok("fraction > 0 at every t > 0 (t = 1e3 D/c^2 gives %.2e)" % erfc(sqrt(250.0)).n(),
   erfc(sqrt(250.0)).n() > 0)
# Fourier vs Tolman: in a static field with lapse N(x), DT's equilibrium is T = Tinf/N (cp2)
N = function('N')(x)
Tinf = var('Tinf', domain='positive')
Teq = Tinf / N
ok("CONTROL: Fourier's grad T is nonzero in Tolman equilibrium (heat would flow)",
   not zero(diff(Teq, x)))

# ---------------------------------------------------------------------------
print("\n[H2] DT's Tolman rule selects Eckart's driving force")
a_grav = diff(N, x) / N                     # acceleration of a static observer
X = diff(Teq, x) + Teq * a_grav
ok("X = grad T + T a vanishes in Tolman equilibrium", zero(X))
acc, Tc = var('acc Tc', domain='positive')  # uniformly accelerated body (Rindler, lapse 1 + a x)
TR = Tc / (1 + acc * x)
ok("X = 0 in a uniformly accelerated body (Rindler lapse 1 + a x)",
   zero(diff(TR, x) + TR * acc / (1 + acc * x)))
kap, TT, XX = var('kap TT XX')
sigma = (-kap * XX) * (-XX) / TT^2           # production -q.X/T^2 with q = -kappa X
ok("q = -kappa X gives production kappa X^2/T^2 (>= 0 iff kappa >= 0)",
   zero(sigma - kap * XX^2 / TT^2))

# ---------------------------------------------------------------------------
print("\n[H3]-[H5] Linear modes of a simple fluid (Eckart frame, c = 1)")
CF = ComplexField(300)
I_ = CF.gen()
R = PolynomialRing(CF, 'w')
w = R.gen()
m0, T0, n0, kp0 = CF(1), CF(QQ(1) / 10), CF(1), CF(QQ(1) / 20)
en, eT, pn, pT = m0 + QQ(3) / 2 * T0, QQ(3) / 2 * n0, T0, n0   # de/dn, de/dT, dp/dn, dp/dT
E = n0 * m0 + QQ(3) / 2 * n0 * T0 + n0 * T0                    # e + p
print("  units c = 1: m = 1, T = 0.1, n = 1, kappa = 0.05, e + p = %.3f" % float(E.real()))


def mat(om, k, model, tau=0):
    # unknowns (dn, dT, dv); heat flux dq = qn dn + qT dT + qv dv
    if model == 'eckart':        # q = -kappa (dx T + T dt v)
        qn, qT, qv, f = 0, -I_ * kp0 * k, I_ * kp0 * T0 * om, 1
    else:                        # q (1 - i om tau) = -kappa (dx T - T dx p/(e+p))
        qn = -I_ * kp0 * k * (-T0 * pn / E)
        qT = -I_ * kp0 * k * (1 - T0 * pT / E)
        qv, f = 0, 1 - I_ * om * tau
    return matrix(R, [
        [-I_ * om, 0, I_ * k * n0],                                          # particles
        [-I_ * om * en * f + I_ * k * qn, -I_ * om * eT * f + I_ * k * qT,
         I_ * k * E * f + I_ * k * qv],                                      # energy
        [I_ * k * pn * f - I_ * om * qn, I_ * k * pT * f - I_ * om * qT,
         -I_ * om * E * f - I_ * om * qv]])                                  # momentum


def clean(d):
    # drop leading coefficients that vanish exactly but survive as 300-bit rounding noise
    cs = d.list()
    big = max(abs(cf) for cf in cs)
    while abs(cs[-1]) < 1e-60 * big:
        cs.pop()
    return R(cs)


def max_growth(model, tau=0, v=0, ks=(0, QQ(1) / 100, QQ(1) / 10, 1, 10, 100, 1000,
                                     -1, -10, -100)):
    # observer moving at -v: om = gamma (om' + v k'), k = gamma (k' + v om')
    gam = 1 / sqrt(1 - CF(v)^2)
    best = -1
    for kq in ks:
        kq = CF(kq)
        d = mat(gam * (w + v * kq), gam * (kq + v * w), model, tau).det()
        best = max([best] + [float(r.imag()) for r in clean(d).roots(multiplicities=False)])
    return best


TOL = 1e-30
print("\n[H3] Eckart: unstable at rest")
d0 = mat(w, 0, 'eckart').det()
G = E / (kp0 * T0)
ok("k = 0 mode at om = i (e+p)/(kappa T) = %.1f i: growth" % float(G.real()),
   any(abs(r - I_ * G) < TOL for r in d0.roots(multiplicities=False)))
ok("max growth at rest over k > 0 (%.1f)" % max_growth('eckart'), max_growth('eckart') > 1)
kW, TW, cL = 0.6, 293.0, 2.99792458e8
eW = 1000.0 * cL^2
tE = kW * TW / (eW * cL^2)
print("  water: kappa T/((e + p) c^2) = %.2e s" % tE)
ok("water e-folding time 2.2e-35 s (Hiscock-Lindblom: ~1e-34 s)", 2.0e-35 < tE < 2.4e-35)

print("\n[H4] Reduction of order (cp5 premise): Landau's form, stable at rest")
sS, nS, TS, mS, dT_, dmu = var('sS nS TS mS dT_ dmu')
dp = sS * dT_ + nS * dmu                     # Gibbs-Duhem
eP = TS * sS + mS * nS                       # e + p = T s + mu n (Euler)
dmuT = dmu / TS - mS * dT_ / TS^2           # d(mu/T)
ok("dT/T - dp/(e+p) = -(n T/(e+p)) d(mu/T)  (Gibbs-Duhem, exact)",
   zero(dT_ / TS - dp / eP + nS * TS / eP * dmuT))
gN, rho = var('gN rho')
ok("Tolman unchanged: with hydrostatic grad p = -(e+p) a, -T grad p/(e+p) = T a",
   zero(-TT * (-rho * gN) / rho - TT * gN))
ok("reduced theory: no growing mode at rest (max Im om = %.1e)" % max_growth('reduced'),
   max_growth('reduced') < 1e-20)

print("\n[H5] Moving observers: first order fails, relaxation works iff causal")
Dv, v, gm, tau, Gp = var('Dv v gm tau Gp')
# diffusion om = -i D k^2 seen at k' = 0: om = gamma om', k = gamma v om'; om' = i Gp
eqd = (gm * (I * Gp) + I * Dv * (gm * v * (I * Gp))^2).expand()
ok("diffusion: growing root om' = i/(gamma D v^2)", zero(eqd.subs(Gp=1 / (gm * Dv * v^2))))
eqc = (tau * (gm * I * Gp)^2 + I * (gm * I * Gp) - Dv * (gm * v * I * Gp)^2).expand()
ok("Cattaneo tau om^2 + i om - D k^2 = 0: root om' = -i/(gamma (tau - D v^2))",
   zero(eqc.subs(Gp=-1 / (gm * (tau - Dv * v^2)))))
Gr = lambda tv, vv: -1 / (tv - 1 * vv^2)      # D = 1, gamma > 0 drops out of the sign
ok("decays for all |v| < 1 iff tau >= D: tau = 1 decays at v = 0.99, tau = 0.5 grows",
   Gr(1.0, 0.99) < 0 and Gr(0.5, 0.99) > 0 and all(Gr(1.0, vv) < 0 for vv in srange(0, 1, 0.01)))
ok("front speed: large k gives om/k = +-sqrt(D/tau), <= 1 iff tau >= D",
   zero((tau * (sqrt(Dv / tau))^2 - Dv).simplify_full()))
grow = [max_growth('reduced', v=vv) for vv in (QQ(1) / 10, QQ(1) / 2, QQ(9) / 10)]
print("  reduced (first-order) fluid, max growth at v = 0.1, 0.5, 0.9: %s"
      % ", ".join("%.1f" % gg for gg in grow))
ok("reduced first-order fluid: growing modes for every moving observer tested",
   all(gg > 1 for gg in grow))

S2 = PolynomialRing(CF, 'cc')
cc = S2.gen()


def front(tauv):
    # characteristic speeds: om = cc k, leading power of k
    Rk = PolynomialRing(S2, 'K')
    K = Rk.gen()
    om, k = cc * K, K
    f = 1 - I_ * om * tauv
    qn = -I_ * kp0 * k * (-T0 * pn / E)
    qT = -I_ * kp0 * k * (1 - T0 * pT / E)
    M = matrix(Rk, [[-I_ * om, 0, I_ * k * n0],
                    [-I_ * om * en * f + I_ * k * qn, -I_ * om * eT * f + I_ * k * qT,
                     I_ * k * E * f],
                    [I_ * k * pn * f - I_ * om * qn, I_ * k * pT * f - I_ * om * qT,
                     -I_ * om * E * f]])
    lead = M.det().leading_coefficient()
    return max(float(abs(r)) for r in lead.roots(multiplicities=False))


lo, hi = QQ(1) / 100, QQ(1) / 10            # bisection for front speed = 1
for _ in range(40):
    mid = (lo + hi) / 2
    if front(mid) > 1:
        lo = mid
    else:
        hi = mid
tc = float(hi)
print("  fluid with Cattaneo relaxation: front speed = c at tau_c = %.5f" % tc)
below, above = QQ(tc) * 9 / 10, QQ(tc) * 11 / 10
gb = max(max_growth('reduced', tau=below, v=vv) for vv in (QQ(9) / 10, QQ(99) / 100))
ga = max(max_growth('reduced', tau=above, v=vv)
         for vv in (0, QQ(1) / 2, QQ(9) / 10, QQ(99) / 100, QQ(999) / 1000))
ok("tau = 0.9 tau_c (acausal): growing mode for a moving observer (%.2f)" % gb, gb > 1e-3)
ok("tau = 1.1 tau_c (causal): stable for every observer tested (max Im %.1e)" % ga, ga < 1e-20)
gl = max(max_growth('reduced', tau=tv, v=QQ(99) / 100) for tv in (QQ(1) / 10, 1, 5))
ok("larger tau (0.1, 1, 5) also stable at v = 0.99", gl < 1e-20)
ks_ = CF(QQ(1) / 10000)                       # slow diffusive mode at rest: om = -i D k^2
Dfl = min(float((-r.imag() / ks_^2).real()) for r in clean(mat(w, ks_, 'reduced', 0).det()).roots(multiplicities=False)
          if abs(r.real()) < 1e-12)
print("  slow heat mode of this fluid: D = %.5f; its causal threshold is %.2f D" % (Dfl, tc / Dfl))
ok("the scalar bound tau >= D (0.020) is necessary; the coupled fluid needs about 1.5 times more (0.02985)",
   abs(Dfl - 0.020) < 1e-4 and abs(tc - 97 / 3250.0) < 1e-8 and abs(tc / Dfl - 1.4923) < 1e-2)
# extended entropy: s2 = -tau q^2/(2 kappa T^2), rigid conductor at linear order
q, qd = var('q qd')
s0prod = q * (q + tau * qd) / (kap * TT^2)   # -q dT/dx/T^2 with Cattaneo
ok("extended entropy: production q^2/(kappa T^2) >= 0 (q^2 term cancels tau q q')",
   zero(s0prod + diff(-tau * q^2 / (2 * kap * TT^2), q) * qd - q^2 / (kap * TT^2)))

# ---------------------------------------------------------------------------
print("\n[H6] Numbers")
Dw = 0.6 / (1000.0 * 4186.0)
tmin = Dw / cL^2
print("  water: D = %.3e m^2/s, tau >= D/c^2 = %.2e s" % (Dw, tmin))
ok("water D = 1.43e-7 m^2/s, tau_min = 1.6e-24 s", abs(Dw - 1.433e-7) < 0.01e-7 and
   1.5e-24 < tmin < 1.7e-24)

print("\nAll checks passed.")
