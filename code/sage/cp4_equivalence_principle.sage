# cp4_equivalence_principle.sage
# Classic problem 4: why are inertial and gravitational mass equal (weak equivalence
# principle, WEP), and what do Eotvos-type tests (MICROSCOPE, eta ~ 1e-15) constrain in DT?
#
# Builds on test_body_motion.sage (GR-SM): DT's motion law is the entropy principle
#   delta Int gamma ds = 0   (Williams LA-8370-MS Eqs 58-63; Eq 62 the 5-force)
#   gamma f_k = d_k gamma - a0 u4 u_k,
# which under u4 = 0 on the K = 0 surface gives 4D geodesics with no body parameter.
# New here: does WEP SURVIVE when mass conservation is relaxed (u4 != 0, possibly different
# for different materials)? And so what does MICROSCOPE bound?
#
# Inputs:
#   context        - GR-SM selected case: g_a4 = 0, g44 = -1, metric x4-independent
#                    (selected by the inverse-square law, graviton_halfline.sage);
#                    Eq 62 derived in test_body_motion [A].
#   identification - x4 = gamma/a0 (mass density coordinate); the body's weight in the action
#                    is gamma (Williams 2011 Ch. 10: "gravitational and inertial mass are equal").
#   premise        - here RELAXED: u4 != 0 allowed, any size, any composition dependence.
# Data (imported, context only):
#   MICROSCOPE final, Touboul et al., PRL 129 (2022) 121102:
#     eta(Ti, Pt) = (-1.5 +/- 2.3 stat +/- 1.5 syst) x 1e-15; orbit ~710 km.
# Units c = 1 except in [E5] (SI).
from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def is_zero(E):
    return bool(SR(E).expand().simplify_full() == 0)


print("=" * 72)
print("[E1] m_inertial = m_gravitational: gamma multiplies the whole action")
print("=" * 72)
lam, gm = var('lam gm', domain='positive')
X = function('X')(lam)
Phi = function('Phi')
Xd = diff(X, lam)
xs, xds = var('xs xds', domain='real')


def euler_lagrange(Lsym):
    """EL of L(xs, xds) along xs = X(lam), xds = X'(lam)."""
    sub = lambda F: F.subs({xs: X, xds: Xd})
    return diff(sub(diff(Lsym, xds)), lam) - sub(diff(Lsym, xs))


# static weak field, 1+1: ds = sqrt((1 + 2 Phi(x)) - xdot^2) dt, parameter = t (lam)
EL = euler_lagrange(gm*sqrt(1 + 2*Phi(xs) - xds**2))
EL1 = (EL/gm).simplify_full()
ok("the Euler-Lagrange equation divided by gamma contains no gamma: the same gamma weights "
   "inertia (xdot^2 term) and weight (Phi term), so m_i/m_g = 1 for every body.",
   not EL1.has(gm) and not is_zero(EL1))
# Newtonian limit: second-order expansion of the Lagrangian per unit gamma
e, v, P = var('e v P', domain='real')
Lser = sqrt(1 + 2*e**2*P - e**2*v**2).series(e, 3).truncate()
ok("Newtonian limit: sqrt(1 + 2 Phi - v^2) = 1 + Phi - v^2/2 + O(3): kinetic and potential "
   "terms carry the same mass gamma.",
   is_zero(Lser - (1 + e**2*P - e**2*v**2/2)))
# acceleration from the Newtonian Lagrangian gamma (v^2/2 - Phi): a = -Phi'(x), gamma-free
ELn = euler_lagrange(gm*(xds**2/2 - Phi(xs)))
ok("Newtonian free fall: EL = gamma (x'' + Phi'(x)), so a = -Phi'(x), independent of gamma "
   "(Galileo).", is_zero(ELn/gm - (diff(X, lam, 2) + diff(Phi(xs), xs).subs(xs=X))))

print()
print("=" * 72)
print("[E2] A force parallel to the 4-velocity only reparametrises the path")
print("=" * 72)
# x^mu(lam) = y^mu(sigma(lam)) with y an affinely parametrised geodesic. Then
#   x'' + Gamma x' x' = (sigma''/sigma') x'.  Checked for a generic 2D connection.
s = var('s')
sig = function('sig')(lam)
y0, y1 = function('y0'), function('y1')
G = [[[function('G%d%d%d' % (a, b, c))(y0(sig), y1(sig)) for c in range(2)] for b in range(2)]
     for a in range(2)]
yv = [y0(sig), y1(sig)]
xd = [diff(yi, lam) for yi in yv]
xdd = [diff(yi, lam, 2) for yi in yv]
# geodesic condition on y (as a function of sigma): y'' = -Gamma y' y'
sp = diff(sig, lam)
ypp = [-sum(G[a][b][c]*diff(yv[b], lam)/sp*diff(yv[c], lam)/sp for b in range(2) for c in range(2))
       for a in range(2)]
res = []
for a in range(2):
    # chain rule: x'' = y'' sigma'^2 + y' sigma''  (y' = dy/dsigma = xd/sp)
    lhs = ypp[a]*sp**2 + (xd[a]/sp)*diff(sig, lam, 2) \
        + sum(G[a][b][c]*xd[b]*xd[c] for b in range(2) for c in range(2))
    res.append(lhs - (diff(sig, lam, 2)/sp)*xd[a])
ok("x(lam) = y(sigma(lam)), y geodesic  =>  x'' + Gamma x' x' = (sigma''/sigma') x' exactly "
   "(generic connection): a force along u changes the parameter along the path, not the path.",
   all(is_zero(r) for r in res))
# flat-space version: du^mu/ds = -eps u^mu leaves the 3-velocity u^i/u^0 unchanged
eps = function('eps')(s)
u0, u1 = function('u0')(s), function('u1')(s)
du0, du1 = -eps*u0, -eps*u1
dv = (du1*u0 - u1*du0)/u0**2
ok("du^mu/ds = -eps(s) u^mu (any eps, any material) gives d(u^1/u^0)/ds = 0: the 3-velocity, "
   "hence the trajectory, is unchanged.", is_zero(dv))

print()
print("=" * 72)
print("[E3] DT's mass non-conservation acts along u: WEP survives u4 != 0")
print("=" * 72)
a0s, u4s, gs = var('a0s u4s gs', domain='positive')
ul = vector(SR, var('ul0 ul1 ul2 ul3'))
fifth = -(a0s*u4s/gs)*ul                       # Eq 62 extra term, 4D part
ok("Eq 62's u4 term is -(a0 u4/gamma) u_mu = -eps u_mu with eps = (1/gamma) dgamma/ds: exactly "
   "parallel to u_mu for ANY u4 and ANY gamma (no transverse component).",
   all(is_zero(fifth[i]*ul[j] - fifth[j]*ul[i]) for i in range(4) for j in range(4)))
# internal d_mu gamma term for a compact body whose mass CHANGES: rest frame
xx, yy, zz = var('xx yy zz', domain='real')
Rr, Rdot, M0, Mdot = var('Rr Rdot M0 Mdot', domain='positive')
blob = M0/(pi**(QQ(3)/2)*Rr**3)*exp(-(xx**2 + yy**2 + zz**2)/Rr**2)
I3 = lambda F: integral(integral(integral(F, xx, -oo, oo), yy, -oo, oo), zz, -oo, oo)
Fx = I3(diff(blob, xx))
Ft = I3(diff(blob, Rr)*Rdot + diff(blob, M0)*Mdot)   # breathing AND losing/gaining mass
print("    rest frame: Int d_x gamma = %s,  Int d_t gamma = %s" % (Fx, Ft.simplify_full()))
ok("for a body whose mass changes (Mdot != 0) and which breathes, Int d_x gamma d^3x = 0 and "
   "Int d_t gamma d^3x = Mdot: the net internal term is (Mdot, 0, 0, 0), parallel to u in "
   "the rest frame.", is_zero(Fx) and is_zero(Ft - Mdot))
print("  => both u4-dependent terms are parallel to u (E2): they change the body's mass and")
print("     the parameter along its path, not its worldline. Free fall stays universal for any composition-")
print("     dependent mass non-conservation, at point/compact-body order.")
ok("hence the Eotvos parameter from DT's mass non-conservation is eta = 0 exactly (point/"
   "compact-body order; spin and tidal terms not treated).",
   is_zero(dv) and all(is_zero(r) for r in res))

print()
print("=" * 72)
print("[E4] What could give eta != 0: an x4-dependent metric (excluded by GR-SM)")
print("=" * 72)
# With g_a4 = 0, g44 = -1 but g_mu_nu depending on x4, the 4D equation gains
#   -2 Gamma^i_{j4} u^j u^4 ,  Gamma^i_{j4} = (1/2) g^{ik} d_4 g_kj.
# Model: d_4 g_ij = -2 k4 delta_ij (isotropic), so Gamma^i_{j4} = k4 delta^i_j (k4 in 1/m).
# In SI: a^i = -2 c k4 v^i u4.  u4 is material dependent: u4 = H0 rho/(a0 c)
# (u4_rest_mass_nonconservation), so Ti and Pt fall differently.
k4, vv, du4, cc = var('k4 vv du4 cc', domain='positive')
dacc = 2*cc*k4*vv*du4
H0, a0, c_ = 2.2e-18, 3.65e7, 2.99792458e8      # s^-1, kg m^-4, m/s (repository values)
rhoTi, rhoPt = 4.51e3, 21.45e3                  # kg/m^3
u4Ti, u4Pt = H0*rhoTi/(a0*c_), H0*rhoPt/(a0*c_)
gsat, vsat, eta_bound = 7.9, 7.5e3, 4.0e-15    # m/s^2, m/s at 710 km; |eta| < ~4e-15 (2 sigma, order)
k4max = eta_bound*gsat/dacc.subs({cc: c_, vv: vsat, du4: u4Pt - u4Ti, k4: 1})
print("    u4(Ti) = %.2e, u4(Pt) = %.2e, Delta u4 = %.2e" % (u4Ti, u4Pt, u4Pt - u4Ti))
print("    MICROSCOPE -> |k4| < %.2e per metre of x4" % k4max)
ok("Delta u4 (Pt - Ti) ~ 3.5e-30: DT's native mass non-conservation differs by material.",
   3e-30 < u4Pt - u4Ti < 4e-30)
dx4 = (rhoPt - rhoTi)/a0                        # m: where Ti and Pt sit on the mass axis
dg = 2*k4max*dx4                                # allowed metric change between them
print("    x4(Pt) - x4(Ti) = %.2e m; allowed |Delta g| between them = 2 k4 dx4 = %.2f" % (dx4, dg))
ok("MICROSCOPE does not constrain the x4-gradient usefully: the allowed metric change between "
   "Ti and Pt on the mass axis is of order 1 (> 0.1), because Delta u4 ~ 1e-30 suppresses "
   "the signal.", k4max > 1e2 and dg > 0.1)
print("  The inverse-square law already excludes x4-dependence outright (graviton_halfline [C]),")
print("  so the metric gradient is selected to zero by gravity itself; MICROSCOPE is consistent")
print("  with that but adds no useful bound.")

print()
print("=" * 72)
print("[E5] Strong EP (Nordtvedt) in the recovered sector")
print("=" * 72)
beta, gamPPN = var('beta gamPPN')
etaN = 4*beta - gamPPN - 3
ok("Nordtvedt parameter eta_N = 4 beta - gamma - 3 = 0 for GR's beta = gamma = 1, which DT "
   "recovers under u4 = 0 (GR-SM): lunar laser ranging satisfied by recovery.",
   etaN.subs({beta: 1, gamPPN: 1}) == 0)
print("  [NOTE] Mach's principle (inertia from distant matter) is not addressed: in DT the")
print("  inertial weight is the local density gamma, not an integral over the universe.")

print()
print("-" * 72)
print("VERDICT")
print("-" * 72)
print("DT recovers the equivalence principle: one gamma weights both inertia and gravity, so")
print("free fall is universal. Relaxing mass conservation does not break it, which is the new")
print("result: every u4 term acts along the 4-velocity, changing a body's mass and path parameter but")
print("not its worldline, so eta = 0 exactly at compact-body order. MICROSCOPE therefore does")
print("not bound DT's 1e-31 mass non-conservation (a hoped-for test that turns out not to")
print("apply); it could only see an x4-dependent metric, and not usefully, since the inverse-square law")
print("already selects x4-independence. The equivalence principle in DT is structural and")
print("robust to the very relaxation that gives DT its predictions.")
print("=" * 72)
print("CP4 COMPLETE.")
