# cp1_rel_temperature.sage
# Classic problem 1: how does temperature transform under a boost?
#   Planck-Einstein (1907-08): T = T0 sqrt(1 - v^2)      (moving body cooler)
#   Ott (1963):                T = T0 / sqrt(1 - v^2)    (moving body hotter)
#   Landsberg (1966):          T = T0                    (invariant)
# The disagreement is over how the lab-frame energy change of a moving body splits into heat
# and work. DT fixes that split: its first law (route 3, SR-EM) is
#     dS = (dU - F dx) / phi,   phi = sqrt(1 - v^2/c^2)   (Williams 1980 Eq 45; 2011 Eqs 5.110-5.120)
# with work F dx (F = dp/dt, the force of SR-EM E1/S2) and the same phi as the clock rate.
#
# Inputs:
#   context        - rest-frame thermodynamics of the body: dS = dQ0/T0, dQ0 = dU0 + P dV0;
#                    SR kinematics and E = gamma M, p = gamma M v (SR-EM S1-S2).
#   identification - DT's heat in a frame is dU - F dx (Williams Eq 45); entropy is a scalar
#                    (arc length = entropy, SR-EM), so dS is the same in every frame.
#   premise        - U = U(v) (fixes phi; SR-EM, velocity_factor_form.sage).
# Units c = 1 (except where stated). 1+1 dimensions suffice (boost along x).
from sage.all import *

var('M v u T0 P V0 H0', domain='real')
var('dM dv dP dV0 dU0 dE dp', domain='real')
assume(M > 0, T0 > 0, V0 > 0, v > -1, v < 1, u > -1, u < 1)
phi = sqrt(1 - v**2)
gam = 1/phi


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def d(expr, pairs):
    """total differential: sum of (partial expr / partial x) * dx"""
    return sum(diff(expr, x) * dx for (x, dx) in pairs)


print("=" * 72)
print("[T1] DT's heat for a moving body is phi times the rest-frame heat")
print("=" * 72)
# Body with rest energy M (internal energy incl. heat), no stress. Along its worldline
# F dx = (dp/dt) dx = v dp, so DT's heat dU - F dx = dE - v dp, for ANY process (M and v vary).
E = M*gam
p = M*v*gam
heat_DT = d(E, [(M, dM), (v, dv)]) - v*d(p, [(M, dM), (v, dv)])
res1 = (heat_DT - phi*dM).simplify_full()
ok("dE - F dx = phi dM identically in (dM, dv); residual = %s" % res1, res1 == 0)
# The dv part cancels: accelerating the body at fixed M is pure work in DT's split.
ok("at fixed M (dM = 0) the heat is zero: acceleration is pure work",
   heat_DT.subs(dM=0).simplify_full() == 0)

print("\n" + "=" * 72)
print("[T2] Lab-frame temperature = integrating factor of DT's heat = T0 phi")
print("=" * 72)
# Rest frame: dS = dM/T0 (dQ0 = dM at fixed V0). Entropy is a scalar, so the lab dS is the same.
dS = dM/T0
T_lab = (heat_DT/dS).simplify_full()
ok("T_lab = (dE - F dx)/dS = T0 sqrt(1 - v^2); residual = %s" % (T_lab - T0*phi).simplify_full(),
   (T_lab - T0*phi).simplify_full() == 0)
print("  => DT selects Planck-Einstein for the temperature that integrates DT's heat.")

print("\n" + "=" * 72)
print("[T3] Uniqueness by exactness (the argument that fixed phi in SR-EM)")
print("=" * 72)
# Try a lab integrating factor T = g(M) h(v). The entropy form omega = phi dM / (g h) is
# closed on (M, v) iff d/dv [phi/(g h)] = 0, i.e. h = const * phi (h(0) = 1 fixes const = 1).
g = function('g')(M)
h = function('h')(v)
coef = phi/(g*h)
# d omega = -(d coef/dv) dM ^ dv, so closure is d coef/dv = 0
ok("closure d/dv[phi/(g h)] = 0 with h = phi holds",
   diff(coef.subs(h == phi), v).simplify_full() == 0)
ok("closure fails for Ott's h = 1/phi (residual nonzero)",
   bool(diff(coef.subs(h == 1/phi), v).simplify_full() != 0))
ok("closure fails for Landsberg's h = 1 applied to DT's heat (residual nonzero)",
   bool(diff(coef.subs(h == 1), v).simplify_full() != 0))
print("  => with DT's heat, an exact (state-function) entropy forces T = T0 phi.")

print("\n" + "=" * 72)
print("[T4] The temperature factor is the clock factor: T/T0 = dtau/dt = phi")
print("=" * 72)
# SR-EM: phi = dtau/dt is the integrating factor of the mechanical first law. The thermal
# body's lab factor T_lab/T0 is the SAME function: one phi for clocks, motion and heat.
ok("T_lab/T0 equals the SR-EM integrating factor phi(v) = dtau/dt",
   ((T_lab/T0) - phi).simplify_full() == 0)
# Entropy production per lab time: dS/dt = (dS/dtau)(dtau/dt), as for any clock.
print("  => a moving body's temperature runs slow exactly as its clocks do (DT: time = scaled entropy).")

print("\n" + "=" * 72)
print("[T5] Frame consistency: the same dS in every frame")
print("=" * 72)
# Boost by u: E' = gu(E - u p), p' = gu(p - u E), v' = (v - u)/(1 - u v).
gu = 1/sqrt(1 - u**2)
vp = (v - u)/(1 - u*v)
Ep = gu*(E - u*p)
pp = gu*(p - u*E)
heat_p = d(Ep, [(M, dM), (v, dv)]) - vp*d(pp, [(M, dM), (v, dv)])
# phi(v') = phi(v) phi(u)/(1 - u v): both sides positive (|u|,|v| < 1), squares checked exactly.
phi_p = phi*sqrt(1 - u**2)/(1 - u*v)
ok("phi(v')^2 = (1 - v'^2) for phi(v') = phi(v) phi(u)/(1 - u v)",
   (phi_p**2 - (1 - vp**2)).simplify_full() == 0)
resid = (heat_p/(T0*phi_p) - dS)
resid_s = resid.subs(dM=1, dv=0).simplify_full()
ok("(dE' - F' dx')/(T0 phi(v')) = dM/T0 after a boost (dM part); residual = %s" % resid_s,
   resid_s == 0)
resid_v = resid.subs(dM=0, dv=1).simplify_full()
ok("... and the dv part vanishes in every frame; residual = %s" % resid_v, resid_v == 0)
# Covariant form: beta^mu = u^mu/T0 = (1/T_lab, v/T_lab); its invariant norm is 1/T0.
beta0 = 1/(T0*phi); beta1 = v/(T0*phi)
ok("beta^0 = 1/T_lab and sqrt(beta.beta) = 1/T0 (signature +,-)",
   (beta0 - 1/T_lab).simplify_full() == 0 and (sqrt(beta0**2 - beta1**2) - 1/T0).simplify_full() == 0)

print("\n" + "=" * 72)
print("[T6] Where Ott and Landsberg sit")
print("=" * 72)
# Ott defines heat as gamma dQ0. Compared with DT's heat phi dQ0 it moves
# (gamma - phi) dM = gamma v^2 dM from DT's work term into heat.
heat_Ott = gam*dM
ok("heat_Ott - heat_DT = gamma v^2 dM (nonzero for v != 0): Ott's split is not DT's first law",
   (heat_Ott - heat_DT - gam*v**2*dM).simplify_full() == 0)
ok("Ott's temperature gamma T0 integrates Ott's heat (internally consistent, different split)",
   (heat_Ott/dS - gam*T0).simplify_full() == 0)
# Landsberg's invariant T0 is the scalar 1/|beta|, which DT also has ([T5]).
print("  => DT: frame temperature T0 phi (Planck-Einstein) for DT's heat; invariant T0 = 1/|beta|")
print("     (Landsberg's quantity); Ott corresponds to a heat-work split DT's first law does not make.")

print("\n" + "=" * 72)
print("[T7] With pressure (Planck 1908): the result is unchanged")
print("=" * 72)
# Rest frame: U0, V0, P (P a scalar). H0 = U0 + P V0. Lab: V = V0 phi,
# p = gamma v H0, E = gamma H0 - P V. DT's work now includes P dV: heat = dE + P dV - v dp.
U0 = var('U0', domain='real')
H = U0 + P*V0
V = V0*phi
pP = gam*v*H
EP = gam*H - P*V
pairs = [(U0, dU0), (V0, dV0), (P, dP), (v, dv)]
heat_P = d(EP, pairs) + P*d(V, pairs) - v*d(pP, pairs)
resP = (heat_P - phi*(dU0 + P*dV0)).simplify_full()
ok("dE + P dV - F dx = phi (dU0 + P dV0) = phi dQ0; residual = %s" % resP, resP == 0)
print("  => T_lab = T0 phi with pressure too (P dV and the 4/3 momentum term included).")

print("\n" + "=" * 72)
print("[T8] What a thermometer sees (Costa-Matsas, Landsberg): no single reading")
print("=" * 72)
# Blackbody radiation at T0 seen by an observer moving at v: T(theta) = T0 phi/(1 - v cos th).
var('th', domain='real')
Tth = T0*phi/(1 - v*cos(th))
ok("transverse reading T(pi/2) = T0 phi (Planck-Einstein)",
   (Tth.subs(th=pi/2) - T0*phi).simplify_full() == 0)
ok("geometric mean of head-on and tail readings = T0 (Landsberg's invariant)",
   (sqrt(Tth.subs(th=0)*Tth.subs(th=pi)) - T0).simplify_full() == 0)
ok("head-on reading T0 sqrt((1+v)/(1-v)) exceeds T0 for v > 0 (Doppler, not Ott)",
   (Tth.subs(th=0) - T0*sqrt((1 + v)/(1 - v))).subs(v=1/2).simplify_full() == 0)
print("  => the spectrum is anisotropic, so a detector reading is not a temperature; the frame")
print("     temperature is defined by the first law, and DT's first law gives T0 phi.")

print("\nALL [T] PASS: cp1_rel_temperature")
