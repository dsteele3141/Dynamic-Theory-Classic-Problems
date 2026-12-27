# cp2_tolman_unruh.sage
# Classic problem 2: temperature in gravity and under acceleration.
#   Tolman-Ehrenfest (1930): in a static gravitational field, equilibrium has T sqrt(g00) = const
#   (and mu sqrt(g00) = const): deeper is hotter.
#   Unruh (1976): a uniformly accelerated observer in vacuum sees T = hbar a/(2 pi c k_B).
# DT reading: problem 1 (cp1_rel_temperature) found T_remote = T_proper x dtau/dt for motion.
# Here dtau/dt = sqrt(g00) for gravity, and Unruh is the Tolman law of a Rindler horizon.
#
# Inputs:
#   context        - GR-SM selected case: g_a4 = 0, g44 = -1, metric independent of x4, u4 = 0;
#                    static (or stationary) metrics with Killing vector xi; Euclidean regularity
#                    (as bh_hawking_routes [B1]).
#   identification - entropy is a scalar (arc length = entropy, SR-EM); DT's first law
#                    dS = (dU - F dx)/phi, heat measured locally; conserved (Killing) energy
#                    E_inf = sqrt(g00) E_local.
#   premise        - U = U(v) (fixes phi, SR-EM).
# DT signature (+,-,-,-,-). Units G = c = hbar = k_B = 1 except in the numbers of [U5].
from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


# ---------------------------------------------------------------------------------------------
print("=" * 72)
print("[U1] Tolman from maximum entropy at fixed conserved energy")
print("=" * 72)
# Static 5D metric in the selected case: ds^2 = f dt^2 - h dr^2 - r^2 dOmega^2 - dx4^2.
M5 = Manifold(5, 'M', structure='Lorentzian')
X.<t, r, th, ph, x4> = M5.chart(r't r:(0,+oo) th:(0,pi) ph:(0,2*pi) x4')
f = function('f')(r); hh = function('hh')(r)
g = M5.metric()
g[0, 0] = f
g[1, 1] = -hh
g[2, 2] = -r^2
g[3, 3] = -r^2*sin(th)^2
g[4, 4] = -1
xi = M5.vector_field(1, 0, 0, 0, 0, name='xi')          # d/dt
ok("d/dt is a Killing vector of the static black-string metric (L_xi g = 0)",
   all(g.lie_derivative(xi)[i, j].expr() == 0 for i in range(5) for j in range(5)))
ok("its norm is sqrt(g00) = sqrt(f) = dtau/dt of a static observer (x4 factor inert)",
   (g(xi, xi).expr() - f).simplify_full() == 0)
# Two cells at r1, r2 exchange a quantum of conserved energy dE_inf. Locally it is heat
# dE_loc = dE_inf/sqrt(f) (blueshift), and each cell's entropy changes by dE_loc/T_loc
# (DT first law in the cell's rest frame). Entropy is a scalar, so the totals add.
var('f1 f2 T1 T2 dEinf mu1 mu2 dN', domain='positive')
dS = dEinf/(sqrt(f1)*T1) - dEinf/(sqrt(f2)*T2)
sol = solve(dS == 0, T2)
ok("dS_total = 0 (equilibrium) iff T1 sqrt(g00_1) = T2 sqrt(g00_2)",
   len(sol) == 1 and (sol[0].rhs()*sqrt(f2) - T1*sqrt(f1)).simplify_full() == 0)
# dEinf > 0 flows from cell 2 into cell 1: entropy rises iff cell 1 has the lower T sqrt(f).
ok("heat flows toward lower T sqrt(g00), not lower T: dS > 0 for T1 sqrt(f1) = 1/2 < 1, "
   "dS < 0 for 3/2 > 1 (samples, f1 = 1/4, f2 = 1)",
   dS.subs(f1=1/4, f2=1, T1=1, T2=1, dEinf=1) > 0 and dS.subs(f1=1/4, f2=1, T1=3, T2=1, dEinf=1) < 0)
# Ehrenfest partner: exchanging particles dN carries energy and entropy; with
# dS_i = (dE_loc - mu_i dN)/T_i and T sqrt(f) uniform, equilibrium needs mu sqrt(f) uniform.
var('Tinf', domain='positive')
dSN = (-mu1*dN)/(Tinf/sqrt(f1)) - (-mu2*dN)/(Tinf/sqrt(f2))
solm = solve(dSN == 0, mu2)
ok("Ehrenfest: particle exchange in equilibrium iff mu1 sqrt(f1) = mu2 sqrt(f2)",
   len(solm) == 1 and (solm[0].rhs()*sqrt(f2) - mu1*sqrt(f1)).simplify_full() == 0)

# ---------------------------------------------------------------------------------------------
print("\n" + "=" * 72)
print("[U2] Independent route: heat has weight (hydrostatic equilibrium of a photon gas)")
print("=" * 72)
# Static equilibrium (TOV / div T = 0): P' = -(rho + P) (ln sqrt(f))'. Black-body gas:
# rho = a T^4, P = a T^4/3. Solve for T(r).
var('a0', domain='positive')
Tr = function('Tr')(r)
rho = a0*Tr^4; P = rho/3
eq = diff(P, r) + (rho + P)*diff(log(sqrt(f)), r)
# eq = (4/3) a0 T^3 (T' + T f'/(2f)): zero iff (T sqrt(f))' = 0
ok("hydrostatic equilibrium of radiation = (4/3) a T^3 sqrt(f)^-1 (T sqrt(f))'",
   (eq - (4/3)*a0*Tr^3/sqrt(f)*diff(Tr*sqrt(f), r)).simplify_full() == 0)
print("  => T sqrt(g00) = const: T = T_inf/sqrt(g00), the Tolman law, from 'heat has weight'")
# the same check derived from the 5D metric: div of the perfect-fluid T^{MN} vanishes
# for the t-at-rest fluid with T(r) = Tinf/sqrt(f) (x4 component identically zero).
u = M5.vector_field(1/sqrt(f), 0, 0, 0, 0)
ud = u.down(g)
Tl = Tinf/sqrt(f)
rhoT = a0*Tl^4; PT = rhoT/3
Tmn = (rhoT + PT)*(ud*ud) - PT*g                  # signature (+,-,-,-,-): T = (rho+P) u u - P g
nab = g.connection()
divT = nab(Tmn.up(g, 0))
dv = [sum(divT[k, j, k].expr() for k in range(5)).simplify_full() for j in range(5)]
ok("5D div T^M_N = 0 for the Tolman radiation profile on the black-string metric (all 5 comps)",
   all(e == 0 for e in dv))
# radiation that moves in three dimensions only (DT's bound modes): no stress along the mass axis, T_44 = 0
Tm3 = M5.tensor_field(0, 2, name='T3')
for i in range(5):
    for j in range(5):
        Tm3[i, j] = 0 if (i == 4 or j == 4) else Tmn[i, j].expr()
div3 = nab(Tm3.up(g, 0))
ok("the same with T_44 = 0 (three-dimensional radiation): all 5 components vanish",
   all(sum(div3[k, j, k].expr() for k in range(5)).simplify_full() == 0 for j in range(5)))
ok("weak field g00 = 1 + 2 Phi: T = T_inf (1 - Phi) to first order (deeper = hotter)",
   (taylor((Tinf/sqrt(1 + 2*var('Phi'))), var('Phi'), 0, 1) - Tinf*(1 - var('Phi'))).simplify_full() == 0)

# ---------------------------------------------------------------------------------------------
print("\n" + "=" * 72)
print("[U3] One rule with problem 1: T_remote = T_proper x dtau/dt")
print("=" * 72)
# Motion (cp1): T_lab = T0 phi(v), phi = dtau/dt. Gravity: T_inf = T_loc sqrt(g00), sqrt(g00) =
# dtau/dt. Rotation joins the two: rigid rotation at omega in flat space (selected case),
# ds^2 = dt^2 - dr^2 - r^2 dph^2 - dz^2 - dx4^2, equilibrium Killing vector xi = d_t + omega d_ph.
M5r = Manifold(5, 'Mr', structure='Lorentzian')
Y.<tt, rr, pp, zz, y4> = M5r.chart(r'tt rr:(0,+oo) pp:(0,2*pi) zz y4')
gr = M5r.metric()
gr[0, 0] = 1; gr[1, 1] = -1; gr[2, 2] = -rr^2; gr[3, 3] = -1
gr[4, 4] = -1
var('om', domain='positive')
xir = M5r.vector_field(1, 0, om, 0, 0)
ok("xi = d_t + omega d_ph is Killing (rigid rotation is an equilibrium flow)",
   all(gr.lie_derivative(xir)[i, j].expr() == 0 for i in range(5) for j in range(5)))
norm2 = gr(xir, xir).expr()
ok("|xi| = sqrt(1 - omega^2 r^2) = phi(v = omega r): the gravitational and motional factors coincide",
   (norm2 - (1 - om^2*rr^2)).simplify_full() == 0)
# Equilibrium beta^mu = xi^mu/T*: local (rest) temperature T_loc = T*/|xi| (Tolman in the rotating
# frame). In the inertial lab, cp1 gives T_lab = T_loc phi(omega r) = T*: UNIFORM.
var('Tstar', domain='positive')
Tloc = Tstar/sqrt(1 - om^2*rr^2)
Tplanck = Tloc*sqrt(1 - om^2*rr^2)
Tott = Tloc/sqrt(1 - om^2*rr^2)
ok("rotating body in equilibrium: Planck-Einstein lab temperature T_loc phi = T* is uniform in r",
   diff(Tplanck, rr).simplify_full() == 0)
ok("Ott's lab temperature T_loc/phi = T*/(1 - w^2 r^2) is NOT uniform in r",
   diff(Tott, rr).simplify_full() != 0)
print("  => with DT's cp1 answer a rotating body in equilibrium has one lab temperature: one rule,")
print("     T_remote = T_proper x dtau/dt, for motion, rotation and gravity.")

# ---------------------------------------------------------------------------------------------
print("\n" + "=" * 72)
print("[U4] Unruh = Tolman for a Rindler horizon (Euclidean regularity)")
print("=" * 72)
# Rindler black string: ds^2 = (alpha xi)^2 deta^2 - dxi^2 - dy^2 - dz^2 - dx4^2 (flat).
M5R = Manifold(5, 'MR', structure='Lorentzian')
Z.<eta, xx, yy, zr, w4> = M5R.chart(r'eta xx:(0,+oo) yy zr w4')
gR = M5R.metric()
var('al', domain='positive')
gR[0, 0] = (al*xx)^2; gR[1, 1] = -1; gR[2, 2] = -1; gR[3, 3] = -1
gR[4, 4] = -1
ok("Rindler black string is flat (Riemann = 0): no gravity, only acceleration",
   all(gR.riemann()[i, j, k, l].expr() == 0 for i in range(5) for j in range(5)
       for k in range(5) for l in range(5)))
# Proper acceleration of the static worldline xi = const: a = |grad ln sqrt(g00)| = 1/xi.
acc = diff(log(al*xx), xx)
ok("proper acceleration of the observer at xi is 1/xi", (acc - 1/xx).simplify_full() == 0)
# Euclidean eta = -i theta: dxi^2 + alpha^2 xi^2 dtheta^2 is a smooth plane iff alpha theta ~
# alpha theta + 2 pi, so the Killing temperature (conjugate to eta) is T_eta = alpha/(2 pi).
var('beta_E', domain='positive')
regular = solve(al*beta_E == 2*pi, beta_E)[0].rhs()
T_eta = 1/regular
ok("Euclidean regularity: period 2 pi/alpha, Killing temperature alpha/(2 pi)",
   (T_eta - al/(2*pi)).simplify_full() == 0)
T_loc_R = T_eta/sqrt(gR[0, 0].expr())
ok("Tolman ([U1]): local temperature = T_eta/sqrt(g00) = (1/xi)/(2 pi) = a/(2 pi): Unruh",
   (T_loc_R - acc/(2*pi)).simplify_full() == 0)

# ---------------------------------------------------------------------------------------------
print("\n" + "=" * 72)
print("[U5] Black-hole limit and numbers")
print("=" * 72)
# Schwarzschild black string f = 1 - 2M/r. Near r = 2M with proper distance rho:
# f ~ (kappa rho)^2, kappa = 1/(4M), i.e. Rindler with alpha = kappa: T_inf = kappa/(2 pi) = T_H.
var('Mb rho', domain='positive')
fS = 1 - 2*Mb/r
kap = diff(fS, r).subs(r=2*Mb)/2
ok("surface gravity kappa = f'(r_H)/2 = 1/(4M)", (kap - 1/(4*Mb)).simplify_full() == 0)
# r - 2M = kappa rho^2/... : leading order r = 2M + rho^2/(8M) gives f = (kappa rho)^2 + O(rho^4)
fnear = fS.subs(r=2*Mb + rho^2/(8*Mb))
ok("near horizon f = (kappa rho)^2 + O(rho^4): the Rindler form with alpha = kappa",
   (taylor(fnear, rho, 0, 2) - (kap*rho)^2).simplify_full() == 0)
TH = kap/(2*pi)
ok("Tolman local T = T_H/sqrt(f) -> T_H far away, and -> 1/(2 pi rho) = Unruh near the horizon",
   limit(TH/sqrt(fS), r=oo) == TH and
   (taylor(TH/(kap*rho), rho, 0, 0) - 1/(2*pi*rho)).simplify_full() == 0)
# Numbers (SI): Unruh at 1 g, and the Tolman gradient across 1 m at the Earth's surface.
hbar = 1.054571817e-34; cS = 2.99792458e8; kB = 1.380649e-23; gE = 9.80665
TU = hbar*gE/(2*pi.n()*cS*kB)
grad = gE/cS^2
print("  Unruh at 1 g: %.2e K;  Tolman dT/T per metre at Earth's surface: %.2e" % (TU, grad))
ok("Unruh at 1 g ~ 4e-20 K; Tolman gradient ~ 1.1e-16 per metre (both tiny)",
   3.5e-20 < TU < 4.5e-20 and 1.0e-16 < grad < 1.2e-16)

# ---------------------------------------------------------------------------------------------
print("\n" + "=" * 72)
print("[U6] DT: per ell of mass axis, inside u4 = 0")
print("=" * 72)
# Every metric above has g44 = -1, g_a4 = 0 and no x4 dependence: the Killing vectors have no x4
# component, the Euclidean period is that of the 4D section, and the Tolman/Unruh laws are the
# 4D ones for every slice x4 = const. Check: Christoffels with an x4 index vanish in all three.
for (gm, name) in [(g, 'static'), (gr, 'rotating'), (gR, 'Rindler')]:
    Gm = gm.christoffel_symbols(gm.domain().default_chart())
    ok("%s metric: all Gamma with an x4 index vanish (x4 inert, K_ab = 0)" % name,
       all(Gm[i, j, k].expr() == 0 for i in range(5) for j in range(5) for k in range(5)
           if 4 in (i, j, k)))
print("  => DT recovers Tolman-Ehrenfest and Unruh unchanged, per ell of mass axis. Relaxing")
print("     u4 = 0 needs x4-dependent geometry, excluded at horizons (bh_gregory_laflamme).")

print("\nALL [U] PASS: cp2_tolman_unruh")
