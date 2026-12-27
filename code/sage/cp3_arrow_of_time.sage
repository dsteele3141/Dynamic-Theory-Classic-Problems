# cp3_arrow_of_time.sage
# Classic problem 3: the arrow of time (Loschmidt's reversibility paradox, 1876).
#   Loschmidt: the microscopic equations are invariant under t -> -t, so for every trajectory
#   along which entropy rises there is a reversed one along which it falls. Where, then, does
#   the one-way second law come from?
#   Standard answer (Boltzmann; Penrose; Albert): coarse-grained entropy rises for typical
#   microstates FROM A LOW-ENTROPY START; the arrow comes from that boundary condition
#   (the "past hypothesis"), not from the dynamics.
#
# DT's placement (builds on arrow_of_time.sage, script 38, and T1.6): entropy = proper time =
# arc length (one object), and the second law dS >= 0 is the statement d tau >= 0.
# This script asks, with exact checks:
#   [A1] which DT inputs are even and which are odd under time reversal (Loschmidt's test);
#   [A2] whether one orientation, once chosen, is consistent everywhere (all observers,
#        all clocks of problems 1 and 2) -- i.e. whether DT has ONE arrow or several;
#   [A3] that the second law in DT's own variables (incl. Tolman temperatures) is an exact
#        sum of squares, so the arrow is the sign of a quadratic form;
#   [A4] a two-state H-theorem (exact);
#   [A5] a Kac ring (reversible, recurrent microdynamics) showing what the arrow needs:
#        a low-entropy start. DT does not supply it.
#
# Inputs:
#   context        - time-symmetric microdynamics (Hamiltonian; geodesic); 1+1 Minkowski
#                    (+,-) slice of the DT metric; problems 1-2 (phi = dtau/dt, Tolman).
#   identification - entropy = proper time = arc length (T1.6, SR-EM S3); DT first law
#                    dS = (dU - F dx)/phi.
#   premise        - the second law dS >= 0 (Williams' founding inequality) = the choice of
#                    time orientation of the entropy coordinate.
# Units c = 1.
from sage.all import *
import random


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 72)
print("[A1] Loschmidt's test: what is even and what is odd under time reversal")
print("=" * 72)
t, m = var('t m', domain='real')
assume(m > 0)
q = function('q')
# Newton/Hamilton: m q'' = -V'(q); the force -V'(q) depends on position only (T-even).
# Reversed trajectory qr(t) = q(-t).
qr = q(-t)
lhs_r = m*diff(qr, t, 2)
lhs_f = (m*diff(q(t), t, 2)).subs(t == -t)
ok("Newton's equation is T-even: m d^2/dt^2 q(-t) = [m q''](-t) (velocity flips, acceleration does not).",
   (lhs_r - lhs_f).simplify_full() == 0)
ok("velocity is T-odd: d/dt q(-t) = -[q'](-t).",
   (diff(qr, t) + diff(q(t), t).subs(t == -t)).simplify_full() == 0)

# DT line element on the (t, x) slice, signature (+,-): ds^2 = dt^2 - dx^2. Even in (dt, dx).
dt_, dx_ = var('dt_ dx_', domain='real')
ds2 = dt_**2 - dx_**2
ok("the DT line element (+,-) is T-even: ds^2(-dt, -dx) = ds^2(dt, dx).",
   (ds2.subs({dt_: -dt_, dx_: -dx_}) - ds2).simplify_full() == 0)

# phi = sqrt(1 - v^2) is even in v: the clock rate is T-even.
v = var('v', domain='real')
assume(v > -1, v < 1)
phi = sqrt(1 - v**2)
ok("the clock factor phi(v) = dtau/dt is T-even: phi(-v) = phi(v).",
   (phi.subs(v == -v) - phi).simplify_full() == 0)

# DT first law dS = (dU - F dx)/phi: reversing a process flips dU and dx; F = dp/dt is even
# (p odd, t odd); phi even. So dS is T-ODD: Loschmidt's reversed process has dS < 0.
dU, F, dx = var('dU F dx', domain='real')
dS = (dU - F*dx)/phi
dS_rev = ((-dU) - F*(-dx))/phi.subs(v == -v)
ok("the DT first law is T-odd: reversing a process sends dS -> -dS.",
   (dS_rev + dS).simplify_full() == 0)
# Clausius entropy production sigma = dS - dQ/T (dQ odd, T even): also T-odd.
dQ, T = var('dQ T', domain='real')
sigma = dS - dQ/T
sigma_rev = dS_rev - (-dQ)/T
ok("entropy production sigma = dS - dQ/T is T-odd: the second law sigma >= 0 is the ONLY "
   "T-odd input.", (sigma_rev + sigma).simplify_full() == 0)
print("  => DT's dynamics (metric, geodesics, Newton) are T-symmetric, as Loschmidt requires;")
print("     the arrow sits in one place: the sign of the entropy (= proper-time) increment.")

print()
print("=" * 72)
print("[A2] One orientation, everywhere: observers and clocks agree (one arrow, not several)")
print("=" * 72)
A, B, eta, zeta, th = var('A B eta zeta th', domain='real')
assume(A > 0, B > 0)
# future-directed timelike vectors on the (+,-) slice: A (cosh eta, sinh eta), A > 0
U = vector([A*cosh(eta), A*sinh(eta)])
W = vector([B*cosh(zeta), B*sinh(zeta)])
dot = lambda a, b: a[0]*b[0] - a[1]*b[1]
ok("two future-directed timelike vectors have positive product: u.w = A B cosh(eta - zeta) > 0.",
   (dot(U, W) - A*B*cosh(eta - zeta)).simplify_full() == 0)
Ssum = U + W
ok("their sum is future timelike: |u+w|^2 = A^2 + B^2 + 2AB cosh(eta - zeta) > 0 "
   "(the future cone is convex, so entropy increments ADD with one sign).",
   (dot(Ssum, Ssum) - (A**2 + B**2 + 2*A*B*cosh(eta - zeta))).simplify_full() == 0)
# orthochronous boost by rapidity th: time component A cosh(eta + th) > 0
Lb = matrix([[cosh(th), sinh(th)], [sinh(th), cosh(th)]])
Ub = Lb*U
ok("an (orthochronous) boost keeps the time component positive: A cosh(eta + th) > 0, so "
   "every inertial observer agrees which way entropy grows (S is a scalar, problem 1).",
   (Ub[0] - A*cosh(eta + th)).simplify_full() == 0 and
   (dot(Ub, Ub) - dot(U, U)).simplify_full() == 0)
# all clocks of problems 1-2 run forward: dtau/dt = phi > 0 (motion), sqrt(g00) > 0 (gravity,
# outside horizons), product for rotation. Each multiplies a positive rest increment by a
# positive factor: same sign.
g00 = var('g00', domain='positive')
ok("problems 1-2 clocks are positive factors: phi(v) > 0 for |v| < 1 and sqrt(g00) > 0, so "
   "local and remote entropy increments have the SAME sign.",
   bool(phi.subs(v == 9/10) > 0) and bool(phi.subs(v == -99/100) > 0) and
   bool(sqrt(g00).subs(g00 == 1/10**6) > 0))
# Tolman (problem 2): dQ_inf = sqrt(g00) dQ_loc, T_inf = sqrt(g00) T_loc => dS unchanged.
dQl, Tl = var('dQl Tl', domain='positive')
ok("Tolman bookkeeping leaves the entropy increment unchanged: "
   "(sqrt(g00) dQ_loc)/(sqrt(g00) T_loc) = dQ_loc/T_loc.",
   ((sqrt(g00)*dQl)/(sqrt(g00)*Tl) - dQl/Tl).simplify_full() == 0)

print()
print("=" * 72)
print("[A3] The second law in DT variables is a sum of squares (the arrow = a sign)")
print("=" * 72)
k, T1, T2, a1, a2 = var('k T1 T2 a1 a2', domain='positive')
# Two bodies, conductance k > 0 (Fourier/Newton): heat into body 2: dQ/dt = k (T1 - T2).
Qdot = k*(T1 - T2)
sig_dot = Qdot*(1/T2 - 1/T1)
ok("heat conduction: dS/dt = k (T1 - T2)^2/(T1 T2) >= 0 exactly.",
   (sig_dot - k*(T1 - T2)**2/(T1*T2)).simplify_full() == 0)
# same at different heights with redshift factors a_i = sqrt(g00_i): the law uses Tolman
# temperatures T~_i = a_i T_i (problem 2) and Killing heat.
Tt1, Tt2 = a1*T1, a2*T2
sig_tol = k*(Tt1 - Tt2)*(1/Tt2 - 1/Tt1)
ok("in a gravitational field the same square appears in Tolman temperatures: "
   "k (a1T1 - a2T2)^2/(a1T1 a2T2) >= 0 (problem 2's equilibrium is its zero).",
   (sig_tol - k*(Tt1 - Tt2)**2/(Tt1*Tt2)).simplify_full() == 0)
ok("reversing the process (k -> -k, the Loschmidt partner) gives dS/dt <= 0: the law is "
   "the choice of sign of k, i.e. of time orientation.",
   (sig_dot.subs(k == -k) + sig_dot).simplify_full() == 0)

print()
print("=" * 72)
print("[A4] An exact H-theorem (two-state relaxation)")
print("=" * 72)
p, pi_, r = var('p pi_ r', domain='positive')
assume(p < 1, pi_ < 1)
# master equation dp/dt = -r (p - pi); relative entropy D = p ln(p/pi) + (1-p) ln((1-p)/(1-pi))
D = p*log(p/pi_) + (1 - p)*log((1 - p)/(1 - pi_))
pdot = -r*(p - pi_)
Ddot = diff(D, p)*pdot
logodds = log(p/(1 - p)) - log(pi_/(1 - pi_))
ok("dD/dt = -r (p - pi) [logit p - logit pi] (exact).",
   (Ddot + r*(p - pi_)*logodds).expand_log(algorithm='all').simplify_full() == 0)
# logit is strictly increasing, so (p - pi) and the bracket share a sign: dD/dt <= 0.
ok("logit is strictly increasing (d/dp logit p = 1/(p(1-p)) > 0), so dD/dt <= 0: the "
   "H-function falls monotonically.",
   (diff(log(p/(1 - p)), p) - 1/(p*(1 - p))).simplify_full() == 0)
samples = [(QQ(1)/10, QQ(1)/2), (QQ(9)/10, QQ(1)/3), (QQ(1)/3, QQ(1)/3), (QQ(1)/5, QQ(4)/5)]
ok("numerical spot checks of dD/dt <= 0 (equality only at p = pi).",
   all(bool(N(Ddot.subs({p: a, pi_: b, r: 1})) <= 0) for (a, b) in samples) and
   N(Ddot.subs({p: QQ(1)/3, pi_: QQ(1)/3, r: 1})) == 0)
print("  The H-theorem needs the master equation, itself coarse-grained (Stosszahlansatz);")
print("  the reversible microdynamics behind it is tested next.")

print()
print("=" * 72)
print("[A5] Kac ring: reversible, recurrent microdynamics; the arrow needs a low-entropy start")
print("=" * 72)
Nn, mk = int(400), int(41)                # sites, marked edges (odd, so t = N flips every colour)
random.seed(int(20261130))
markers = set(random.sample(range(Nn), mk))


def step(state, fwd=True):
    """ball at site i moves to i+1 (fwd) or i-1 (back); crossing a marked edge flips it.
    edge e joins site e and e+1."""
    new = [0]*Nn
    for i in range(Nn):
        if fwd:
            j = (i + 1) % Nn
            new[j] = (state[i] + (1 if i in markers else 0)) % 2
        else:
            j = (i - 1) % Nn
            new[j] = (state[i] + (1 if j in markers else 0)) % 2
    return new


def Scg(state):
    """coarse-grained (Boltzmann) entropy per ball, in units of ln 2 (max 1)."""
    f = sum(state)/float(Nn)
    if f in (0.0, 1.0):
        return 0.0
    return float(-(f*log(f) + (1 - f)*log(1 - f))/log(2))


low = [0]*Nn                                     # all white: S = 0 (the "past")
traj = [low]
for _ in range(2*Nn):
    traj.append(step(traj[-1]))
S = [Scg(s) for s in traj]
print("  S(t)/S_max at t = 0, 5, 10, 20, 50, 100, 200: " +
      ", ".join("%.3f" % S[i] for i in (0, 5, 10, 20, 50, 100, 200)))
ok("from a low-entropy start, coarse-grained S rises to near maximum (S(50) > 0.95 S_max).",
   S[50] > 0.95 and S[0] == 0.0)
# exact reversibility: run n forward then n backward
n0 = 60
back = traj[n0]
for _ in range(n0):
    back = step(back, fwd=False)
ok("the microdynamics is exactly reversible: %d steps forward then %d back returns the start."
   % (n0, n0), back == low)
# Loschmidt's reversal: reversed run from t = n0 makes S FALL to 0
rev = traj[n0]
Srev = [Scg(rev)]
for _ in range(n0):
    rev = step(rev, fwd=False)
    Srev.append(Scg(rev))
ok("Loschmidt's reversed run exists: S falls from %.3f to %.3f (anti-second-law history)."
   % (Srev[0], Srev[-1]), Srev[0] > 0.95 and Srev[-1] == 0.0)
# Poincare recurrence: after N steps each ball crossed every marker once (odd: all flipped);
# after 2N steps the state recurs.
ok("recurrence: at t = N every colour has flipped (m odd) so S = 0 again; at t = 2N the "
   "exact start recurs.", traj[Nn] == [1]*Nn and traj[2*Nn] == low and S[Nn] == 0.0)
# typical (maximum-entropy) start: no arrow at all
random.seed(int(7))
typ = [random.randint(int(0), int(1)) for _ in range(Nn)]
St, s = [], typ
for _ in range(Nn//2):
    St.append(Scg(s))
    s = step(s)
ok("from a TYPICAL start S stays near maximum (min over t < N/2 is %.3f > 0.95): with no "
   "low-entropy boundary there is no arrow." % min(St), min(St) > 0.95)

print()
print("=" * 72)
print("[A6] What DT does and does not supply")
print("=" * 72)
print("  Supplies: ONE T-odd input (the sign of dS = dtau) in otherwise T-even equations [A1];")
print("  one orientation shared by every observer and every clock of problems 1-2 [A2]; a")
print("  second law that is an exact square in DT variables, gravity included [A3, A4].")
print("  Does not supply: the low-entropy boundary condition [A5]. Identifying entropy with")
print("  proper time turns the past hypothesis into 'the entropy coordinate has a low end';")
print("  the non-singular DT cosmology (script 37) removes t = 0 but not the low-S start.")
print("  [NOTE] the ORIGIN of the low-entropy past stays open (caveat, not a verified claim).")

print()
print("-" * 72)
print("VERDICT")
print("-" * 72)
print("Loschmidt's paradox is answered in DT as in statistical mechanics: the dynamics is")
print("T-symmetric and the arrow comes from a low-entropy start, which DT does not derive.")
print("What DT adds is placement: the arrow is a single sign (the orientation of the entropy")
print("= proper-time coordinate), shared by all observers and all clocks, so the thermodynamic")
print("and temporal arrows are one arrow rather than several needing alignment.")
print("=" * 72)
print("CP3 COMPLETE.")
