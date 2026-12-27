#!/usr/bin/env sage
# cp9_problem_of_time - classic problem 9: the problem of time
#
# Source (primary): cp1_rel_temperature.sage / cp2_tolman_unruh.sage (DT's one temperature rule:
#   T_remote = T_proper x dtau/dt, Planck-Einstein for motion, Tolman for gravity, Unruh for
#   acceleration); cp3_arrow_of_time.sage (one arrow = the sign of dS = dtau); GR-SM (u4 = 0
#   recovers the Einstein equations); CP4 source (the DT action delta int gamma ds = 0).
# Context (standard): canonical GR and minisuperspace (DeWitt 1967); Schutz perfect-fluid
#   formalism (Schutz 1970, 1971) and its clock (Lapchinskii & Rubakov 1977); thermal time
#   hypothesis (Connes & Rovelli 1994); Bisognano-Wichmann (1975, 1976); Tolman via thermal time
#   (Rovelli & Smerlak 2011).
#
# Inputs:
#   context        - reparametrisation-invariant actions; FRW minisuperspace; Schutz fluid clock.
#   identification - DT's temperature rule T_remote = T_proper dtau/dt (problems 1-2) and
#                    entropy = proper time (problem 3).
#   premise        - the thermal time hypothesis: the physical time flow is the modular flow of
#                    the state (Connes-Rovelli). Adopted, not derived.
#
# Results:
#   [P1] The problem: a reparametrisation-invariant action has canonical Hamiltonian
#        identically zero (Euler); for the particle, for DT's 5D particle (delta int gamma ds) and
#        for FRW minisuperspace H = N C with C = 0 the lapse equation: Wheeler-DeWitt C Psi = 0
#        has no time derivative. DT has the frozen formalism too.
#   [P2] A thermodynamic clock unfreezes it: with a Schutz fluid (energy p_T / a^(3w)) the
#        constraint is linear in p_T, so it becomes a Schrodinger equation in the fluid time T;
#        dT/dt = N a^(-3w) (dust: cosmic time; radiation: conformal time); classical a ~ eta
#        (radiation), a ~ t^(2/3) (dust); closed radiation universe: H_a = oscillator, ground
#        level 3/2 with Psi(0) = 0.
#   [P3] Thermal time: for a Gibbs state the modular flow rho^(is) A rho^(-is) is Heisenberg
#        evolution at t = -beta s (exact, generic 3-level system); its generator K = -ln rho has
#        <K> = S (von Neumann); KMS holds; the sign of beta orients the flow.
#   [P4] DT's rule makes thermal time a scalar: ds = k T dtau / hbar is the same for every observer
#        exactly with the Planck-Einstein rule (problem 1), not with Ott's; in gravity it gives
#        Tolman (thermal time = Killing time); for the Rindler wedge Bisognano-Wichmann gives
#        Unruh; for radiation in FRW thermal time = conformal time = [P2]'s clock.
#   [P5] Numbers: hbar/kT = 2.80e-12 s for the CMB (2.7255 K), 2.55e-14 s at 300 K.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    """Symbolic zero; if Maxima cannot merge logs/exponentials, fall back to exact-free numeric
    evaluation at three random points with positive real values (all variables here are real)."""
    e = SR(e)
    if bool(e.simplify_full() == 0):
        return True
    vs = e.variables()
    if not vs:
        return False
    import random
    random.seed(int(9))
    for _ in range(3):
        sub = {x: QQ(random.randint(11, 29)) / 10 for x in vs}
        val = CC(e.subs(sub).n(80))
        if abs(val) > 1e-15:
            return False
    return True


print("=" * 70)
print("cp9_problem_of_time.sage  (classic problem 9)")
print("=" * 70)

# ---------------------------------------------------------------------------
print("\n[P1] The frozen formalism: reparametrisation invariance => H = 0")
m, g_, td, xd, x4d = var("m gamma_ td xd x4d")
assume(td > 0); assume(td ** 2 - xd ** 2 - x4d ** 2 > 0)
L4 = -m * sqrt(td ** 2 - xd ** 2)
H4 = td * diff(L4, td) + xd * diff(L4, xd) - L4
ok("relativistic particle: H = p.qdot - L = 0 identically", zero(H4))
pt, px = diff(L4, td), diff(L4, xd)
ok("constraint p_t^2 - p_x^2 = m^2 (the only content left)", zero(pt ** 2 - px ** 2 - m ** 2))
L5 = -g_ * sqrt(td ** 2 - xd ** 2 - x4d ** 2)       # DT: delta int gamma ds, g44 = -1
H5 = td * diff(L5, td) + xd * diff(L5, xd) + x4d * diff(L5, x4d) - L5
p5 = [diff(L5, v) for v in (td, xd, x4d)]
ok("DT 5D particle (delta int gamma ds): H = 0 too; constraint p_t^2 - p_x^2 - p_4^2 = gamma^2",
   zero(H5) and zero(p5[0] ** 2 - p5[1] ** 2 - p5[2] ** 2 - g_ ** 2))
# FRW minisuperspace (units 4 pi G / 3 = 1 absorbed), lapse N, scalar field phi
a, N, ad, phd, k, V = var("a N ad phd k V")
assume(a > 0); assume(N > 0)
Lg = -a * ad ** 2 / (2 * N) + a ** 3 * phd ** 2 / (2 * N) - N * a ** 3 * V + N * k * a / 2
pa, pph = diff(Lg, ad), diff(Lg, phd)
Hg = ad * pa + phd * pph - Lg
C = -pa ** 2 / (2 * a) + pph ** 2 / (2 * a ** 3) + a ** 3 * V - k * a / 2
ok("FRW minisuperspace: H = N C with C = -p_a^2/2a + p_phi^2/2a^3 + a^3 V - k a/2", zero(Hg - N * C))
ok("the lapse equation dL/dN = 0 is C = 0: H vanishes on shell (Wheeler-DeWitt C Psi = 0, no d/dt)",
   zero(diff(Lg, N) + C))

# ---------------------------------------------------------------------------
print("\n[P2] A thermodynamic clock: Schutz fluid, H = N (-p_a^2/2a - k a/2 + p_T / a^(3w))")
w, pA, pT = var("w pA pT")
Cf = -pA ** 2 / (2 * a) - k * a / 2 + pT / a ** (3 * w)
ok("constraint is LINEAR in p_T: with p_T = -i d/dT, i d/dT' Psi = H_a Psi in the time T' = -T (Schrodinger)",
   diff(Cf, pT, 2) == 0 and diff(Cf, pT) != 0)
ok("dT/dt = dH/dp_T = N a^(-3w): N = a^(3w) makes T the clock, up to its direction (dust: cosmic time, radiation: conformal)",
   zero(diff(N * Cf, pT) - N * a ** (-3 * w)))
# radiation, flat, N = a (conformal time eta)
c0, c1, eta, t = var("c0 c1 eta t")
Hrad = (a * Cf).subs(w=1/3, k=0)                    # = -pA^2/2 + pT
ok("radiation, N = a: H = -p_a^2/2 + p_T", zero(Hrad - (-pA ** 2 / 2 + pT)))
ok("Hamilton: a' = -p_a, p_a' = 0 => a = c1 eta + c0 (radiation: linear in conformal time)",
   zero(diff(Hrad, pA) + pA) and diff(Hrad, a) == 0)
# dust, flat, N = 1: a' = -p_a/a, p_a' = -dH/da
Hdust = Cf.subs(w=0, k=0)
af = 3 ** (2/3) * c1 * t ** (2/3)
paf = -af * diff(af, t)
eq_a = diff(af, t) - diff(Hdust, pA).subs(pA=paf, a=af)
eq_p = diff(paf, t) + diff(Hdust, a).subs(pA=paf, a=af)
ok("dust, N = 1: a = const t^(2/3) solves Hamilton's equations (cosmic time)",
   zero(eq_a) and zero(eq_p))
pT_shell = paf ** 2 / (2 * af)                     # from C = 0
ok("on shell p_T = p_a^2/2a is constant in t (the fluid clock's conserved energy) and positive",
   zero(diff(pT_shell, t)) and bool(pT_shell.subs(c1=1, t=1) > 0))
# closed radiation universe: H_a = p_a^2/2 + a^2/2 (oscillator on a > 0)
psi = a * exp(-a ** 2 / 2)
Ha_psi = -diff(psi, a, 2) / 2 + a ** 2 * psi / 2
ok("closed radiation universe: H_a = oscillator; Psi = a e^(-a^2/2) has level 3/2 and Psi(0) = 0",
   zero(Ha_psi - (3/2) * psi) and psi.subs(a=0) == 0)

# ---------------------------------------------------------------------------
print("\n[P3] Thermal time (Connes-Rovelli): modular flow of a Gibbs state")
E = var("E1 E2 E3")
be, s, tt = var("beta s tt")
assume(be > 0)
A = matrix(SR, 3, 3, var(" ".join("A%d%d" % (i, j) for i in range(3) for j in range(3))))
Z = sum(exp(-be * e) for e in E)
p = [exp(-be * e) / Z for e in E]
rho_is = diagonal_matrix([exp(I * s * log(pi_)) for pi_ in p])
rho_mis = diagonal_matrix([exp(-I * s * log(pi_)) for pi_ in p])
U = lambda tm: diagonal_matrix([exp(I * e * tm) for e in E])
sigma = rho_is * A * rho_mis
alpha = U(-be * s) * A * U(be * s)
ok("modular flow rho^(is) A rho^(-is) = Heisenberg e^(iHt) A e^(-iHt) at t = -beta s (generic 3-level)",
   all(zero((sigma[i, j] - alpha[i, j]).simplify_log().canonicalize_radical()) or
       zero(sigma[i, j].simplify_full().simplify_log() - alpha[i, j]) for i in range(3) for j in range(3)))
K = [-log(pi_) for pi_ in p]
ok("modular generator K = -ln rho = beta H + ln Z", all(zero(K[i].simplify_log().expand_log() - be * E[i] - log(Z))
                                                         for i in range(3)))
S_vN = -sum(pi_ * log(pi_) for pi_ in p)
ok("<K> = S (von Neumann): the thermal clock is generated by the entropy operator",
   zero((sum(p[i] * K[i] for i in range(3)) - S_vN)))
# KMS, two-level: <A alpha_{t + i beta}(B)> = <alpha_t(B) A>
Ea, Eb = var("Ea Eb")
B2 = matrix(SR, 2, 2, var("B00 B01 B10 B11"))
A2 = matrix(SR, 2, 2, var("C00 C01 C10 C11"))
Z2 = exp(-be * Ea) + exp(-be * Eb)
r2 = diagonal_matrix([exp(-be * Ea) / Z2, exp(-be * Eb) / Z2])
U2 = lambda tm: diagonal_matrix([exp(I * Ea * tm), exp(I * Eb * tm)])
at = lambda X, tm: U2(tm) * X * U2(-tm)
lhs = (r2 * A2 * at(B2, tt + I * be)).trace()
rhs = (r2 * at(B2, tt) * A2).trace()
ok("KMS condition at inverse temperature beta (two-level)", zero(lhs - rhs))
print("  orientation: t = -beta s, so for T > 0 thermal time increases towards the future as s' = -s")

# ---------------------------------------------------------------------------
print("\n[P4] DT's temperature rule makes thermal time a scalar: ds = k T dtau / hbar")
v, T0, dtau = var("v T0 dtau")
assume(0 < v); assume(v < 1)
gam = 1 / sqrt(1 - v ** 2)
dt_lab = gam * dtau
T_PE, T_Ott = T0 / gam, T0 * gam
ok("motion: Planck-Einstein (DT, problem 1): T_lab dt_lab = T0 dtau (thermal time invariant)",
   zero(T_PE * dt_lab - T0 * dtau))
ok("Ott's rule fails: T_lab dt_lab = gamma^2 T0 dtau", zero(T_Ott * dt_lab - gam ** 2 * T0 * dtau)
   and not zero(T_Ott * dt_lab - T0 * dtau))
# gravity: static metric, g00(r); local proper time dtau = sqrt(g00) dt
g00 = function("g00")
r, Tinf, dtk = var("r Tinf dtk")
Tloc = Tinf / sqrt(g00(r))
ok("gravity: T_loc dtau_loc = T_inf dt_Killing for every r (thermal time = Killing time: Tolman)",
   zero(Tloc * sqrt(g00(r)) * dtk - Tinf * dtk))
Tl = function("Tl")
rate = Tl(r) * sqrt(g00(r))                         # thermal-time rate per Killing time
ok("conversely, d(rate)/dr = 0 <=> Tl'/Tl = -g00'/(2 g00): uniform thermal time is Tolman-Ehrenfest",
   zero(diff(rate, r) / rate - (diff(Tl(r), r) / Tl(r) + diff(g00(r), r) / (2 * g00(r)))))
# Unruh: Bisognano-Wichmann: modular flow of the wedge = boost of rapidity eta = 2 pi s
acc = var("acc")
eta_s = 2 * pi * s
tau_obs = eta_s / acc                                # uniformly accelerated observer
ok("Rindler wedge (Bisognano-Wichmann): ds/dtau = a/2pi, so kT/hbar = a/2pi: Unruh",
   zero(1 / diff(tau_obs, s) - acc / (2 * pi)))
# cosmology: radiation T = T0 a0/a, dt = a d(eta)
a0, deta = var("a0 deta")
ok("FRW radiation: k T dt/hbar = k T0 a0 d(eta)/hbar: thermal time = conformal time = [P2]'s clock",
   zero((T0 * a0 / a) * (a * deta) - T0 * a0 * deta))

# ---------------------------------------------------------------------------
print("\n[P5] Numbers")
hbar_over_k = 1.054571817e-34 / 1.380649e-23        # K s
t_cmb = hbar_over_k / 2.7255
t_300 = hbar_over_k / 300
print("  hbar/k = %.4e K s; hbar/kT: CMB %.3e s, 300 K %.3e s" % (hbar_over_k, t_cmb, t_300))
ok("one thermal-time unit: 2.80e-12 s (CMB), 2.55e-14 s (300 K)",
   abs(t_cmb - 2.80e-12) < 0.01e-12 and abs(t_300 - 2.55e-14) < 0.01e-14)

print("\nAll checks passed.")
