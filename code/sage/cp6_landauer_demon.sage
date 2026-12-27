#!/usr/bin/env sage
# cp6_landauer_demon - classic problem 6: Maxwell's demon and Landauer's principle
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980): the first law dU = phi dS + F.dx
#   and the second law dS >= 0 (entropy = proper time). Problems 1-3 of this series:
#   T = T0 phi (Planck-Einstein, cp1), T sqrt(g00) = const (Tolman, cp2), one arrow (cp3).
#   DT-FEP Paper A, recovery-spine row 3: kT F[q] = G[q] - F_eq, F(p) - F_eq = kT KL(p || p_eq).
# Context (standard): Szilard (1929), Landauer (1961), Bennett (1982), Sagawa-Ueda (2008),
#   Berut et al. (2012, colloidal bit erasure).
#
# Inputs:
#   context        - stochastic thermodynamics as recovered in Paper A (Gibbs non-equilibrium
#                    free energy); ideal one-molecule gas (Szilard).
#   identification - entropy = proper time (a Lorentz scalar), so the entropy of a bit, k ln 2,
#                    is the same for every observer.
#   premise        - second law dS >= 0 (problem 3 orientation).
#   context        - problems 1-2: T and heat transform by phi (motion) and sqrt(g00) (gravity).
#
# Results:
#   [L1] Szilard engine: isothermal expansion V/2 -> V gives W = kT ln 2 per bit.
#   [L2] Landauer: F(p) - F_eq = kT KL(p || pi) (exact, two-state); resetting a fair bit costs
#        W >= kT ln 2; a stepwise protocol has W_N - DeltaF = kT sum KL(pi_{k-1} || pi_k) >= 0,
#        decreasing to 0 as N grows.
#   [L3] Noisy demon (error eps): extracted work is at most kT I(X;Y) = kT (ln 2 - H(eps)),
#        attained; erasing the demon's memory costs >= kT H(Y) = kT ln 2 >= kT I: no net gain
#        (Bennett), equality only at eps = 0.
#   [L4] Motion: with problem 1's rule (Q and T both scale by phi) the Landauer margin
#        Q - kT ln 2 scales by phi > 0, so the bound holds in every frame; a mixed rule breaks it.
#   [L5] Gravity: a Szilard engine low down + erasure high up nets k ln2 (T_b N_b - T_t N_t)/N_t
#        at the top: zero iff Tolman (problem 2). Uniform local T would make a demon engine.
#   [L6] Numbers: kT ln 2 = 2.87e-21 J = 17.9 meV at 300 K.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


def logzero(e):
    e = SR(e)
    return bool(e.expand_log(algorithm='all').simplify_full() == 0 or
                e.simplify_log().simplify_full() == 0)


print("=" * 70)
print("cp6_landauer_demon.sage  (classic problem 6)")
print("=" * 70)

k, T, V = var('k T V', domain='positive')

# ---------------------------------------------------------------------------
print("\n[L1] Szilard engine")
Vp = var('Vp', domain='positive')
W1 = integrate(k * T / Vp, Vp, V / 2, V)
ok("one-molecule gas, isothermal V/2 -> V: W = kT ln 2", logzero(W1 - k * T * log(2)))
ok("the gas gains entropy W/T = k ln 2 = entropy of one bit (2 equiprobable states)",
   logzero(W1 / T - k * log(2)))

# ---------------------------------------------------------------------------
print("\n[L2] Landauer: non-equilibrium free energy and erasure")
p, E0 = var('p E0', domain='real')
z0, z1 = var('z0 z1', domain='positive')     # Boltzmann factors exp(-E_i/kT)
assume(p > 0, p < 1)
Z = z0 + z1
pi0, pi1 = z0 / Z, z1 / Z
U = (1 - p) * (-k * T * log(z0)) + p * (-k * T * log(z1))
H = -(1 - p) * log(1 - p) - p * log(p)
Fneq = U - k * T * H
Feq = -k * T * log(Z)
KL = (1 - p) * log((1 - p) / pi0) + p * log(p / pi1)
ok("F(p) - F_eq = kT KL(p || pi) (Gibbs non-equilibrium free energy; Paper A row 3)",
   logzero(Fneq - Feq - k * T * KL))
Fdeg = ((1 - p) * E0 + p * E0) - k * T * H
ok("degenerate bit: resetting p -> 0 changes F by kT H(p); fair bit: kT ln 2",
   logzero(E0 - Fdeg.subs(p=1/2) - k * T * log(2)) and
   logzero((E0 - Fdeg) - k * T * H))

# one sudden quench E1: a -> b at fixed occupation, then relaxation
aa, bb = var('aa bb', domain='real')
pa = 1 / (1 + exp(aa / (k * T)))            # E0 = 0
pb = 1 / (1 + exp(bb / (k * T)))
Wq = pa * (bb - aa)
dF = -k * T * log(1 + exp(-bb / (k * T))) + k * T * log(1 + exp(-aa / (k * T)))
KLq = (1 - pa) * log((1 - pa) / (1 - pb)) + pa * log(pa / pb)
ok("sudden quench: W - DeltaF = kT KL(pi_a || pi_b) >= 0 (dissipated on relaxation)",
   logzero(Wq - dF - k * T * KLq))

# N-step erasure protocol: raise E1 from 0 to Emax in N steps (kT = 1)


def protocol(N, Emax):
    Es = [Emax * j / N for j in range(N + 1)]
    pe = lambda e: 1 / (1 + exp(e))
    W = sum(pe(Es[j - 1]) * (Es[j] - Es[j - 1]) for j in range(1, N + 1))
    dFt = -log(1 + exp(-Emax)) + log(2)
    diss = sum(pe(Es[j - 1]) * log(pe(Es[j - 1]) / pe(Es[j]))
               + (1 - pe(Es[j - 1])) * log((1 - pe(Es[j - 1])) / (1 - pe(Es[j])))
               for j in range(1, N + 1))
    return RR(W), RR(dFt), RR(diss)


rows = [(N,) + protocol(N, 20) for N in [1, 4, 16, 64, 256]]
for N, W, dFt, diss in rows:
    print("  N = %4d: W = %.5f kT, DeltaF = %.5f kT, W - DeltaF = %.5f, kT sum KL = %.5f"
          % (N, W, dFt, W - dFt, diss))
ok("every N: W_N - DeltaF = kT sum_k KL (to 1e-10)",
   all(abs((W - dFt) - diss) < 1e-10 for N, W, dFt, diss in rows))
ok("W_N decreases with N and approaches DeltaF = ln 2 - ln(1 + e^-20) ~ kT ln 2",
   all(rows[i][1] > rows[i + 1][1] for i in range(len(rows) - 1)) and
   rows[-1][1] - rows[-1][2] < 0.05 and abs(rows[-1][2] - RR(log(2))) < 1e-8)

# ---------------------------------------------------------------------------
print("\n[L3] Noisy demon: Sagawa-Ueda bound and Bennett's resolution")
eps, qq = var('eps qq', domain='positive')
assume(eps < 1, qq < 1)
Heps = -eps * log(eps) - (1 - eps) * log(1 - eps)
Wsz = k * T * ((1 - eps) * log(2 * qq) + eps * log(2 * (1 - qq)))   # partition moved to qq
ok("optimal partition qq = 1 - eps (dW/dqq = 0 there)",
   zero(diff(Wsz, qq).subs(qq=1 - eps)))
ok("maximum extracted work = kT (ln 2 - H(eps)) = kT I(X;Y)",
   logzero(Wsz.subs(qq=1 - eps) - k * T * (log(2) - Heps)))
ok("concave in qq (second derivative < 0): it is the maximum",
   bool(diff(Wsz, qq, 2).simplify_full() < 0) or
   zero(diff(Wsz, qq, 2) + k * T * ((1 - eps) / qq**2 + eps / (1 - qq)**2)))
net = k * T * (log(2) - Heps) - k * T * log(2)        # extract kT I, erase Y (fair) at kT ln 2
ok("cycle net work = -kT H(eps) <= 0: no gain from the demon",
   logzero(net + k * T * Heps))
ok("H(eps) > 0 for 0 < eps < 1 (e.g. eps = 0.1: %.4f nats); = 0 only at eps -> 0"
   % Heps.subs(eps=0.1).n(),
   Heps.subs(eps=0.1).n() > 0 and limit(Heps, eps=0, dir='+') == 0)

# ---------------------------------------------------------------------------
print("\n[L4] Moving memory: Landauer in every frame with problem 1's rule")
Q0, T0, v = var('Q0 T0 v', domain='positive')
phi = sqrt(1 - v**2)
margin0 = Q0 - k * T0 * log(2)
ok("Planck-Einstein (Q = Q0 phi, T = T0 phi): margin = phi * rest margin (sign kept)",
   zero((Q0 * phi - k * T0 * phi * log(2)) - phi * margin0))
mixed = (Q0 * phi - k * (T0 / phi) * log(2)).subs(Q0=k * T0 * log(2)).subs(v=0.6, k=1, T0=1)
ok("CONTROL: mixed rule (Q by phi, T by 1/phi) breaks a saturated bound (margin %.4f < 0)"
   % mixed.n(), mixed.n() < 0)

# ---------------------------------------------------------------------------
print("\n[L5] Gravity: Szilard low, erase high")
Nb, Nt, Tb, Tt, Tinf = var('Nb Nt Tb Tt Tinf', domain='positive')   # lapse sqrt(g00)
lifted = k * Tb * log(2) * Nb / Nt         # work kT_b ln2 at the bottom, raised to the top
netgrav = lifted - k * Tt * log(2)
ok("net at the top = k ln2 (T_b N_b - T_t N_t)/N_t",
   zero(netgrav - k * log(2) * (Tb * Nb - Tt * Nt) / Nt))
ok("Tolman (T N = T_inf at both): net = 0, no engine",
   zero(netgrav.subs(Tb=Tinf / Nb, Tt=Tinf / Nt)))
rev = k * T * log(2) * Nt / Nb - k * T * log(2)   # uniform T: extract high, lower, erase low
ok("CONTROL: uniform local T, reversed cycle nets kT ln2 (N_t/N_b - 1) > 0 (N_b = 0.9, N_t = 1)",
   rev.subs(Nb=0.9, Nt=1, k=1, T=1).n() > 0)

# ---------------------------------------------------------------------------
print("\n[L6] Numbers")
kB = 1.380649e-23
eV = 1.602176634e-19
L300 = kB * 300 * log(2).n()
print("  kT ln 2 at 300 K = %.4e J = %.2f meV; at 2.725 K (CMB) = %.3e J"
      % (L300, 1e3 * L300 / eV, kB * 2.725 * log(2).n()))
ok("kT ln 2 at 300 K = 2.87e-21 J (17.9 meV)",
   abs(L300 - 2.871e-21) < 0.002e-21 and abs(1e3 * L300 / eV - 17.92) < 0.01)

print("\nAll checks passed.")
