#!/usr/bin/env sage
# cp31_quantum_zeno - Classic problem 31: the quantum Zeno effect
#
# Source (primary): DT-Bayesian-plus bp2 (Luders = Bayes on a P != 0 record, priced kT KL),
#   bp3 (continuous measurement: unconditioned Belavkin = dephasing), bp13 (decoherence rate),
#   bp15 (einselection); cp27, cp29, cp30.
# Context (standard): Misra & Sudarshan, J. Math. Phys. 18, 756 (1977); Itano et al., PRA 41,
#   2295 (1990) (experiment); Facchi & Pascazio, J. Phys. A 41, 493001 (2008); Kofman &
#   Kurizki, Nature 405, 546 (2000) (anti-Zeno, not treated here); Lindblad dephasing.
#
# Inputs:
#   context        - the above; bp modules as cited.
#   identification - a measurement or environmental monitoring writes a record at P != 0;
#                    its rate Gamma is the P dial for this system (bp13).
#   ansatz         - a driven qubit, H = (Omega/2) sigma_x; records of sigma_z either as n
#                    projective measurements in time T (interval tau = T/n), or continuously as
#                    Lindblad dephasing at rate Gamma.
#
# Results:
#   [Z1] Discrete Zeno: survival after n records in time T is cos^(2n)(Omega T / 2n) -> 1.
#   [Z2] Continuous records (symbolic): the Bloch z-component obeys z'' + Gamma z' + Omega^2 z = 0,
#        a damped oscillator; the Liouvillian evolution matches its solution.
#   [Z3] The crossover of the ensemble is critical damping, Gamma = 2 Omega: complex
#        eigenvalues (oscillation) below, real ones (relaxation of the ensemble without
#        oscillation) above; the slow rate Omega^2/Gamma + Omega^4/Gamma^3 + ... -> 0
#        is the Zeno freeze.
#   [Z4] Discrete = continuous: the discrete leak rate is Omega^2 tau / 4 + ..., half the decay rate of z,
#        Omega^2 tau / 2 + ..., so Gamma = 2/tau.
#   [Z5] Price: the information written per unit time, h(sin^2(Omega tau/2))/tau, -> 0 as
#        tau -> 0: the frozen system keeps re-recording what is already known.
#   [Z6] Status ledger (print).

from sage.all import *
import numpy as np


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp31_quantum_zeno.sage  (classic problem 31)")
print("=" * 70)

exec(r'''
import numpy as np
from scipy.linalg import expm
sx = np.array([[0, 1], [1, 0]], complex)
sy = np.array([[0, -1j], [1j, 0]], complex)
sz = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex)
Om, T = 1.0, np.pi                                  # an unmonitored pi pulse: |0> -> |1>
def surv(n):
    tau = T / n
    Ut = expm(-1j * (Om / 2) * sx * tau)
    psi = np.array([1, 0], complex); P = 1.0
    for _ in range(n):
        psi = Ut @ psi
        P *= abs(psi[0]) ** 2                       # record "still 0": Luders projection
        psi = np.array([1, 0], complex)
    return P
zeno = [(n, surv(n), np.cos(Om * T / (2 * n)) ** (2 * n)) for n in (1, 2, 5, 10, 50, 200)]

def liouv(Om_, Gam_):
    """vec(rho) column-stacked: d rho/dt = -i[H, rho] + (Gam/2)(sz rho sz - rho)."""
    H = (Om_ / 2) * sx
    L = -1j * (np.kron(I2, H) - np.kron(H.T, I2))
    L += (Gam_ / 2) * (np.kron(sz.T, sz) - np.kron(I2, I2))
    return L
def z_num(Om_, Gam_, t):
    rho0 = np.array([[1, 0], [0, 0]], complex)
    v = expm(liouv(Om_, Gam_) * t) @ rho0.reshape(-1, order='F')
    r = v.reshape(2, 2, order='F')
    return float(np.real(np.trace(sz @ r)))
def z_osc(Om_, Gam_, t):
    w = np.sqrt(complex(Om_ ** 2 - Gam_ ** 2 / 4))
    if abs(w) < 1e-12:
        return float(np.exp(-Gam_ * t / 2) * (1 + Gam_ * t / 2))
    return float(np.real(np.exp(-Gam_ * t / 2) * (np.cos(w * t) + Gam_ / (2 * w) * np.sin(w * t))))
err_osc = 0.0
for G in (0.3, 1.0, 2.0, 5.0, 40.0):
    for t in np.linspace(0, 10, 41):
        err_osc = max(err_osc, abs(z_num(Om, G, t) - z_osc(Om, G, t)))

eig_rows = []; err_eig = 0.0
for G in (0.5, 1.5, 2.5, 10.0, 100.0):
    ev = np.linalg.eigvals(liouv(Om, G))
    s = np.sqrt(complex(G ** 2 / 4 - Om ** 2))
    pred = np.array([0, -G, -G / 2 + s, -G / 2 - s], complex)
    left = list(ev)
    for pv in pred:                                 # match each prediction to its nearest
        j = int(np.argmin([abs(pv - e) for e in left]))
        err_eig = max(err_eig, abs(pv - left.pop(j)))
    slow = -max(e.real for e in ev if abs(e) > 1e-9)
    ncomplex = int(sum(1 for e in ev if abs(e.imag) > 1e-9))
    eig_rows.append((G, ncomplex, slow))
''', globals())

print("\n[Z1] Discrete Zeno: n records of 'still 0' during an unmonitored pi pulse")
for (n, P, pred) in zeno:
    print("  n = %3d: survival %.6f, cos^(2n)(Omega T/2n) = %.6f" % (n, P, pred))
ok("survival after n Luders records = cos^(2n)(Omega T / 2n)",
   max(abs(P - pred) for (n, P, pred) in zeno) < 1e-12)
a, n = var('a n')
lz = limit(cos(a / n) ** (2 * n), n=oo)
ok("cos^(2n)(a/n) -> %s as n -> oo: frequent records freeze the evolution" % lz, lz == 1)

print("\n[Z2] Continuous records: the Bloch z-component is a damped oscillator (symbolic)")
Om_s, G_s, xs, ys, zs = var('Omega Gamma x y z')
Sx = matrix(SR, [[0, 1], [1, 0]]); Sy = matrix(SR, [[0, -I], [I, 0]])
Sz = matrix(SR, [[1, 0], [0, -1]]); Id = identity_matrix(SR, 2)
rho = (Id + xs * Sx + ys * Sy + zs * Sz) / 2
Hs = (Om_s / 2) * Sx
Lr = -I * (Hs * rho - rho * Hs) + (G_s / 2) * (Sz * rho * Sz - rho)
dx_ = (Sx * Lr).trace().simplify_full()
dy_ = (Sy * Lr).trace().simplify_full()
dz_ = (Sz * Lr).trace().simplify_full()
print("  x' = %s,  y' = %s,  z' = %s" % (dx_, dy_, dz_))
zpp = (diff(dz_, ys) * dy_ + diff(dz_, zs) * dz_ + diff(dz_, xs) * dx_).simplify_full()
ok("z'' + Gamma z' + Omega^2 z = 0 identically", bool((zpp + G_s * dz_ + Om_s ** 2 * zs).simplify_full() == 0))
ok("the Liouvillian evolution matches the damped-oscillator solution (max error %.1e, "
   "Gamma/Omega = 0.3 ... 40)" % err_osc, err_osc < 1e-10)

print("\n[Z3] The crossover of the ensemble is critical damping, Gamma = 2 Omega")
for (G, nc, slow) in eig_rows:
    kind = "Rabi oscillation" if nc > 0 else "relaxation without oscillation (ensemble)"
    print("  Gamma/Omega = %6.1f: %d complex eigenvalues, slowest rate %.6f, Omega^2/Gamma = %.6f: %s"
          % (G, nc, slow, Om ** 2 / G, kind))
ok("Liouvillian eigenvalues = {0, -Gamma, -Gamma/2 +- sqrt(Gamma^2/4 - Omega^2)} (max error %.1e)"
   % err_eig, err_eig < 1e-10)
ok("complex below Gamma = 2 Omega, real above",
   all((nc > 0) == (G < 2 * Om) for (G, nc, slow) in eig_rows))
e = var('e')
r_e = (1 - sqrt(1 - 4 * Om_s ** 2 * e ** 2)) / (2 * e)          # Gamma = 1/e
ser = r_e.series(e, 5).truncate()
ok("slow rate Gamma/2 - sqrt(Gamma^2/4 - Omega^2) = Omega^2/Gamma + Omega^4/Gamma^3 + ...: %s"
   % ser, bool((ser - (Om_s ** 2 * e + Om_s ** 4 * e ** 3)).expand() == 0))

print("\n[Z4] Discrete records = continuous records with Gamma = 2/tau")
tau = var('tau')
ser4 = (-log(cos(Om_s * tau / 2) ** 2) / tau).series(tau, 4).truncate()
ok("uninterrupted record: leak rate -ln cos^2(Omega tau/2) / tau = %s + ..., = half of Omega^2/Gamma at Gamma = 2/tau"
   % ser4, bool((ser4 - (Om_s ** 2 * tau / 4 + Om_s ** 4 * tau ** 3 / 96)).expand() == 0))
serz = (-log(cos(Om_s * tau)) / tau).series(tau, 2).truncate()
ok("unread records: z_n = cos(Omega tau)^n z_0 decays at %s + ..., = Omega^2/Gamma at Gamma = 2/tau" % serz,
   bool((serz - Om_s ** 2 * tau / 2).expand() == 0))

print("\n[Z5] The price of freezing")
exec(r'''
def hq(q):
    return float(-(q * np.log(q) + (1 - q) * np.log(1 - q)))
info = [(10.0 ** (-k), hq(np.sin(Om * 10.0 ** (-k) / 2) ** 2) / 10.0 ** (-k)) for k in range(1, 7)]
''', globals())
for (tv, r) in info:
    print("  tau = %.0e: information written %.3e nats per unit time (price kT x this)" % (tv, r))
ok("information written per unit time falls monotonically towards 0 as tau -> 0 (%.1e at 1e-6)"
   % info[-1][1], all(info[i + 1][1] < info[i][1] for i in range(len(info) - 1)) and info[-1][1] < 1e-4)
print("  each record is nearly certain, so it carries almost no new information: freezing is cheap")
print("  in recorded information, though the apparatus or bath that writes it still runs at P != 0")

print("\n[Z6] Status of the quantum Zeno effect in DT (print)")
print("  Zeno freeze       DIAL         records at rate Gamma pin the state; leak Omega^2/Gamma (Z1-Z3)")
print("  crossover         CRITICAL     Gamma = 2 Omega separates Rabi oscillation from")
print("                                 relaxation of the ensemble without oscillation (Z3)")
print("  discrete = cont.  SAME LIMIT   Gamma = 2/tau (Z4)")
print("  einselection      ZENO OF ENV  an environment recording position pins pointer states (bp15)")
print("  update            BAYES        each record is a Luders update, priced kT KL (bp2, Z5)")
print("  not treated       anti-Zeno    needs a mode continuum (Kofman-Kurizki 2000)")
print("  ontic: the records and the rate Gamma; epistemic: the observer's conditioned state.")

print("\nAll checks passed.")
