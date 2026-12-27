#!/usr/bin/env sage
# cp29_wigner_friend - Classic problem 29: Wigner's friend
#
# Source (primary): DT-Bayesian-plus bp2 (Luders = Bayes on a P != 0 record, priced kT KL),
#   bp12 (third law: T > 0 for every physical system), bp13 (decoherence, records), bp15
#   (pointer = position); cp27 (one chain system -> pointer -> environment -> knower).
# Context (standard): Wigner 1961; Frauchiger & Renner, Nat. Commun. 9, 3711 (2018); Brukner,
#   Entropy 20, 350 (2018); Bong et al., Nat. Phys. 16, 1199 (2020) (local friendliness);
#   Englert, PRL 77, 2154 (1996) (wave-particle duality V^2 + D^2 <= 1); Proietti et al.,
#   Sci. Adv. 5, eaaw9832 (2019) (photon "friends").
#
# Inputs:
#   context        - the above; bp modules as cited.
#   identification - P = 0 <=> unitary coupling, no record; P != 0 <=> entropy written into an
#                    environment (the record); a knower is a system holding a P != 0 record
#                    (bp2: the update is priced kT KL).
#   ansatz         - system qubit S; friend's memory qubit F (CNOT premeasurement); M lab-
#                    environment qubits, each rotated by exp(-/+ i theta sigma_x) according to
#                    the friend's memory (the lab scatters the friend's state; any generic
#                    coupling, bp15); mixed environment qubits diag(1-q, q) for T > 0.
#
# Results:
#   [W1] Isolated friend (M = 0, P = 0): Wigner sees P(Phi+) = 1, the friend's collapsed account
#        predicts 1/2. But S(S+F) = 0: no record has been written, so the friend is not yet a
#        knower; the disagreement is between a record and no record.
#   [W2] Physical friend: Wigner's visibility V = 2 P(Phi+) - 1 = cos(2 theta)^M exactly; the
#        friend's record entropy S(S+F) = h((1+V)/2) -> ln 2.
#   [W3] Duality: V^2 + D^2 = 1 for pure lab states (D = trace distance of the record states),
#        V^2 + D^2 < 1 for thermal (mixed) ones. Wigner sees interference only to the extent
#        that the friend's record is incomplete.
#   [W4] Agreement: Wigner's reduced S+F state differs from the friend's Bayesian (Luders)
#        mixture by trace distance |a||b|V exactly; both are Bayes on their own records.
#   [W5] Control: if Wigner can reverse only K of the M record carriers, his visibility is
#        c^(M-K); with all M he undoes the measurement exactly (fidelity 1).
#   [W6] A physical friend at T > 0 (print): thermal emission ~1e23 photons/s, leaving at c.
#   [W7] Status ledger (print).

from sage.all import *
import numpy as np


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp29_wigner_friend.sage  (classic problem 29)")
print("=" * 70)

exec(r'''
import numpy as np
sx = np.array([[0, 1], [1, 0]], complex)
I2 = np.eye(2, dtype=complex)
def U(f, th):                                     # exp(-i (-1)^f th sigma_x)
    s = 1.0 if f == 0 else -1.0
    return np.cos(th) * I2 - 1j * s * np.sin(th) * sx

def ent(r):
    ev = np.linalg.eigvalsh((r + r.conj().T) / 2); ev = ev[ev > 1e-14]
    return float(-np.sum(ev * np.log(ev)))

def h(p):
    return float(-sum(x * np.log(x) for x in (p, 1 - p) if x > 1e-300))

def tnorm(A):
    return float(np.sum(np.abs(np.linalg.eigvalsh((A + A.conj().T) / 2))))

def build(a, b, M, th):
    """state a|0>_S|0>_F|E0> + b|1>_S|1>_F|E1>, shape (2, 2, 2^M)."""
    e0 = U(0, th) @ np.array([1, 0], complex); e1 = U(1, th) @ np.array([1, 0], complex)
    E0 = np.array([1.0 + 0j]); E1 = np.array([1.0 + 0j])
    for _ in range(M):
        E0 = np.kron(E0, e0); E1 = np.kron(E1, e1)
    psi = np.zeros((2, 2, 2 ** M), complex)
    psi[0, 0, :] = a * E0; psi[1, 1, :] = b * E1
    return psi

def rho_SF(psi):
    T = psi.reshape(4, -1); return T @ T.conj().T

phip = np.array([1, 0, 0, 1], complex) / np.sqrt(2)
def P_phip_rho(r):
    return float(np.real(phip.conj() @ r @ phip))

a0 = b0 = 1 / np.sqrt(2)

# [W1] isolated friend
psi0 = build(a0, b0, 0, 0.0)
P_iso = P_phip_rho(rho_SF(psi0)); S_iso = ent(rho_SF(psi0))
rho_mix_half = np.diag([0.5, 0, 0, 0.5]).astype(complex)
P_mix = P_phip_rho(rho_mix_half)
CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], complex)
v_in = np.kron(np.array([a0, b0], complex), np.array([1, 0], complex))
F_undo0 = float(abs(np.vdot(v_in, CNOT @ psi0.reshape(4))) ** 2)

# [W2] visibility = cos(2 th)^M, record entropy
errV = 0.0; errS = 0.0; rows = []
for th in (np.pi / 16, np.pi / 8, np.pi / 5):
    for M in range(1, 11):
        r = rho_SF(build(a0, b0, M, th))
        V = 2 * P_phip_rho(r) - 1
        c = np.cos(2 * th) ** M
        errV = max(errV, abs(V - c))
        errS = max(errS, abs(ent(r) - h((1 + abs(c)) / 2)))
        if M in (1, 5, 10):
            rows.append((th, M, V, ent(r)))

# [W3] duality, pure and mixed (thermal) lab states
def duality(M, th, q):
    rq = np.diag([1 - q, q]).astype(complex)
    U0 = np.array([[1.0 + 0j]]); U1 = np.array([[1.0 + 0j]]); rE = np.array([[1.0 + 0j]])
    for _ in range(M):
        U0 = np.kron(U0, U(0, th)); U1 = np.kron(U1, U(1, th)); rE = np.kron(rE, rq)
    dE = rE.shape[0]
    # Kraus-free isometry K: E -> S F E, K = a |00> (x) U0 + b |11> (x) U1
    K = np.zeros((4 * dE, dE), complex)
    K[0 * dE:1 * dE, :] = a0 * U0
    K[3 * dE:4 * dE, :] = b0 * U1
    R = K @ rE @ K.conj().T
    Rt = R.reshape(4, dE, 4, dE)
    rSF = np.einsum('ajbj->ab', Rt)
    V = abs(2 * P_phip_rho(rSF) - 1)
    D = 0.5 * tnorm(U0 @ rE @ U0.conj().T - U1 @ rE @ U1.conj().T)
    return V, D
dual_pure = [duality(M, th, 0.0) for (M, th) in ((1, np.pi / 7), (2, np.pi / 9), (3, np.pi / 11))]
dual_mix = [duality(M, th, q) for (M, th, q) in ((1, np.pi / 7, 0.2), (2, np.pi / 9, 0.1), (3, np.pi / 11, 0.3))]

# [W4] agreement on S + F statistics (general a, b)
a1, b1 = np.sqrt(0.62), np.sqrt(0.38) * np.exp(0.7j)
agree = []
for (M, th) in ((2, np.pi / 10), (4, np.pi / 10), (6, np.pi / 12)):
    r = rho_SF(build(a1, b1, M, th))
    mix = np.diag([abs(a1) ** 2, 0, 0, abs(b1) ** 2]).astype(complex)
    td = 0.5 * tnorm(r - mix)
    agree.append((M, td, abs(a1) * abs(b1) * abs(np.cos(2 * th) ** M)))

# [W5] Wigner controls K of M record carriers
Mw, thw = 8, np.pi / 8
cw = np.cos(2 * thw)
psiw = build(a0, b0, Mw, thw)
def undo_K(psi, K, M, th):
    out = psi.copy()
    for f in (0, 1):
        T = out[f, f, :].reshape([2] * M)
        Ud = U(f, th).conj().T
        for j in range(K):
            T = np.moveaxis(np.tensordot(Ud, T, axes=([1], [j])), 0, j)
        out[f, f, :] = T.reshape(-1)
    return out
ctrl = []
for K in range(Mw + 1):
    Pk = P_phip_rho(rho_SF(undo_K(psiw, K, Mw, thw)))
    ctrl.append((K, 2 * Pk - 1, cw ** (Mw - K)))
full = undo_K(psiw, Mw, Mw, thw)
env0 = np.zeros(2 ** Mw, complex); env0[0] = 1
sf = np.einsum('abj,j->ab', full, env0.conj()).reshape(4)
F_full = float(abs(np.vdot(v_in, CNOT @ sf)) ** 2)
''', globals())

print("\n[W1] An isolated friend (P = 0) holds no record")
print("  Wigner: P(Phi+) = %.12f; friend's collapsed account: %.3f" % (P_iso, P_mix))
ok("isolated friend: Wigner predicts P(Phi+) = 1, the collapsed account 1/2, and S(S+F) = %.1e: "
   "no record is written, so the friend is not a knower" % S_iso,
   abs(P_iso - 1) < 1e-12 and abs(P_mix - 0.5) < 1e-12 and S_iso < 1e-12)
ok("the premeasurement is undone exactly (fidelity %.12f): P = 0 is reversible" % F_undo0,
   abs(F_undo0 - 1) < 1e-12)

print("\n[W2] A physical friend: the lab writes the record")
for (th, M, V, S) in rows:
    print("  theta = %.4f, M = %2d: V = %.6f, S(S+F) = %.6f" % (th, M, V, S))
ok("Wigner's visibility V = cos(2 theta)^M exactly (max error %.1e over 30 cases)" % errV,
   errV < 1e-12)
ok("the friend's record entropy S(S+F) = h((1+V)/2) -> ln 2 (max error %.1e)" % errS,
   errS < 1e-10)

print("\n[W3] Duality: interference for Wigner, or a record for the friend")
for (V, D) in dual_pure:
    print("  pure lab:    V = %.6f, D = %.6f, V^2 + D^2 = %.12f" % (V, D, V * V + D * D))
for (V, D) in dual_mix:
    print("  thermal lab: V = %.6f, D = %.6f, V^2 + D^2 = %.6f" % (V, D, V * V + D * D))
ok("V^2 + D^2 = 1 for pure lab states (Englert duality, equality)",
   max(abs(V * V + D * D - 1) for (V, D) in dual_pure) < 1e-12)
ok("V^2 + D^2 < 1 for thermal lab states: a T > 0 lab hides some of the record from both",
   max(V * V + D * D for (V, D) in dual_mix) < 1 - 1e-3)

print("\n[W4] Wigner and the friend agree on everything Wigner can measure on S + F")
for (M, td, pred) in agree:
    print("  M = %d: trace distance %.10f, |a||b|V = %.10f" % (M, td, pred))
ok("Wigner's reduced state differs from the friend's Luders mixture by exactly |a||b|V",
   max(abs(td - pred) for (M, td, pred) in agree) < 1e-12)

print("\n[W5] To restore full interference, Wigner must control every record carrier")
print("  M = %d, c = cos(2 theta) = %.4f" % (Mw, cw))
for (K, V, pred) in ctrl:
    print("  K = %d reversed: V = %.6f, c^(M-K) = %.6f" % (K, V, pred))
ok("reversing K of M carriers gives V = c^(M-K) exactly",
   max(abs(V - pred) for (K, V, pred) in ctrl) < 1e-12)
ok("reversing all M carriers and the premeasurement restores S exactly (fidelity %.12f)" % F_full,
   abs(F_full - 1) < 1e-12)

print("\n[W6] A physical friend at T > 0 (print; estimates)")
exec(r'''
sigma, kB = 5.670374419e-8, 1.380649e-23
T, A, eps = 310.0, 1.8, 0.98
Pw = eps * sigma * T ** 4 * A
Ephot = 2.701 * kB * T                   # mean thermal photon energy, pi^4/(30 zeta(3)) kT
rate = Pw / Ephot
''', globals())
print("  body at %.0f K, %.1f m^2: emits %.0f W as %.1e photons/s (mean energy 2.70 kT)"
      % (T, A, Pw, rate))
for epsr in (1e-20, 1e-15, 1e-10):
    print("  if each photon distinguishes the friend's memory states by 1 - c = %.0e: "
          "V after 1 s ~ exp(-%.1e)" % (epsr, epsr * rate))
print("  after 1 s the photons fill a sphere of radius 3e8 m; Wigner must recapture all of them.")
print("  Third law (bp12 I1): T > 0 for every physical friend, so the emission never stops.")

print("\n[W7] Status of Wigner's friend in DT (print)")
print("  isolated friend    NO RECORD     at P = 0 the friend is correlated, not informed (W1)")
print("  physical friend    RECORD        the lab writes H(p) at P != 0; V = c^M (W2)")
print("  the two accounts   AGREE         both Bayes on their own records; differ by |a||b|V (W4)")
print("  Wigner's test      NEEDS ALL     carriers for full recovery; K of M gives V = c^(M-K) (W5, W6)")
print("  no-go theorems     PREMISE UNMET for physical friends: 'Wigner interferes the friend's lab'")
print("                                   and 'the friend holds a complete record' exclude each")
print("                                   other (duality, W3); photon 'friends' (Proietti 2019)")
print("                                   are P = 0, so those experiments confirm QM with no record")
print("  ontic: the record and its chances; epistemic: each agent's state assignment.")

print("\nAll checks passed.")
