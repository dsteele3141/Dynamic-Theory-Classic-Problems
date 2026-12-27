#!/usr/bin/env sage
# cp30_schrodinger_cat - Classic problem 30: Schrodinger's cat
#
# Source (primary): DT-Bayesian-plus bp12 (third law: T > 0), bp13 (decoherence, records,
#   fluctuation-dissipation rate), bp15 (pointer = position; decoherence by scattering); cp27 (system -> pointer -> environment -> knower), cp29.
# Context (standard): Schrodinger, Naturwissenschaften 23, 807 (1935); Weisskopf & Wigner,
#   Z. Phys. 63, 54 (1930) (exponential decay from a continuum); Joos & Zeh, Z. Phys. B 59, 223
#   (1985) (scattering decoherence); Tegmark, Found. Phys. Lett. 6, 571 (1993); Schlosshauer,
#   RMP 76, 1267 (2004); Planck's law.
#
# Inputs:
#   context        - the above; bp modules as cited.
#   identification - P != 0 <=> entropy written into an environment (the record); a decay
#                    product or a scattered particle is a record carrier.
#   ansatz         - two-level atom coupled to a discrete flat band of N modes (Wigner-
#                    Weisskopf); cat = sphere of radius 0.1 m at 310 K in air at 300 K, 1 atm,
#                    or in vacuum; superposition separation dx = 1 cm (print-only estimates).
#
# Results:
#   [C1] The first link already carries the information (a record once it cannot be gathered back): an excited atom coupled to a mode
#        continuum decays as exp(-gamma t) (Fermi rate 2 pi g^2 / delta), and the atom's
#        entropy equals the radiation's, h(P_e): "decayed or not" is held by the emitted
#        quantum, never by the atom alone.
#   [C2] Scattering decoherence (symbolic): an elastic event with random directions before and
#        after transfers k_in - k_out, so the coherence factor is (sin(u)/u)^2, u = k dx; the loss
#        is u^2/3 - 2 u^4/45 + ... (long wavelength) and -> 1 (short wavelength: every collision is
#        a full record); particles that strike a surface have <p^2> = 4 m k T, so the
#        long-wavelength rate is 4 Gamma m k T dx^2 / (3 hbar^2).
#   [C3] The cat's own glow (symbolic): Planck integrals 2 zeta(3) and pi^4/15, mean photon
#        energy pi^4/(30 zeta(3)) k T = 2.70 k T. Third law: T > 0, so it radiates inside any box.
#   [C4] Time scales (print): air ~3e-27 s, own emission ~2e-22 s, versus seconds for the
#        poison: a cat-sized superposition lasts ~1e-22 of the time it takes to die.
#   [C5] Status ledger (print).

from sage.all import *
import numpy as np


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp30_schrodinger_cat.sage  (classic problem 30)")
print("=" * 70)

exec(r'''
import numpy as np
gam, N = 1.0, 4001
def h(p):
    return float(-sum(x * np.log(x) for x in (p, 1 - p) if x > 1e-300))
def ww(delta):
    g = np.sqrt(gam * delta / (2 * np.pi))         # Fermi: gamma = 2 pi g^2 / delta
    wk = (np.arange(N) - (N - 1) / 2) * delta       # flat band of half-width (N-1) delta / 2
    Hm = np.zeros((N + 1, N + 1))
    Hm[1:, 1:] = np.diag(wk)
    Hm[0, 1:] = g; Hm[1:, 0] = g
    ev, Vm = np.linalg.eigh(Hm)
    w0 = Vm[0, :].copy()
    err, rows = 0.0, []
    for t in np.linspace(0, 5, 51):
        Pe = abs(np.sum(Vm[0, :] * np.exp(-1j * ev * t) * w0)) ** 2
        err = max(err, abs(Pe - np.exp(-gam * t)))
        if abs(t - round(t)) < 1e-9:
            rows.append((t, Pe, np.exp(-gam * t), abs(h(Pe))))
    return err, rows
bands = []
for delta in (0.01, 0.05):
    err, rows = ww(delta)
    bands.append((delta, (N - 1) * delta / 2, err, rows))
''', globals())

print("\n[C1] The first link carries the information: the decay product")
for (delta, W, err, rows) in bands:
    print("  N = %d modes, spacing %.2f, band +-%.0f gamma, recurrence t = %.0f: max |P_e - e^(-gamma t)| = %.1e"
          % (N, delta, W, 2 * np.pi / delta, err))
for (t, Pe, ex, S) in bands[-1][3]:
    print("  t = %.0f: P_e = %.6f, exp(-gamma t) = %.6f, S(atom) = S(radiation) = h(P_e) = %.6f"
          % (t, Pe, ex, S))
ok("exponential decay from the mode continuum: the deviation falls %.1fx as the band widens 5x, "
   "to %.1e (finite-band correction)" % (bands[0][2] / bands[1][2], bands[1][2]),
   bands[1][2] < 1e-2 and bands[0][2] / bands[1][2] > 5)
print("  atom + radiation stay pure, so the radiation holds the same entropy h(P_e) as the atom:")
print("  'decayed or not' is carried by the emitted quantum, and is a record once it escapes or is absorbed")

print("\n[C2] Scattering decoherence of a displaced body (symbolic)")
u, cz = var('u cz')
assume(u > 0)
one = integrate(cos(u * cz), cz, -1, 1) / 2          # mean of exp(i k.dx) over a random direction
fac = one * one                                      # incoming and outgoing directions independent
ser = (1 - fac).series(u, 6).truncate()
ok("elastic scattering, random directions: loss 1 - (sin(u)/u)^2 = %s + O(u^6)" % ser,
   bool((one - sin(u) / u).simplify_full() == 0) and bool((ser - (u ** 2 / 3 - 2 * u ** 4 / 45)).expand() == 0))
lim = limit(1 - fac, u=oo)
ok("short wavelength: 1 - (sin(u)/u)^2 -> %s, every collision is a full record" % lim, lim == 1)
p, m, kB, T, hb, Gam, dx = var('p m k_B T hbar Gamma dx')
assume(m > 0); assume(kB > 0); assume(T > 0); assume(hb > 0)
fMB = (2 * pi * m * kB * T) ** (-QQ(3) / 2) * exp(-p ** 2 / (2 * m * kB * T))
norm = integrate(4 * pi * p ** 2 * fMB, p, 0, oo)
p2 = integrate(p ** 5 * fMB, p, 0, oo) / integrate(p ** 3 * fMB, p, 0, oo)   # weighted by the flux, ~ p
norm = norm.canonicalize_radical().simplify_full()
p2 = p2.canonicalize_radical().simplify_full()
ok("Maxwell-Boltzmann: normalised (%s) and, for particles that strike a surface, <p^2> = %s" % (norm, p2),
   bool((norm - 1).simplify_full() == 0) and bool((p2 - 4 * m * kB * T).simplify_full() == 0))
rate = Gam * (p2 / hb ** 2) * dx ** 2 / 3
ok("long-wavelength decoherence rate Gamma <k^2> dx^2 / 3 = 4 Gamma m k_B T dx^2 / (3 hbar^2)",
   bool((rate - 4 * Gam * m * kB * T * dx ** 2 / (3 * hb ** 2)).simplify_full() == 0))
forget()

print("\n[C3] The cat's own thermal glow (symbolic Planck integrals)")
x = var('x')
I2 = integrate(x ** 2 / (exp(x) - 1), x, 0, oo)
I3 = integrate(x ** 3 / (exp(x) - 1), x, 0, oo)
ok("int x^2/(e^x - 1) = %s and int x^3/(e^x - 1) = %s" % (I2, I3),
   bool((I2 - 2 * zeta(3)).simplify_full() == 0) and bool((I3 - pi ** 4 / 15).simplify_full() == 0))
Emean = I3 / I2
print("  mean thermal photon energy = %s k T = %.4f k T" % (Emean, float(Emean)))
print("  third law (bp12 I1): T > 0 for every body, so the cat radiates inside any box")

print("\n[C4] Time scales (print; estimates)")
exec(r'''
import numpy as np
kB_, hbar_, u_ = 1.380649e-23, 1.054571817e-34, 1.66053906660e-27
sig_ = 5.670374419e-8
r_cat, T_cat, dx_ = 0.1, 310.0, 0.01
T_air, P_air, m_air = 300.0, 101325.0, 29 * u_
n_air = P_air / (kB_ * T_air)
vbar = np.sqrt(8 * kB_ * T_air / (np.pi * m_air))
G_air = n_air * vbar * np.pi * r_cat ** 2           # collisions on a sphere, n vbar / 4 x 4 pi r^2
lam_air = 2 * np.pi * hbar_ / np.sqrt(2 * np.pi * m_air * kB_ * T_air)
A_cat = 4 * np.pi * r_cat ** 2
P_cat = sig_ * T_cat ** 4 * A_cat
G_ph = P_cat / (float(Emean) * kB_ * T_cat)
lam_ph = 2 * np.pi * 1.0 / (2.82 * kB_ * T_cat / (hbar_ * 2.99792458e8))
''', globals())
print("  air, 300 K, 1 atm: %.2e collisions/s; thermal wavelength %.1e m << dx = %.0e m, so each"
      % (G_air, lam_air, dx_))
print("    collision is a full record: decoherence time ~ %.1e s" % (1 / G_air))
print("  the cat's own glow (vacuum, any walls): %.0f W, %.1e photons/s, wavelength ~%.0e m << dx:"
      % (P_cat, G_ph, lam_ph))
print("    decoherence time ~ %.1e s" % (1 / G_ph))
print("  poison acting: ~1 s; a cat-sized superposition lasts ~%.0e of that" % (1 / G_ph))

print("\n[C5] Status of Schrodinger's cat in DT (print)")
print("  first link        CORRELATION   a record once it escapes or is absorbed: the product carries 'decayed or not' (C1)")
print("  later links       REDUNDANT     counter, poison and cat each copy the record")
print("  the cat           DEFINITE      decohered in ~3e-27 s (air) or ~2e-22 s (own glow) (C2-C4)")
print("  closed box        CAT RADIATES  T > 0: its state is recorded by its own surroundings (C3, bp12)")
print("  alive or dead     ONTIC CHANCE  Born weights; opening the box is Bayes on the record (cp27)")
print("  standard parts    CREDITED      decoherence answer: Joos-Zeh, Zurek, Tegmark, Schlosshauer;")
print("                                  DT adds the P dial reading and the third-law floor")

print("\nAll checks passed.")
