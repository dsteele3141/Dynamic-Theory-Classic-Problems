#!/usr/bin/env sage
# cp13_baryogenesis - classic problem 13: the matter-antimatter asymmetry (baryogenesis)
#
# Source (primary): renormalisable_uniqueness (DT-YM: DT's d <= 4 sector is the SM's; B+L anomalous,
#   B-L anomaly-free); cp8b_majorana_edge (the edge allows the singlet Majorana mass M_R, the only
#   B-L breaking term, and does not require it); Q20 (no partners, so CP violation is the SM's);
#   cp12_hierarchy [H4] (naturalness: M_R^3 < 2 pi^2 m_H^2 v^2/m_nu); Q20 (DT-YM: no partners);
#   GR-SM (the Friedmann expansion is recovered, so H(T) is standard).
# Context (standard): Sakharov 1967; 't Hooft 1976 anomaly; Kuzmin-Rubakov-Shaposhnikov 1985;
#   Harvey-Turner 1990 (B = 28/79 (B-L)); Kajantie et al. 1996 / Csikor-Fodor-Heitger 1999
#   (EW transition is a crossover for m_H > 72 GeV); D'Onofrio-Rummukainen-Tranberg 2014
#   (sphaleron freeze-out T = 131.7 GeV); Gavela et al. 1994 / Shaposhnikov (CKM CP measure);
#   Fukugita-Yanagida 1986; Davidson-Ibarra 2002; Buchmuller-Di Bari-Plumacher 2005 (efficiency);
#   Pilaftsis-Underwood 2004 (resonant leptogenesis); Clarke-Foot-Volkas 2015 (naturalness vs
#   leptogenesis); Planck 2018 (eta_B = 6.12e-10); PDG masses, J = 3.08e-5.
#
# Inputs:
#   context        - the above.
#   identification - DT's d <= 4 matter sector = SM (+ nu_R singlets, #8); GR's expansion recovered.
#   ansatz         - Q20 truncation (DT-YM).
#   premise        - no net B-L at the start, and none held by decoupled fields up to sphaleron freeze-out;
#                    no B-L source beyond the edge Majorana mass (none exists in DT's d <= 4 sector).
#
# Results:
#   [B1] Target: eta_B = 6.12e-10, Y_B = n_B/s = 8.7e-11. Sakharov: B violation, C/CP violation,
#        departure from equilibrium.
#   [B2] B violation in DT = the SM's: Delta B = Delta L = 3 per sphaleron, B-L anomaly-free;
#        vector-like partners add nothing to the anomaly. Sphaleron equilibrium (chemical potentials,
#        solved) gives B = 28/79 (B-L); B-L = 0 forces B = 0 to first order in mu/T.
#   [B3] Electroweak baryogenesis fails in DT as in the SM: m_H = 125 > 72 GeV (crossover; the
#        one-loop phi_c/T_c = 0.15 << 1), the CKM CP measure is ~1e-19, and partners (absent
#        under Q20; e^-18 Boltzmann suppressed otherwise) cannot change it.
#   [B4] So the asymmetry needs B-L violation, and the only source in DT is the edge Majorana mass:
#        eta_B != 0 selects the Majorana completion (#8b). Hierarchical thermal leptogenesis
#        is excluded by naturalness (#12): for every washout K the Davidson-Ibarra minimum M_1
#        exceeds the natural maximum, by at least a factor ~19.
#   [B5] Resonant leptogenesis fits: epsilon up to 1/2 at Delta M ~ Gamma/2; at M = 1e6 GeV with
#        m~ = 0.05 eV (strong washout, independent of initial conditions) the observed Y_B needs
#        only Delta M/M ~ 3e-6; window ~1.1 TeV < M < 7e6 GeV, quasi-degenerate N.
#   [B6] Test: Majorana neutrinos -> neutrinoless double beta decay (as #8).

from sage.all import *
import math


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


print("=" * 70)
print("cp13_baryogenesis.sage  (classic problem 13)")
print("=" * 70)

mH, v = 125.1, 246.22
v174 = v / math.sqrt(2)
gstar = 106.75
MPl = 1.2209e19
zeta3 = float(zeta(3))
PI = float(pi)

# ---------------------------------------------------------------------------
print("\n[B1] The target")
Obh2 = 0.02237
eta_B = 273.9e-10 * Obh2
Y_B = eta_B / 7.04
print("  eta_B = n_B/n_gamma = %.3e;  Y_B = n_B/s = %.2e" % (eta_B, Y_B))
ok("eta_B = 6.1e-10 (Planck 2018, Omega_b h^2 = 0.0224)", 6.0e-10 < eta_B < 6.2e-10)
ok("Y_B = 8.7e-11", 8.6e-11 < Y_B < 8.8e-11)

# ---------------------------------------------------------------------------
print("\n[B2] B violation in DT: the SM anomaly and sphaleron equilibrium")
# SU(2)^2 anomaly per generation: sum over left-handed doublets of charge x colour multiplicity
B_doublets = 3 * QQ(1) / 3 + 0         # quark doublet (3 colours, B = 1/3), lepton doublet (B = 0)
L_doublets = 0 + 1
ng = 3
ok("Delta B = Delta L = n_g = 3 per sphaleron; B - L has no SU(2)^2 anomaly",
   ng * B_doublets == 3 and ng * L_doublets == 3 and B_doublets - L_doublets == 0)
# a vector-like partner pair: left- and right-handed doublets contribute with opposite signs
# chirality-weighted SU(2)^2 anomaly of B: zero mode (left doublet) + n vector-like partner levels
def anomB(nlev):
    fields = [(+1, B_doublets)] + [(+1, B_doublets), (-1, B_doublets)] * nlev
    return sum(c * b for c, b in fields)
ok("vector-like partner levels (L and R doublets) leave the anomaly at the zero modes' value",
   all(anomB(n) == anomB(0) for n in range(1, 6)))
# chemical potentials (flavour-universal, ng generations, 1 Higgs); fermion n ~ g mu, boson 2 g mu
mq, mu_, md, ml, me, mh = var("mq mu_ md ml me mh")
N = ng
eqs = [mu_ == mq + mh, md == mq - mh, me == ml - mh,           # Yukawas in equilibrium
       N * (3 * mq + ml) == 0,                                   # sphalerons
       N * (mq + 2 * mu_ - md - ml - me) + 2 * mh == 0]          # hypercharge neutrality
Bc = N * (2 * mq + mu_ + md)
Lc = N * (2 * ml + me)
sol = solve(eqs, [mu_, md, me, ml, mh], solution_dict=True)[0]
ratio = (Bc.subs(sol) / (Bc - Lc).subs(sol)).simplify_full()
print("  B/(B - L) = %s" % ratio)
ok("sphaleron equilibrium: B = 28/79 (B - L) (Harvey-Turner, recomputed)", ratio == QQ(28) / 79)
ok("so B - L = 0 forces B = 0 to first order in mu/T: sphalerons erase any B + L excess", bool(((Bc - Lc).subs(sol)).subs(mq=0) == 0 and Bc.subs(sol).subs(mq=0) == 0))

# ---------------------------------------------------------------------------
print("\n[B3] Electroweak baryogenesis fails in DT, as in the SM")
mW, mZ = 80.37, 91.19
E = (2 * mW ** 3 + mZ ** 3) / (4 * PI * v ** 3)
phic = 4 * E * v ** 2 / mH ** 2
mH_end_pert = math.sqrt(4 * E * v ** 2)
print("  one-loop phi_c/T_c = 4 E v^2/m_H^2 = %.3f (needs >~ 1); perturbative endpoint m_H = %.0f GeV" % (phic, mH_end_pert))
ok("m_H = 125.1 GeV above the lattice endpoint 72 GeV: crossover, no bubbles", mH > 72.1)
ok("one-loop strength phi_c/T_c = 0.15, far below the >~ 1 needed", 0.1 < phic < 0.2)
# CKM CP measure: J x prod(mass^2 differences)/T^12 at T = 100 GeV
J = 3.08e-5
mt, mc, mu_q, mb, ms, md_q = 172.6, 1.27, 2.16e-3, 4.18, 0.0935, 4.67e-3
prodm = ((mt**2 - mc**2) * (mt**2 - mu_q**2) * (mc**2 - mu_q**2) *
         (mb**2 - ms**2) * (mb**2 - md_q**2) * (ms**2 - md_q**2))
dCP = J * prodm / 100.0 ** 12
print("  CKM CP measure J prod(dm^2)/T^12 = %.1e  vs eta_B = %.1e" % (dCP, eta_B))
ok("CKM CP violation ~1e-19: an indicative measure, > 1e9 below eta_B; under Q20 no partners change it",
   dCP < 1e-18 and eta_B / dCP > 1e9)
supp = math.exp(-2900.0 / 160.0)
ok("partners: none under Q20; without Q20 a 2.9 TeV state at T = 160 GeV is suppressed by e^-18",
   supp < 2e-8)

# ---------------------------------------------------------------------------
print("\n[B4] B - L violation is needed; the edge Majorana mass is DT's only source")
BL = {"Q": QQ(1)/3, "u": QQ(1)/3, "d": QQ(1)/3, "L": -1, "e": -1, "N": -1, "H": 0}
ops = {"Qbar H d": -BL["Q"] + BL["H"] + BL["d"], "Qbar Ht u": -BL["Q"] - BL["H"] + BL["u"],
       "Lbar H e": -BL["L"] + BL["H"] + BL["e"], "Lbar Ht N": -BL["L"] - BL["H"] + BL["N"],
       "|H|^2, |H|^4, gauge": 0, "N^T C N": 2 * BL["N"]}
ok("every SM d <= 4 term and the Dirac nu Yukawa conserve B - L; only M_R N^T C N (#8b) breaks it, by 2",
   all(ops[k] == 0 for k in ops if k != "N^T C N") and abs(ops["N^T C N"]) == 2)
Yeq = 135 * zeta3 / (4 * PI ** 4 * gstar)
c_sph = 28.0 / 79
matm = 0.05e-9                                                  # GeV
eps_DI = lambda M1: 3 * M1 * matm / (16 * PI * v174 ** 2)      # Davidson-Ibarra
M_floor = Y_B / (c_sph * Yeq * 3 * matm / (16 * PI * v174 ** 2))
print("  Y_N^eq = %.2e;  Davidson-Ibarra with kappa = 1: M_1 > %.2e GeV" % (Yeq, M_floor))
ok("Y_N^eq = 135 zeta(3)/(4 pi^4 g*) = 3.9e-3", 3.85e-3 < Yeq < 3.95e-3)
ok("hierarchical thermal leptogenesis needs M_1 > 6e8 GeV even with no washout", 5.5e8 < M_floor < 7e8)
# washout K = m~/m*, m* from the recovered Friedmann rate H = 1.66 sqrt(g*) T^2/M_Pl
mstar = 8 * PI * v174 ** 2 * 1.66 * math.sqrt(gstar) / MPl
print("  m* = %.2e eV" % (mstar * 1e9))
ok("equilibrium neutrino mass m* = 1.07e-3 eV (GR's expansion rate, recovered in DT)",
   1.0e-12 < mstar < 1.15e-12)
# generous efficiency: production integral int z^3 K1(z) dz = 3 pi/2 -> kappa <= 3 pi K/4
I = numerical_integral(lambda z: z ** 3 * float(bessel_K(1, z)), 1e-8, 60)[0]
ok("int_0^inf z^3 K1(z) dz = 3 pi/2 (zero-initial-abundance production)", abs(I - 3 * PI / 2) < 1e-6)
kmax = lambda K: min(1.0, 3 * PI * K / 4)
Mnat = lambda K: (2 * PI ** 2 * mH ** 2 * v ** 2 / (K * mstar)) ** (1 / 3.0)   # #12 [H4], m_nu -> m~
Ks = [10 ** (k / 20.0) for k in range(-80, 61)]
gaps = [(M_floor / kmax(K)) / Mnat(K) for K in Ks]
gmin = min(gaps); Kmin = Ks[gaps.index(gmin)]
print("  min over K in [1e-4, 1e3] of M_1,DI / M_1,natural = %.1f at K = %.2f" % (gmin, Kmin))
ok("for every washout K, the leptogenesis minimum exceeds the natural maximum (gap >= ~19)",
   gmin > 15 and all(g > 1 for g in gaps))

# ---------------------------------------------------------------------------
print("\n[B5] Resonant leptogenesis fits the natural window")
x, a = var("x a"); assume(a > 0); assume(x > 0)
reg = x * a / (x ** 2 + a ** 2)       # (M_i^2 - M_j^2) M_i Gamma_j / ((..)^2 + M_i^2 Gamma_j^2), x = dM^2/M^2, a = Gamma/M
crit = solve(diff(reg, x) == 0, x)
ok("resonance: epsilon enhancement x a/(x^2 + a^2) peaks at 1/2 when M_i^2 - M_j^2 = M Gamma",
   any(bool(c.rhs() == a) for c in crit) and bool(reg.subs(x=a) == QQ(1) / 2))
M = 1e6
mt_ = 0.05e-9
K = mt_ / mstar
zB = 2 + 4 * K ** 0.13 * math.exp(-2.5 / K)
kap = 2 / (K * zB) * (1 - math.exp(-K * zB / 2))
eps_req = Y_B / (c_sph * Yeq * kap)
y2 = 2 * mt_ * M / v ** 2
GoM = y2 / (8 * PI)
dM2 = GoM / eps_req                    # x a/(x^2 + a^2) = eps_req, x >> a  ->  x ~ a/eps_req
print("  M = 1e6 GeV, m~ = 0.05 eV: K = %.0f, kappa = %.3f, eps needed = %.1e, Gamma/M = %.1e, "
      "(M_i^2 - M_j^2)/M^2 ~ %.1e" % (K, kap, eps_req, GoM, dM2))
ok("strong washout (K ~ 47): kappa ~ 5e-3, independent of initial abundance", K > 10 and 4e-3 < kap < 7e-3)
ok("needed eps ~ 1e-5 << 1/2: a mild degeneracy dM/M ~ 3e-6 suffices", eps_req < 1e-4 and 1e-6 < dM2 / 2 < 1e-4)
ok("window: sphalerons active at T ~ M/z_B for M >~ 1.1 TeV (z_B = 8.3, T_sph = 131.7 GeV); natural for M < 7.2e6 GeV",
   1100.0 / zB > 131.7 > 1000.0 / zB and Mnat(K) > M)

# ---------------------------------------------------------------------------
print("\n[B6] Test")
print("  Majorana completion -> neutrinoless double beta decay; Dirac gives m_bb = 0 exactly (#8 [N5]).")

print("\nAll checks passed.")
