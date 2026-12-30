# Dynamic-Theory-Classic-Problems

Code for the paper **"Classic problems of physics in Dynamic Theory"** (D. Steele; Preprints.org, 2026,
doi:[10.20944/preprints202612.3386.v1](https://doi.org/10.20944/preprints202612.3386.v1)). The main steps of each result in the paper and its
Supplementary Materials are checked in the SageMath scripts here, and many mathematical statements
are proved in Lean 4. The table at the end of the Supplementary Materials maps each tag, such as
`[H1]` or `[P4]`, to the files here.

**Status:** release `v3`. It changes only the wording of comments and labels in `cp5`, `cp9`, `cp13` and `cp14`;
every result is that of `v2`. Release `v2` corrected `cp30` (Schrodinger's cat): in an elastic collision the momentum
transferred is the difference of the incoming and outgoing momenta, so one collision multiplies the
coherence by (sin u/u)^2 instead of sin u/u, and the mean square momentum is that of particles that strike
the surface. The times quoted in the paper use the short-wave limit and do not change.

**Web pages** (`webpages/`, served at
<https://dsteele3141.github.io/Dynamic-Theory-Classic-Problems/webpages/>): the paper and the Supplementary Materials as web
pages, with links to the code; a code map; and an Explainer that ties each step of the paper to the
Supplementary Materials and the code, at three reading levels. Generated; text CC BY 4.0.

## Contents

| folder | contents |
|---|---|
| `code/sage/` | 24 SageMath scripts, one or two for each problem |
| `code/lean/` | 21 Lean 4 modules (319 theorems and lemmas) and `AxiomCheck.lean` |
| `results/` | the output of each run, `<name>.out.txt` |
| `MANIFEST.txt` | every source file in `code/` with its SHA-256 and the number of checks its last run passed |

| part of the paper | scripts (`code/sage/`) |
|---|---|
| Heat, temperature and time | `cp1`, `cp2`, `cp17`, `cp7`, `cp6`, `cp3`, `cp9` |
| Motion, gravity and the cosmos | `cp4`, `cp5`, `cp14`, `cp10`, `cp16`, `cp_curved_axis` |
| Particles | `cp8`, `cp8b`, `cp13`, `cp12_hierarchy`, `cp12_curved_axis`, `cp11` |
| Chance and measurement | `cp27`, `cp28`, `cp29`, `cp30`, `cp31` |

The numbers follow a working list of problems. Problem 15, the information paradox, is in
[Dynamic-Theory-BHE](https://github.com/dsteele3141/Dynamic-Theory-BHE). Comments name scripts of the
companion papers (for example `bp12` or `renormalisable_uniqueness`) as sources; those are in the
repositories of the papers concerned and are not needed to run anything here. `Q20` in the scripts is
the truncation ansatz of the paper.

## Running the checks

SageMath 10 (with its NumPy, SciPy and mpmath):

```bash
bash run_all.sh                 # every Sage script; JOBS=6 bash run_all.sh runs six at a time
sage code/sage/cp1_rel_temperature.sage    # a single script
```

Each check prints a line `[PASS] ...`. A failed check stops the script with an error. Other printed
values and status lines are for orientation and are not checks.

Lean 4 (`v4.34.1`, Mathlib at the matching tag):

```bash
lake update && lake exe cache get && lake build
bash run_all.sh --lean          # also compiles each module and runs the axiom audit
```

`AxiomCheck.lean` runs `collectAxioms` over every theorem and definition and reports only Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`.

## Last full run

27 December 2026, Linux, SageMath 10.9 (NumPy 2.5.5, SciPy 1.18.1, mpmath 1.4.1) and Lean `v4.34.1`: a
complete run of a fresh copy with `JOBS=8 bash run_all.sh --lean` passed 46 of 46: 24 Sage scripts with
423 checks, 21 Lean modules, and the axiom audit, 390 theorems and definitions (the 319 theorems and
lemmas among them) resting only on the three standard axioms, with no `sorry`. The outputs in `results/`
are from this run, and `MANIFEST.txt` records the hash of each source file and its check count.

## What a passing check establishes

A passing script shows that the stated identity, bound or value holds for the cases it tests;
numerical checks are evidence, not proofs. The identifications, the ansatz and the premises of the
paper are physical inputs, which no check establishes. The Supplementary Materials list them for each
problem.

## Citation and licence

See `CITATION.cff`. MIT licence (`LICENSE`).
