# Verification and reproducibility

For the mathematical interpretation, read [AUDIT.md](AUDIT.md). This page concerns the verification of the formal objects.

## Rebuild the proof

Use Lean **4.33.1**, the supplied Lake manifest and a fresh checkout. See the [build instructions](README.md). From the project root run

```sh
export LEAN_NUM_THREADS=2
bash verify.sh
bash audit/reference.sh
```

The first script checks the file inventories, runs Lake, checks the nine dependency sources, prints the claims, audits the axioms and walks the stored proof terms. The second compares samples of the statements and geometric definitions with the references for kernel replay. The main mathematical declarations do not import the checker programs, reports or reference data.

`audit/Statements.lean` rejects missing declarations and axiom use outside `propext`, `Classical.choice` and `Quot.sound`. `TraceMarked.lean` checks that the proof reaches the smooth slicing, local triple rules, marked-end cancellation, double count and Euler estimate. For the full result it also requires construction of the Seifert surface and the push into the ball. It rejects specific earlier proof paths and checks module names for unwanted invariant-theoretic dependencies. The [trace](reports/dependencies.txt) lists its tests. These checks supplement reading the proof terms.

## Checks on this version

All 982 project modules were built from source in a fresh Lake build directory on Linux with the nine locked packages already checked out. Mathlib compiled artifacts were reused and missing imports were built locally. The build reported three linter warnings in two upstream files, about unused simplification arguments and a section variable. The [full verification log](reports/verification.txt) includes the package revisions, toolchain, build and proof checks. The [printed statements and axiom tests](reports/statements.txt) passed for 39 declarations. See the [separate proof dependency reports](reports/README.md) for the two conclusions.

| Exported root | Lean replay | Nanoda | Lean4Lean |
|---|---|---|---|
| `MarkedEnds.theorem_1_1` | [79,378 declarations](reports/theorem11-kernel.txt) | [79,378](reports/theorem11-nanoda.txt) | [76,853](reports/theorem11-lean4lean.txt) |
| `MarkedEnds.bound_for_smoothing` | [75,535 declarations](reports/inequality-kernel.txt) | [75,535](reports/inequality-nanoda.txt) | [73,063](reports/inequality-lean4lean.txt) |

The full kernel replay succeeded from the standalone archive with only Lean and the replay sources. It matched 70 declarations against the source reference. The inequality replay used the same comparison on 48 declarations. In each run the three axioms matched the types in Lean's `Init`. The kernel rejected the lower-bound proof when the claim was changed to $2g\geq w-r+2$.

The records below identify the uncompressed exports checked here. Regenerating them from the fresh Lake build gave the same SHA-256 digests.

```text
0377524ae2fb2478e0c0331b5788315b566dcc2ee3a7ed68ded6586ec22aa489  theorem11.ndjson
c79b32265e3940329099ec1b50775d49f13c8fcf1cbd6a2cb176bcfd6fd567c1  marked.ndjson
```

The two source archives share the same project files. The bundled archive was separately extracted and [all 9,841 regular dependency files](reports/bundled-sources.txt) were compared with the pinned Git trees. Both Lake configurations were tested. The entire Mathlib distribution was not rebuilt from scratch in the bundled directory.

The [source inventory check](reports/upstream-check.txt) uses the [pinned revision of Quantum topology in Lean](PROVENANCE.md). The upstream repository's `audit/known-faults.csv` and `pinnacles/definitions-under-review.csv` at this revision have no file entry matching the selected sources. This comparison is limited to the two published lists. The [mathematical audit](AUDIT.md) reviews the definitions directly.

## Optional proof exports

[lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) 3.1.0, [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) and [Lean4Lean](https://github.com/digama0/lean4lean/tree/f38a4509971938efcad3474120b64c9b54dcde88) are separate tools. Only the exporter is needed to create proof records. Place the executables that you use on `PATH`. To generate both records after building the Lean sources, run

```sh
mkdir -p local-check
lake --no-cache env lean4export Theorem11 -- MarkedEnds.theorem_1_1 \
  > local-check/theorem11.ndjson
lake --no-cache env lean4export MarkedEnds -- \
  MarkedEnds.genus_bound MarkedEnds.bound_for_smoothing \
  > local-check/marked.ndjson
```

The first record is sufficient for both clauses of the theorem. The second records the version of the inequality stated directly in terms of the incoming and outgoing rays at a smoothing.

```sh
(cd replay && lake exe verifyGenus --full ../local-check/theorem11.ndjson)
(cd replay && lake exe verifyGenus ../local-check/marked.ndjson)
nanoda_bin audit/nanoda-full.json < local-check/theorem11.ndjson
nanoda_bin audit/nanoda.json < local-check/marked.ndjson
lean4lean --import local-check/theorem11.ndjson
lean4lean --import local-check/marked.ndjson
```

The [replay program](replay/README.md) checks the exported proofs in an empty Lean kernel environment. It verifies the types of the allowed axioms and compares selected declarations with the source build. The negative control changes the claimed bound by one. Nanoda checks the export in Rust. Lean4Lean is a Lean implementation derived from Lean's C++ kernel. It handles quotient and inductive declarations differently, so its printed declaration count has a different meaning. The checkers share the mathematical definitions encoded in the export. All the checks could therefore agree on a mistranslation of an informal statement.

`verify.sh` checks source integrity against the included inventories. To compare the original Git blob IDs and attribution files with a separate checkout, see [PROVENANCE.md](PROVENANCE.md). The release checksums identify particular artifacts. The Lean proof and the definitions are the primary record.
