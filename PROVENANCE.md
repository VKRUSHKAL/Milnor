# Sources and credit

The statement and projection argument are those of Theorem 1.1 in Vyacheslav Krushkal’s *A geometric approach to the Milnor conjecture*. This repository gives a movie formulation of that argument.

## Development of the formalization

At Vyacheslav Krushkal’s direction, OpenAI’s ChatGPT and Codex generated and revised the new Lean proof scripts and the verification scripts. The work included implementing the [count of marked ends](ParityComparison.lean), assembling the [two conclusions of Theorem 1.1](Theorem11.lean) and comparing the formal definitions with the geometric hypotheses in the paper. The [mathematical audit](AUDIT.md) explains the comparison. The [verification record](CHECKS.md) describes the machine checks.

The following sections identify the imported and adapted sources and credit their contributors.

## Quantum topology in Lean

This project includes and adapts parts of [*Quantum topology in Lean*](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf), copyright 2026 Anthropic PBC. Its [README](https://github.com/formal-math-library/quantum-topology/blob/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/README.md#how-it-was-made) identifies David Jordan and Shayne Longpre as project leads. Jordan led the mathematical direction. The README credits Agnes Beaudry and Nima Afkhami-Jeddi with mathematical guidance and verification design, Longpre and Tianyi Peng with engineering, and Claude with writing the Lean code. See the original [NOTICE](upstream/NOTICE) for contributor credits and terms.

The import is a selection of the library under `library/Canon/` at commit `4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf`. It supplies, among other things, the following.

- The formal definitions of smooth knots, isotopy, surface type, slice surfaces, diagrams, and writhe.
- [Slicing a filling by a Morse function](Canon/Lemmas/Knot/SliceMovie.lean), including the connected movie and the Euler characteristic. [The Reidemeister comparison](Canon/Lemmas/Diagram/PlaneReidemeister.lean) relates the final projection to the specified diagram.
- [Seifert’s algorithm](Canon/Lemmas/Knot/SeifertAlgorithm/), including disjoint disks, bands, and the surface type, and [pushing a Seifert surface into the ball](Canon/Lemmas/Knot/SeifertSlice.lean).
- The geometry of the [positive torus knot diagram](Canon/Lemmas/Knot/TorusKnotDiagram.lean) used in a separate test of the hypotheses.

The genus lower bound in this repository uses the movie, the local resolutions, the marked-end count and the Euler estimate. No upstream theorem giving the lower bound, Rasmussen invariant, Lee theory, Khovanov homology or Milnor conjecture is used for that estimate. The directory name `Positive/` comes from the earlier positive-diagram version. The main lower bound is signed.

[Proof dependencies](reports/README.md) identifies exactly which definitions and theorems are reached by each proof, including all direct references from the other project modules into the selected library.

## Changes to upstream sources

The [inventory](audit/canon-files.tsv) records paths, original Git blob IDs and SHA-256 digests of the distributed files. Of 878 files traced to upstream, 873 are byte-identical, two have import-only changes and three have explicit patches. There is one further local file in `Canon/`.

| File | Change |
|---|---|
| [FixedPoint](Canon/Lemmas/Brouwer/FixedPoint.lean) and [GaussLinking](Canon/Lemmas/Analysis/GaussLinking.lean) | Replace the umbrella Mathlib import by explicit imports. |
| [SlicingEuler](Canon/Lemmas/Bordism/SlicingEuler.lean) | Substitute a direct cutting and gluing calculation in the first proof. All four theorem statements are preserved. [Original](upstream/SlicingEuler.lean.orig) and [patch](upstream/SlicingEuler.diff). |
| [CutEuler](Canon/Lemmas/Bordism/CutEuler.lean) | Local adaptation of the collar identifications and top slab argument in [MorseStateSum](Canon/Lemmas/Bordism/MorseStateSum.lean). |
| [BumpLift](Canon/Lemmas/Diagram/BumpLift.lean) | Include the single parameter lemma from `Canon/Lemmas/GaussDiagram/PlaneDiagram.lean` needed for the lift. [Original](upstream/BumpLift-comparison.lean.orig) and [patch](upstream/BumpLift-comparison.diff). |
| [SeifertAlgorithm/Main](Canon/Lemmas/Knot/SeifertAlgorithm/Main.lean) | Use the direct proof that a knot is connected from `Canon/Lemmas/Knot/SpanSplit.lean`. [Original](upstream/Main-comparison.lean.orig) and [patch](upstream/Main-comparison.diff). |

Additional adaptations are identified in the headers of [PlaneTrack](Positive/PlaneTrack.lean), [Seat](Positive/Seat.lean), [PlaneSaddle](Positive/PlaneSaddle.lean), [SurfaceRank](Correspondence/SurfaceRank.lean), [DepthSign](Correspondence/DepthSign.lean) and [Canonical](Canonical.lean). Their upstream sources include `PlaneCodeChain`, `SaddleBridge`, `SliceLevel`, `StraightenCoordinate` and `SeifertAlgorithm/Planar`. The calculation with fixed boundary arrows in [ParityComparison](ParityComparison.lean) reuses the earlier local project’s `ClosedCount` argument.

To check the inventory and, optionally, compare the upstream object IDs with an independent Git checkout containing that commit, run from the project root

```sh
python3 -B audit/sources.py
python3 -B audit/sources.py --upstream ../quantum-topology
```

Upstream code is supplied under [Apache 2.0](upstream/LICENSE), except as noted there. Upstream text is under [CC BY 4.0](upstream/LICENSE-CC-BY-4.0). The complete original [attribution list](upstream/ATTRIBUTION.md) and [Mathlib license](upstream/third_party/mathlib/LICENSE) are included. These notices refer to the original distribution, including some components outside the selected subset.

## Toolchain, dependencies and checker

Lean 4.33.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) are fixed by [lean-toolchain](lean-toolchain), [lakefile.lean](lakefile.lean) and [lake-manifest.json](lake-manifest.json). The manifest pins Mathlib and its eight dependencies. The bundled source variant adds these checkouts as source trees, their licenses, a file inventory and local path overrides. Both variants require the Lean toolchain. The bundled archive includes all regular files from the pinned dependency trees. It omits three non-Lean symlinks listed in its vendor README. From the bundled directory, the optional command `python3 -B audit/dependencies.py --git-packages /path/to/standard/.lake/packages` compares the files against the Git revisions in a separate standard build.

The optional kernel replay uses Henrik Böving’s [lean4export parser](https://github.com/leanprover/lean4export/blob/15f6055e299ad5b89345e533cc2192f4cc00f659/Export/Parse.lean), copyright 2025 Lean FRO, LLC. The [parser](replay/Export/Parse.lean) and [license](replay/Export/LICENSE) are included. The additional checkers are [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) and [Lean4Lean](https://github.com/digama0/lean4lean/tree/f38a4509971938efcad3474120b64c9b54dcde88). Lean4Lean describes its implementation as derived from the C++ kernel. No checker executable is bundled.
