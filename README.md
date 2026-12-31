# The diagrammatic slice-Bennequin inequality in Lean 4

[**Two-page guide to Theorem 1.1 (PDF)**](docs/Theorem-1-1-in-Lean.pdf) · [LaTeX source](docs/Theorem-1-1-in-Lean.tex) · [Lean declaration](Theorem11.lean)

A movie formulation of the projection argument in Vyacheslav Krushkal’s *A geometric approach to the Milnor conjecture*. The main proof selects a resolution by counting marked ends.

For a smooth compact connected orientable surface $F$ properly embedded in the four-ball, with boundary a knot $K$, let $D$ be any diagram of $K$. Write $w$ for its writhe and $r$ for the number of circles in its oriented smoothing. The assertion is

$$
2g(F) \geq w-r+1.
$$

For a positive diagram, the canonical Seifert surface realizes equality and its genus is the smooth slice genus.

## Where to read the statements

| Claim | File and declaration |
|---|---|
| Both parts of Theorem 1.1, including the positive case | [Theorem11.lean](Theorem11.lean) · `MarkedEnds.theorem_1_1` |
| The lower bound for **all** diagrams | [MarkedEnds.lean](MarkedEnds.lean) · `MarkedEnds.genus_bound` |
| Same lower bound expressed with an incoming and an outgoing ray at each smoothed corner | [MarkedEnds.lean](MarkedEnds.lean) · `MarkedEnds.bound_for_smoothing` |
| What counts as a canonical surface, with the actual cups and bands retained | [Canonical.lean](Canonical.lean) · `MarkedEnds.Canonical.BuiltFrom` |
| An equivalent formulation of the inequality in coordinates | [Signed.lean](Correspondence/Signed.lean) and [Application.lean](Correspondence/Application.lean) · `MarkedEnds.exact_iff` |
| The inequality allowing tangency at the boundary | [Application.lean](Correspondence/Application.lean) · `MarkedEnds.proper_signed_bound` |
| A nonzero example of the hypotheses, independent of the bound | [Witness.lean](Witness.lean) · `coordinate_witness` |

The [mathematical audit](AUDIT.md) explains the definitions, the local rule and the relation to the paper. The proof derives a movie from the given filling. It does not assert the stronger resolution theorem for every prescribed projection or the immersed and four-manifold results.

## Run the verification

Use a fresh checkout or extract the ZIP into a new directory. You will need [elan](https://lean-lang.org/install/), Git, Bash, Python 3.10 or later and an internet connection for the first build. On macOS or Linux, open a terminal in the directory containing `verify.sh`. On Windows, use a Linux shell in WSL with the project and tools installed there.

```sh
elan toolchain install leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=2
bash audit/cache.sh
bash verify.sh
```

The optional cache step downloads prebuilt files for the Mathlib modules used here and their dependencies. The proof sources and the selected parts of *Quantum topology in Lean* are included. Lake fetches Mathlib and its dependencies at the revisions recorded in `lake-manifest.json`. Keep the supplied manifest. Running `lake update` may change those versions. The first build can take hours. Use one thread on a machine with limited memory.

A successful run ends with

```text
Source, statement, axiom and proof-dependency checks passed.
```

The script builds the project, prints the statements and checks source inventories, axioms and proof dependencies. It allows only `propext`, `Classical.choice` and `Quot.sound`. The inspection programs are separate from the proof. The [printed statements](reports/statements.txt) and the [full log of a successful run](reports/verification.txt) are included for comparison. Generated files in `.lake/` and `local-check/` stay local and Git ignores them.

For the mathematical theorem alone, `lake build Theorem11` builds both clauses. Use `lake build MarkedEnds` to build just the lower bound and its imports. After the full build, `lake env lean audit/Statements.lean` prints the statements and checks the axioms.

See the [verification record](CHECKS.md) for the additional tests and the [replay instructions](replay/README.md) for checking a separately exported proof. No separate proof archive is required to run the commands above.

### The mathematical guide

The [two-page guide](docs/Theorem-1-1-in-Lean.pdf) gives the ordinary mathematical statement, the Lean declaration and the scope of the movie argument. The [editable source](docs/Theorem-1-1-in-Lean.tex) compiles separately with XeLaTeX. Reading the PDF or running Lean requires no TeX installation.

## Attribution

Vyacheslav Krushkal used OpenAI’s ChatGPT and Codex to generate and revise the new Lean proof scripts for Theorem 1.1 and to compare the formal statement with the mathematical one.

The formalization uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and includes adaptations of [*Quantum topology in Lean*](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf), a project led by David Jordan and Shayne Longpre, copyright 2026 Anthropic PBC. The latter supplies the geometry of Morse slicing and Seifert’s construction, among other results. See [sources and credits](PROVENANCE.md), the original [notices](upstream/NOTICE) and the [verification record](CHECKS.md).

## Citing this formalization

*The diagrammatic slice-Bennequin inequality in Lean 4*. Lean source and verification scripts, [github.com/VKRUSHKAL/Milnor](https://github.com/VKRUSHKAL/Milnor). For reproducibility, cite the tag or commit you checked.
