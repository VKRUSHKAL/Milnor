# Reading the dependency reports

The [printed statements](statements.txt) contain the hypotheses and conclusions checked by Lean. The [dependency check](dependencies.txt) examines the constants reached through their types and values, beginning at each of the two roots.

| Proof term | Reachable declarations, including Lean and Mathlib | Declarations in `Canon/` | Other declarations in this project |
|---|---:|---:|---:|
| [`MarkedEnds.genus_bound`](MarkedEnds.genus_bound/) | 74,666 | 8,226 | 1,362 |
| [`MarkedEnds.theorem_1_1`](MarkedEnds.theorem_1_1/) | 78,489 | 10,594 | 1,394 |

This is a count of formal declarations, including automatically generated equations. It does not measure mathematical contributions. The larger second row includes the first proof. The `Canon/` directory contains the upstream selection, the modifications described in [PROVENANCE.md](../PROVENANCE.md) and the local cutting argument.

Each directory has four files.

* `used-modules.txt` lists modules with at least one reachable declaration.
* `used-canon.tsv` and `project.tsv` list module and declaration. These include definitions occurring in statements as well as facts used in proofs.
* `direct-uses-of-canon.tsv` lists the source module, source declaration, target module and target declaration for each direct reference from this project's other modules into `Canon/`.

## What comes from the library

The [direct references of the lower bound](MarkedEnds.genus_bound/direct-uses-of-canon.tsv) include `Knot.IsSliceSurface.exists_planeMovie`, which produces a connected movie with its Euler characteristic, and `Diagram.numberedEquivalent_of_isotopic`, which permits a specified diagram at the end. The [additional references of the combined theorem](MarkedEnds.theorem_1_1/direct-uses-of-canon.tsv) include the Seifert construction, its count of disks and bands, and `Knot.IsSeifertSurface.exists_isSliceSurface`. A direct reference to `Knot.sliceGenus_le_genus` appears in the last comparison. It is the upper bound given by pushing a Seifert surface into the ball.

Module titles can be misleading. For example, in the [lower bound](MarkedEnds.genus_bound/used-canon.tsv) the only declarations from `SlabStateSum` are `exists_isFirst` and `IsFirst.eq_of_eq`. The facts from `MorseStateSum` concern pieces of a bordism, boundary collars and their gluing. The `Goeritz` files supply facts about passing a triangle in a diagram, including a subspace of functions constant on permutation orbits. The lower bound has no dependency on `Knot.sliceGenus`, a signature estimate, or a knot homology genus estimate.

The source audit can be repeated with `bash verify.sh`. Fresh tables appear in `local-check/`. The check programs are external to the mathematical proof. See the [reproduction instructions](../CHECKS.md) for the kernel and external checks.
