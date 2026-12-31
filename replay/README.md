# Replay a theorem with Lean 4.33.1

This is an optional way to check an exported proof without building Mathlib. The verifier uses Lean and a local [parser](Export/Parse.lean). Its imports include neither the project proofs nor their compiled libraries. The full export includes the theorem for arbitrary smooth fillings **and** the canonical Seifert surface clause for positive diagrams.

## Checking the full export

Install Lean 4.33.1, make this directory current and unpack the supplied proof. In the standalone replay archive the compressed file sits beside `Main.lean`.

```sh
elan toolchain install leanprover/lean4:v4.33.1
export LEAN_NUM_THREADS=2
lean --version
gzip -dc theorem11.ndjson.gz > theorem11.ndjson
lake exe verifyGenus --full theorem11.ndjson
```

Allow about a gigabyte for the uncompressed proof, additional space to build the executable, and several gigabytes of memory. The kernel replay may take considerably longer than the initial parsing step. On a system with `/dev/stdin`, after building the executable one can instead stream the compressed export.

```sh
lake build
gzip -dc theorem11.ndjson.gz | lake exe verifyGenus --full /dev/stdin
```

To check the separately exported lower bound, use `lake exe verifyGenus marked.ndjson`. The [source distribution](../CHECKS.md) gives commands to generate both exports. An export is a record of the proof and its dependencies. For the full comparison of the definitions with the paper, use the source distribution.

## What is checked

[Main.lean](Main.lean) requires the specified root theorem and the three usual axioms, checks their types against this Lean installation, and rejects unsafe or partial declarations. It checks that specified proof stages occur in the body of the proof and are absent from the statement alone. It accounts for additional recursors in the export.

The program replays the declarations in an empty kernel environment at trust level zero. It compares the reconstructed types with the export, then compares selected statements and definitions with references generated from the compiled source. [Claims.lean](Export/Claims.lean) gives the list of declarations and the comparison procedure. Binder names, elaborator metadata and let optimizations are ignored.

As a negative control, the proof of the lower bound is submitted again with the right-hand side of $2g\ge w-r+1$ increased by one. The program requires a type mismatch. This checks that the altered statement is rejected for this particular proof.

## Credits

The mathematical result is the embedded-surface theorem in Vyacheslav Krushkal's *A geometric approach to the Milnor conjecture*. The implementation uses and adapts geometry from [*Quantum topology in Lean*](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf), led by David Jordan and Shayne Longpre, and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The formalization and checks were developed with OpenAI's ChatGPT and Codex. The parser is from [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659), copyright 2025 Lean FRO, LLC, with its [license](Export/LICENSE). The source distribution includes a detailed record of the adaptations and notices.
