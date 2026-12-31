import Lake
open Lake DSL

package milnorGenus where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "0df444a360eaa60ab8c11dca51a86af692955474"

lean_lib Canon where
  globs := #[.submodules `Canon]

lean_lib Positive where
  globs := #[.submodules `Positive]

lean_lib ParityComparison

@[default_target] lean_lib MarkedEnds

@[default_target] lean_lib Correspondence

@[default_target] lean_lib Witness

@[default_target] lean_lib Consequence

lean_lib Canonical

@[default_target] lean_lib Theorem11
