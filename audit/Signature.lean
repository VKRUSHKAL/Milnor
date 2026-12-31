import Export.Claims
import Lean

/-! Record a reference from the compiled mathematical sources for comparison
with the declarations reconstructed in the independent kernel replay. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  let (full, file) ← match args with
    | [file] => pure (false, file)
    | ["--full", file] => pure (true, file)
    | _ => throw (IO.userError "Usage: lean --run audit/Signature.lean [--full] OUTPUT")
  initSearchPath (← findSysroot)
  let source := if full then `Theorem11 else `MarkedEnds
  withImportModules #[{module := source}] {} fun env => do
    let rows ← Claims.digest env.toKernelEnv full
    IO.FS.writeFile file rows
    IO.println s!"Recorded reference declarations for {source}."
