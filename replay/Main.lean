import Lean.Replay
import Lean.Util.FoldConsts
import Lean
import Export.Parse
import Export.Claims

/-!
Check the dependency closure of either the signed inequality or Theorem 1.1. The starting
kernel environment for the replay is empty, with trust level zero. The
separate reference environment is used solely to compare the three axioms
with those in this Lean installation. No project module is imported.
-/
open Lean

private def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def allowed := #[`propext, `Classical.choice, `Quot.sound]

private def required : Array Name := #[
  `Knot.IsSliceSurface.exists_isLevelSurface,
  `Knot.IsSliceSurface.exists_isMorseEmbedding,
  `Knot.IsLevelSurface.exists_isMorseEmbedding,
  `Surface.IsOfType.genus_unique,
  `BordismB.IsMorseEmbedding.exists_isSlabChain,
  `BordismB.AdaptedMorseFunction.Slicing.components_of_slab,
  `BordismB.AdaptedMorseFunction.Slicing.geometric_caps_splits,
  `Positive.plane_step,
  `Positive.count_plane_movie,
  `Positive.page_sewing,
  `Positive.History.carry,
  `Positive.Triple.forward,
  `Positive.Triple.backward,
  `Positive.Resolution.Built.characteristic,
  `Knot.IsSliceSurface.exists_planeMovie,
  `Diagram.numberedEquivalent_of_isotopic,
  `Positive.plane_film,
  `Positive.Frame.track,
  `TripleLink.allowed_iff,
  `TripleLink.circuit_count,
  `ReturnMap.shape,
  `ReturnMap.score_zero,
  `Positive.SaddlePath.Partners.onDisk,
  `Positive.SaddlePath.pastePartners,
  `Positive.Resolution.Built.wired,
  `Positive.Resolution.Wiring.exchange,
  `Positive.SaddlePath.erase_other,
  `Positive.SaddlePath.lower,
  `Positive.SaddlePath.raise,
  `ParityComparison.Chain.unmark,
  `ParityComparison.Chain.marked_count,
  `ParityComparison.Chain.cancel,
  `ParityComparison.Chain.even_fibre,
  `ParityComparison.Chain.even_ordinary,
  `ParityComparison.ordinary,
  `ParityComparison.fixed_arrows,
  `ParityComparison.count_by_arrows,
  `Positive.Resolution.independentFlips,
  `Positive.Resolution.number_fixed_boundary,
  `ParityComparison.count_by_state,
  `ParityComparison.odd_good,
  `ParityComparison.estimate,
  `Positive.Resolution.Reaches.estimate,
  `Positive.Resolution.Built.euler_components,
  `Positive.count_fits,
  `MarkedEnds.seifert_iff,
  `MarkedEnds.genus_bound
]

/-- Check absence even from the loaded environment. -/
private def removed : Array Name := #[
  `sorryAx,
  `Positive.SaddlePath.exchange_spec,
  `Positive.SaddlePath.orbit,
  `Positive.SaddlePath.Simple.earliest,
  `Positive.Resolution.Wiring.path,
  `Positive.Resolution.Wiring.swapEnds,
  `Positive.Resolution.Wiring.turn,
  `Positive.Resolution.flipClosed,
  `Positive.Resolution.Built.by_walk,
  `Positive.Resolution.Walked.bound,
  `Positive.positive_genus_bound,
  `DiagramBound.surface_path,
  `DiagramBound.genus_bound,
  `ParityComparison.Chain.boundary_eq,
  `ParityComparison.Chain.augmentation
]

private def checkInput (x : Export.ExportedEnv) (root : Name) : IO Unit := do
  let c := x.constMap
  unless x.constOrder.size == c.size &&
      x.constOrder.back? == some root do
    throw <| IO.userError "Unexpected inventory or root theorem"
  for n in removed do
    if c.contains n then throw <| IO.userError s!"Obsolete dependency in export {n}"
  let mut axioms : NameSet := {}
  for (n, ci) in c do
    if n != ci.name || ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Malformed, unsafe or partial declaration {n}"
    if let .axiomInfo _ := ci then axioms := axioms.insert n
  unless axioms.toArray.size == allowed.size && allowed.all axioms.contains do
    throw <| IO.userError s!"Unexpected axioms {axioms.toArray}"
  let reference ← importModules #[{module := `Init}] {}
  for n in allowed do
    let some (.axiomInfo a) := reference.toKernelEnv.find? n
      | throw <| IO.userError s!"Missing official axiom {n}"
    let b := c[n]!
    unless a.type == b.type && a.levelParams == b.levelParams do
      throw <| IO.userError s!"Wrong type for axiom {n}"
  say s!"{c.size} declarations. Axioms agree with Lean Init: {allowed}"

/-- Follow references from the indicated root expressions. -/
private def closure (lookup : Name → Option ConstantInfo) (roots : Array Name) :
    IO NameSet := do
  let mut seen : NameSet := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := lookup n | throw <| IO.userError s!"Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  return seen

/-- The export includes the recursors of inductive blocks even when the
proof never refers to those recursors by name. Account for each extra
name. Also distinguish the body of the proof from its bare statement. -/
private def coverage (x : Export.ExportedEnv) (root : Name) (stages : Array Name) : IO Unit := do
  let lookup : Name → Option ConstantInfo := fun n => x.constMap[n]?
  let some (.thmInfo thm) := lookup root | throw <| IO.userError "Missing root proof"
  let statement ← closure lookup thm.type.getUsedConstants
  let proof ← closure lookup thm.value.getUsedConstants
  for n in stages do
    if statement.contains n || !proof.contains n then
      throw <| IO.userError s!"Expected {n} in proof dependencies alone"
  let mut extra := 0
  for (n,c) in x.constMap do
    if n == root || proof.contains n || statement.contains n then continue
    match c with
    | .recInfo recursor =>
      unless recursor.all.any (fun i => proof.contains i || statement.contains i) do
        throw <| IO.userError s!"Unrelated recursor {n}"
    | _ => throw <| IO.userError s!"Unrelated declaration {n}"
    extra := extra + 1
  say s!"All {stages.size} stages occur in the proof and are absent from the statement alone."
  say s!"The {extra} additional names in the export are recursors for referenced inductive types."

private def dependencies (env : Kernel.Environment) (root : Name)
    (stages : Array Name) : IO Unit := do
  let seen ← closure env.find? #[root]
  for n in allowed ++ stages do
    unless seen.contains n do throw <| IO.userError s!"{root} does not use {n}"
  say s!"Checked {root} with {seen.toArray.size} reachable declarations."
  say s!"Reached all {stages.size} required stages in the replayed environment."

/-- Negative control. Keep all binders and hypotheses, and increase the
left side of the final integer inequality by one. -/
private def stronger : Expr → Option Expr
  | .forallE a t b k => (stronger b).map (fun c => .forallE a t c k)
  | .mdata d b => (stronger b).map (fun c => .mdata d c)
  | .app (.app le x) y =>
      if le.isAppOf ``LE.le then some (mkApp2 le (mkApp2 (mkConst ``Int.add) x (mkApp (mkConst ``Int.ofNat) (mkNatLit 1))) y)
      else none
  | _ => none

private def negativeTest (env : Kernel.Environment) (n : Name) : IO Unit := do
  let some (.thmInfo v) := env.find? n
    | throw <| IO.userError "Missing final theorem"
  let some harder := stronger v.type | throw <| IO.userError "Expected an inequality"
  let n := `Control.strengthened
  let d := Declaration.thmDecl {v with name := n, type := harder, all := [n]}
  match env.addDeclCore 0 0 d (cancelTk? := none) with
  | .error (.declTypeMismatch ..) =>
    say "Control passed. The same proof was rejected for w − r + 2 ≤ 2g."
  | .error _ => throw <| IO.userError "Unexpected error in control"
  | .ok _ => throw <| IO.userError "Kernel accepted the altered inequality"


def main (args : List String) : IO Unit := do
  let (full,path) ← match args with
    | [] => pure (false,"marked.ndjson")
    | [path] => pure (false,path)
    | ["--full", path] => pure (true,path)
    | _ => throw <| IO.userError "Usage: lake exe verifyGenus [--full] FILE.ndjson"
  let root := if full then `MarkedEnds.theorem_1_1 else `MarkedEnds.bound_for_smoothing
  let stages := if full then required ++ Claims.positiveStages else required
  let ref := if full then "theorem11-claims.ndjson" else "claims.ndjson"
  unless Lean.versionString == "4.33.1" do throw <| IO.userError "Use Lean 4.33.1"
  initSearchPath (← findSysroot)
  say s!"Lean {Lean.versionString}. Reading {path}."
  let handle ← IO.FS.Handle.mk path .read
  let x ← Export.parseStream (.ofHandle handle)
  checkInput x root
  coverage x root stages
  say "Replaying all declarations in an empty Lean kernel environment. This may take several minutes."
  let checked ← (← mkEmptyEnvironment 0).replay x.constMap
  let env := checked.toKernelEnv
  for (n, ci) in x.constMap do
    let some out := env.find? n | throw <| IO.userError s!"Missing after replay: {n}"
    unless out.type == ci.type && out.levelParams == ci.levelParams do
      throw <| IO.userError s!"Type mismatch after replay: {n}"
  unless (← Claims.digest env full) == (← IO.FS.readFile ref) do
    throw <| IO.userError "Replayed statements or definitions differ from the source build"
  let extra := if full then Claims.positiveInputs.size + Claims.positiveStages.size else 0
  let count := Claims.primary.size + Claims.inputs.size + Claims.stages.size + Claims.moves.size + extra
  say s!"Matched {count} statements, definitions and local rules to the source reference."
  dependencies env root stages
  negativeTest env (if full then `MarkedEnds.genus_bound else `MarkedEnds.bound_for_smoothing)
  if full then
    say "PASS. Theorem 1.1, including the smooth filling bound and the canonical surface for a positive diagram."
  else
    say "PASS. Checked the marked-end proof of w − r + 1 ≤ 2g for smooth embedded fillings and arbitrary boundary diagrams."
