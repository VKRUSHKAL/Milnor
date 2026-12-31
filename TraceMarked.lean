import Lean

/-! Inspect the dependencies of the stored proof terms. The audit is
separate from the proof. The library here omits the earlier path algorithm. -/
open Lean

private def need : Array Name := #[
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

private def upper : Array Name := #[
  `MarkedEnds.same_resolution,
  `MarkedEnds.Canonical.exists_for_projection,
  `MarkedEnds.Canonical.type_and_count,
  `MarkedEnds.canonical_minimizes,
  `MarkedEnds.positive_minimal_of_euler,
  `Knot.SeifertAlgorithm.exists_isLayout,
  `Knot.SeifertAlgorithm.IsLayout.exists_link,
  `Knot.SeifertAlgorithm.SeifertPicture.IsValid.exists_isCupSystem,
  `Knot.SeifertAlgorithm.SeifertPicture.IsValid.isSeifertSurface_surface,
  `Knot.SeifertAlgorithm.SeifertPicture.IsValid.exists_isOfType_surface,
  `Knot.IsSeifertSurface.exists_isSliceSurface,
  `Manifold.PushIn.exists_pushed_surface
]

private def avoid : Array Name := #[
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

private def saveLines (file : System.FilePath) (lines : Array String) : IO Unit :=
  IO.FS.writeFile file (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")

private def ourModule (m : Name) : Bool :=
  #[`Positive, `MarkedEnds, `ParityComparison, `Theorem11, `Canonical, `Consequence,
    `Correspondence, `Witness].any (fun p => p.isPrefixOf m)

private def audit (env : Environment) (root : Name) : IO Unit := do
  let ke := env.checked.get
  let source := fun (n : Name) => match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => Name.anonymous
  let mut modules : NameSet := {}
  let mut canon : Array String := #[]
  let mut localProof : Array String := #[]
  let mut uses : Array String := #[]
  let mut seen : NameSet := {}
  let mut pending := #[root]
  let mut ax : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := ke.find? n | throw (IO.userError s!"unknown declaration {n}")
    if let .axiomInfo _ := ci then ax := ax.insert n
    let m := source n
    modules := modules.insert m
    let own := ourModule m
    if own then localProof := localProof.push s!"{m}\t{n}"
    if Name.isPrefixOf `Canon m then canon := canon.push s!"{m}\t{n}"
    for dep in ci.getUsedConstantsAsSet do
      if own then
        let target := source dep
        if Name.isPrefixOf `Canon target then
          uses := uses.push s!"{m}\t{n}\t{target}\t{dep}"
      unless seen.contains dep do pending := pending.push dep
  let banned := ["Lee","Khovanov","Rasmussen","SliceGenus","FourGenus","MilnorConjecture","PositiveKnot"]
  let allModules := modules.toArray
  for m in allModules do
    if banned.any (fun name => (m.toString.splitOn ".").contains name) then
      throw (IO.userError s!"unexpected module {m}")
  -- There is no use of a slice-genus theorem in the lower bound. The
  -- positive conclusion also uses the classical push-in inequality.
  if root != `MarkedEnds.theorem_1_1 then
    for n in #[`Knot.sliceGenus, `Knot.sliceGenus_le_of_isSeifertSurface,
        `Knot.sliceGenus_le_genus, `Knot.exists_isSliceSurface] do
      if seen.contains n then throw (IO.userError s!"unexpected dependency in lower bound {n}")
  let dir : System.FilePath := System.FilePath.mk "local-check" / root.toString
  IO.FS.createDirAll dir
  saveLines (dir / "used-modules.txt") (allModules.map toString)
  saveLines (dir / "used-canon.tsv") canon
  saveLines (dir / "project.tsv") localProof
  saveLines (dir / "direct-uses-of-canon.tsv") uses
  IO.println s!"Project declarations {localProof.size}, Canon declarations {canon.size}, direct references {uses.size}."
  IO.println s!"Root: {root}. Reachable constants: {seen.toArray.size}."
  IO.println s!"Axioms: {ax.toArray.qsort Name.lt}"
  unless ax.toArray.size = 3 && #[`propext,`Classical.choice,`Quot.sound].all ax.contains do
    throw (IO.userError "unexpected axioms")
  let required := if root == `MarkedEnds.theorem_1_1 then need ++ upper else need
  for n in required do
    if n == `MarkedEnds.seifert_iff && root == `MarkedEnds.genus_bound then continue
    unless seen.contains n do throw (IO.userError s!"missing dependency {n}")
    IO.println s!"Used   {n}"
  for n in avoid do
    if seen.contains n then throw (IO.userError s!"unexpected dependency {n}")
    IO.println s!"Unused {n}"
  IO.println "Dependency checks passed."

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | [] =>
    withImportModules #[{module := `MarkedEnds}] {} fun env => do
      audit env `MarkedEnds.genus_bound
      audit env `MarkedEnds.bound_for_smoothing
  | ["full"] =>
    withImportModules #[{module := `Theorem11}] {} fun env => do
      audit env `MarkedEnds.genus_bound
      audit env `MarkedEnds.theorem_1_1
  | _ => throw (IO.userError "usage: lake env lean --run TraceMarked.lean [full]")
