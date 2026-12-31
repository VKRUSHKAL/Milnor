import Lean.Declaration
import Lean.Data.Json
import Lean.Environment

/-! Extract the theorem types and the types and values of the
geometric definitions from any kernel environment. Use the same code
on the compiled sources and on the replayed export. Names are encoded
as arrays of string and number components. Bound variables are de Bruijn
indices. Ignore binder names, elaborator metadata and let optimizations. -/
open Lean
namespace Claims

def primary : Array Name := #[
  `MarkedEnds.genus_bound,
  `MarkedEnds.seifert_iff,
  `MarkedEnds.bound_for_smoothing]

def inputs : Array Name := #[
  `Knot.IsSliceSurface,
  `Surface.standard,
  `Surface.IsOfType,
  `Diagram.PD.IsDiagramOfSphere,
  `Diagram.PD.writhe,
  `MarkedEnds.seifert,
  `Positive.planar,
  `Positive.oriented,
  `Diagram.PD.numCrossings,
  `Diagram.PD.numCircles,
  `Knot.Link.carrier,
  `Knot.Link.IsotopicB,
  `Knot.Link.toSphere,
  `Knot.stereoInv,
  `Diagram.PD.sign,
  `Diagram.PD.smooth,
  `Diagram.PD.smoothPerm,
  `Diagram.numCycles,
  `Diagram.PD.IsDiagramOf,
  `Diagram.PD.IsMarking,
  `Diagram.PD.Presents,
  `Diagram.PlaneDiagram.IsProjectionOf,
  `Diagram.PlaneDiagram.IsDiagramOf]

def stages : Array Name := #[
  `Knot.IsSliceSurface.exists_planeMovie,
  `TripleLink.allowed_iff,
  `ParityComparison.Chain.marked_count,
  `ParityComparison.Chain.even_fibre,
  `ParityComparison.Chain.even_ordinary,
  `ParityComparison.count_by_arrows,
  `Positive.Resolution.number_fixed_boundary,
  `ParityComparison.count_by_state,
  `ParityComparison.odd_good,
  `ParityComparison.estimate,
  `Positive.Resolution.Reaches.estimate
]

def moves : Array Name := #[
  `TripleLink.allowed,
  `TripleLink.Circuits,
  `TripleLink.Adj,
  `Positive.SaddlePath.Shape,
  `Positive.SaddlePath.Erased,
  `Positive.SaddlePath.Valid,
  `Positive.SaddlePath.erase,
  `ParityComparison.Chain.second,
  `ParityComparison.Good,
  `Positive.Resolution.Reaches,
  `Positive.Resolution.reference
]

def primaryFull : Array Name := #[
  `MarkedEnds.genus_bound,
  `MarkedEnds.seifert_iff,
  `MarkedEnds.theorem_1_1]

def positiveInputs : Array Name := #[
  `MarkedEnds.IsCanonical,
  `MarkedEnds.Canonical.BuiltFrom,
  `Diagram.PD.IsPositive,
  `Diagram.PD.seifertResolution,
  `Knot.IsSeifertSurface,
  `Knot.genus,
  `Knot.sliceGenus,
  `Knot.SeifertAlgorithm.layoutPicture,
  `Knot.SeifertAlgorithm.bandModel,
  `Knot.SeifertAlgorithm.SeifertPicture.surface]

def positiveStages : Array Name := #[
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

private def name : Name → Array Json
  | .anonymous => #[]
  | .str p s => (name p).push (.str s)
  | .num p n => (name p).push (toJson n)

private def level : Level → Json
  | .zero => toJson 0
  | .param n => .arr #[.str "param", .arr (name n)]
  | .succ a => .arr #[.str "succ", level a]
  | .max a b => .arr #[.str "max", level a, level b]
  | .imax a b => .arr #[.str "imax", level a, level b]
  | .mvar _ => .str "unexpected level metavariable"

private def term : Expr → Json
  | .bvar i => toJson i
  | .sort u => .arr #[.str "sort", level u]
  | .const n us => .arr #[.str "const", .arr (name n), .arr (us.toArray.map level)]
  | .app a b => .arr #[.str "app", term a, term b]
  | .lam _ a b _ => .arr #[.str "lam", term a, term b]
  | .forallE _ a b _ => .arr #[.str "forall", term a, term b]
  | .letE _ a v b _ => .arr #[.str "let", term a, term v, term b]
  | .proj p i a => .arr #[.str "proj", .arr (name p), toJson i, term a]
  | .mdata _ a => term a
  | .lit (.natVal n) => .arr #[.str "nat", toJson n]
  | .lit (.strVal s) => .arr #[.str "str", .str s]
  | .fvar _ | .mvar _ => .str "unexpected free variable or metavariable"

def digest (env : Kernel.Environment) (full : Bool := false) : IO String := do
  let mut rows := #[]
  let statements := if full then primaryFull else primary
  let extra := if full then positiveInputs ++ positiveStages else #[]
  let names := statements ++ inputs ++ stages ++ moves ++ extra
  for n in names do
    let some ci := env.find? n | throw <| IO.userError s!"Absent declaration {n}"
    let head := #[.arr (name n), .arr (ci.levelParams.toArray.map fun p => .arr (name p)), term ci.type]
    if statements.contains n || stages.contains n || positiveStages.contains n then
      let .thmInfo _ := ci | throw <| IO.userError s!"Expected a theorem at {n}"
      rows := rows.push (Json.arr head).compress
    else
      let .defnInfo d := ci | throw <| IO.userError s!"Expected a definition at {n}"
      rows := rows.push (Json.arr (head.push (term d.value))).compress
  return String.intercalate "\n" rows.toList ++ "\n"

end Claims
