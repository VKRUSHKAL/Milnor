import Theorem11
import Correspondence
import Witness
import Lean

/-!
# What has been checked?

Run this file after the build. It prints both principal statements and
rejects unexpected axioms in each named check. The last example spells
out the lower bound using just directions at a smoothing.
-/

set_option autoImplicit false
open Diagram
open scoped Manifold

#check MarkedEnds.genus_bound
#check MarkedEnds.theorem_1_1
#check MarkedEnds.positive_at_projection
#check MarkedEnds.exact_iff
#check SignedInputs.inputs_iff
#check SurfaceCheck.filling_iff_rank
#check coordinate_witness
#print Specification.SignedBound
#print Specification.ProperSignedBound
#print Specification.Conclusion
#print MarkedEnds.Canonical.BuiltFrom

open Lean in
run_cmd do
  let roots := #[
    `MarkedEnds.genus_bound,
    `MarkedEnds.bound_for_smoothing,
    `MarkedEnds.positive_bound,
    `MarkedEnds.theorem_1_1,
    `MarkedEnds.same_resolution,
    `MarkedEnds.Canonical.exists_for_projection,
    `MarkedEnds.Canonical.type_and_count,
    `MarkedEnds.positive_at_projection,
    `MarkedEnds.canonical_minimizes,
    `MarkedEnds.genus_of_canonical,
    `MarkedEnds.least_attained,
    `MarkedEnds.slice_bound,
    `SurfaceCheck.filling_iff_rank,
    `SurfaceCheck.neat_iff_regular,
    `DoubleCheck.genus_iff,
    `StatementCheck.ambient_iff,
    `BoundaryPush.approximate,
    `BoundaryPush.attainable,
    `OrientationCheck.positive,
    `OrientationCheck.boundary_frame,
    `OrientationCheck.outside_end,
    `SignedInputs.inputs_iff,
    `SignedInputs.finite,
    `SignedInputs.code_iff_signed,
    `SignedInputs.signed_iff_proper,
    `MarkedEnds.exact_iff,
    `MarkedEnds.signed_bound,
    `MarkedEnds.proper_signed_bound,
    `MarkedEnds.proper_positive_bound,
    `MarkedEnds.on_curve,
    `SignCheck.signed_iff,
    `Positive.Triple.Inspection.row_sizes,
    `Tetrahedron.rows,
    `Tetrahedron.circles,
    `ParityComparison.Chain.marked_count,
    `ParityComparison.Chain.even_fibre,
    `ParityComparison.odd_good,
    `joint_hypotheses_are_satisfiable,
    `coordinate_witness]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in roots do
    unless (← getEnv).contains n do throwError "Missing declaration {n}"
    let ax ← collectAxioms n
    unless ax.all (fun a => allowed.contains a) do
      throwError "Unexpected axiom for {n}: {ax}"
    logInfo m!"{n}   {ax}"
  logInfo m!"Axiom audit passed for {roots.size} declarations."

example {D : PD} {o : D.Orientation} {K : Knot.Link (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ}
    (surface : Knot.IsSliceSurface K F g) (diagram : D.IsDiagramOfSphere o K)
    (s : D.State) (direction : ∀ d, o.out (D.smooth s d) = !o.out d) :
    2 * (g : ℤ) ≥ D.writhe o - (D.numCircles s : ℤ) + 1 :=
  MarkedEnds.bound_for_smoothing surface diagram s direction
