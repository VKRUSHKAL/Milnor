import MarkedEnds
import Correspondence.IndependentInputs
import Correspondence.ProperInputs

/-!
Check (1.1) on a regular projection. The statement uses the signed
crossing count of the projected curve and the circles obtained by
following its arcs. It has no planar code or choice of smoothing bits.
The boundary condition here even allows tangency to the sphere.
-/
set_option autoImplicit false
noncomputable section
open Diagram GeometricCheck Specification
open scoped Manifold
namespace MarkedEnds

/-- Any representative and its regular projection can be fixed before
the surface. The two finite counts use the plane diagram itself. -/
theorem on_curve {L : Knot.Link 𝓘(ℝ, E3) E3 1} {D : PlaneDiagram 1}
    (projection : D.IsProjectionOf L)
    (F : Set E4) (g : ℕ) (smooth : Proper F) (type : Genus F g)
    (boundary : Boundary F (L 0)) :
    D.crossings.Finite ∧ Finite (SeifertCircles D) ∧
    ({p ∈ D.crossings | D.localWrithe p = 1}.ncard : ℤ) -
      ({p ∈ D.crossings | D.localWrithe p = -1}.ncard : ℤ) -
      (Nat.card (SeifertCircles D) : ℤ) + 1 ≤ 2 * (g : ℤ) := by
  obtain ⟨S,regular,genus,bdry⟩ := BoundaryPush.attainable.mp ⟨F,smooth,type,boundary⟩
  obtain ⟨K,eq,iso⟩ := Independent.choose_boundary (L := L) bdry
  have surface : Knot.IsSliceSurface K S g := filling_iff.mpr
    ⟨SurfaceCheck.neat_of_regular regular,eq,(DoubleCheck.genus_iff S g).mp genus⟩
  obtain ⟨P,o,comp,par,m⟩ := PD.exists_marking D
  change P.IsMarking o D comp par at m
  have diagram : P.IsDiagramOfSphere o K :=
    ⟨L,iso,D,⟨comp,par,m⟩,L,Knot.Link.IsotopicB.refl L,projection⟩
  have oriented : SignCheck.IsSeifert o (seifert o) := (seifert_iff o _).mpr rfl
  obtain ⟨finite,count⟩ := number_of_circles m oriented
  refine ⟨D.finite_crossings,finite,?_⟩
  rw [← D.writhe_eq_sub, ← m.writhe_eq, count]
  exact genus_bound surface diagram

#check on_curve
#print axioms on_curve
end MarkedEnds
