import MarkedEnds
import Canon.Lemmas.Knot.SeifertExistence

/-!
# Comparing the lower bound with a Seifert surface

The calculation applies to any Seifert surface with the classical Euler
characteristic. Canonical.lean constructs the surface and proves this count.
Theorem11.lean applies the comparison to that construction.
-/

set_option autoImplicit false
open Diagram
open scoped Manifold
namespace MarkedEnds

abbrev Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
variable {K : Knot.Link (𝓡 3) Sphere3 1}
  {D : PD} {o : D.Orientation}

/-- In particular the set used to define slice genus is nonempty and
its least element is attained. This uses ordinary existence of some
Seifert surface in the sphere and its push into the ball. -/
theorem least_attained (K : Knot.Link (𝓡 3) Sphere3 1) :
    ∃ F, Knot.IsSliceSurface K F (Knot.sliceGenus K) := by
  obtain ⟨F,g,h⟩ := Knot.exists_isSliceSurface K
  exact Nat.sInf_mem (s := {n | ∃ S, Knot.IsSliceSurface K S n}) ⟨g,F,h⟩

theorem slice_bound (diagram : D.IsDiagramOfSphere o K) :
    D.writhe o - (D.numCircles (seifert o) : ℤ) + 1 ≤ 2 * (Knot.sliceGenus K : ℤ) := by
  obtain ⟨_,h⟩ := least_attained K
  exact genus_bound h diagram

/-- The *conditional* minimizing statement. The hypothesis `euler` is the
classical computation of the Euler characteristic from r disks and c bands.
The surface and its type are inputs, with no minimality assumption. -/
theorem positive_minimal_of_euler (diagram : D.IsDiagramOfSphere o K)
    (positive : D.IsPositive o)
    {S : Set Sphere3} {h : ℕ} (surface : Knot.IsSeifertSurface K S)
    (type : Surface.IsOfType S h 1 0)
    (euler : 1 - 2 * (h : ℤ) = (D.numCircles (seifert o) : ℤ) - (D.numCrossings : ℤ)) :
    (∃ F, Knot.IsSliceSurface K F h) ∧ Knot.sliceGenus K = h ∧ Knot.genus K = h := by
  have lower := slice_bound diagram
  rw [Positive.writhe_positive positive] at lower
  have push := surface.exists_isSliceSurface type
  have compare := Knot.sliceGenus_le_genus (K := K) ⟨S,surface⟩
  have upper : Knot.genus K ≤ h := Nat.sInf_le
    (s := {n | ∃ W : Set Sphere3, Knot.IsSeifertSurface K W ∧ Surface.IsOfType W n 1 0})
    ⟨S,surface,type⟩
  exact ⟨push,by omega,by omega⟩

#print axioms least_attained
#print axioms slice_bound
#print axioms positive_minimal_of_euler
end MarkedEnds
