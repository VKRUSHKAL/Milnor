import Canonical
import Consequence
import Correspondence.Seifert
import Canon.Lemmas.Surface.TypeGenus

/-!
# Theorem 1.1

The lower bound for arbitrary diagrams is MarkedEnds.genus_bound.
The positive case compares it to the geometric Seifert construction.
Existence of the construction, and the topology and count of the
resulting surface, are proved independently in Canonical.lean.
-/

set_option autoImplicit false
noncomputable section
open Diagram
open scoped Manifold
namespace MarkedEnds

variable {K : Canonical.SphereKnot} {P : PD} {o : P.Orientation}

/-- The boundary state used by the lower bound is precisely the resolution
used to index the disks in the geometric construction. -/
theorem same_resolution (o : P.Orientation) :
    seifert o = P.seifertResolution o :=
  (SignCheck.signed_iff o _).mp ((seifert_iff o _).mpr rfl)

/-- No genus requirement enters this definition. For a fixed plane drawing
the more precise predicate is Canonical.ForProjection. -/
def IsCanonical (o : P.Orientation) (K : Canonical.SphereKnot) (S : Set Canonical.Sphere) :=
  ∃ D, Canonical.BuiltFrom o D K S

theorem exists_canonical (diagram : P.IsDiagramOfSphere o K) :
    ∃ S, IsCanonical o K S := by
  obtain ⟨L,hK,D,mark,hD⟩ := diagram
  obtain ⟨S,E,_,built⟩ := Canonical.exists_for_projection hK mark hD
  exact ⟨S,E,built⟩

/-- The actual surface obtained by this construction, with any of the
allowed choices of layout and cups, minimizes genus in both dimensions. -/
theorem canonical_minimizes (diagram : P.IsDiagramOfSphere o K) (pos : P.IsPositive o)
    {S : Set Canonical.Sphere} (built : IsCanonical o K S) :
    Knot.IsSeifertSurface K S ∧ Surface.IsOfType S (Knot.sliceGenus K) 1 0 ∧
    Knot.genus K = Knot.sliceGenus K ∧
    2 * (Knot.sliceGenus K : ℤ) = P.writhe o - (P.numCircles (seifert o) : ℤ) + 1 := by
  obtain ⟨D,hD⟩ := built
  obtain ⟨surface,h,type,count⟩ := Canonical.type_and_count hD
  rw [← same_resolution o] at count
  have euler : 1 - 2 * (h : ℤ) = (P.numCircles (seifert o) : ℤ) - (P.numCrossings : ℤ) := by
    omega
  obtain ⟨_,least,three⟩ := positive_minimal_of_euler diagram pos surface type euler
  rw [least, Positive.writhe_positive pos]
  exact ⟨surface,type,three,by omega⟩

/-- Express the conclusion as an equality for the genus of the surface
when its topological type is given independently. -/
theorem genus_of_canonical (diagram : P.IsDiagramOfSphere o K) (pos : P.IsPositive o)
    {S : Set Canonical.Sphere} (built : IsCanonical o K S)
    {g : ℕ} (type : Surface.IsOfType S g 1 0) :
    g = Knot.sliceGenus K ∧ 2 * (g : ℤ) =
      P.writhe o - (P.numCircles (seifert o) : ℤ) + 1 := by
  obtain ⟨_,h,_,eq⟩ := canonical_minimizes diagram pos built
  have E := type.genus_unique h
  exact ⟨E, by rw [E]; exact eq⟩

/-- Both clauses of Theorem 1.1. A surface is quantified only in the
first clause. The positive conclusion includes an actual Seifert surface
and applies to every realization of the specified construction. -/
theorem theorem_1_1 (diagram : P.IsDiagramOfSphere o K) :
    (∀ (F : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ), Knot.IsSliceSurface K F g →
      P.writhe o - (P.numCircles (seifert o) : ℤ) + 1 ≤ 2 * (g : ℤ)) ∧
    (P.IsPositive o →
      (∃ S, IsCanonical o K S) ∧
      (∀ S, IsCanonical o K S →
        Knot.IsSeifertSurface K S ∧ Surface.IsOfType S (Knot.sliceGenus K) 1 0) ∧
      (∃ F, Knot.IsSliceSurface K F (Knot.sliceGenus K)) ∧
      Knot.genus K = Knot.sliceGenus K ∧
      2 * (Knot.sliceGenus K : ℤ) = P.writhe o - (P.numCircles (seifert o) : ℤ) + 1) := by
  refine ⟨fun _ _ f => genus_bound f diagram,?_⟩
  intro pos
  obtain ⟨S,built⟩ := exists_canonical diagram
  have step := canonical_minimizes diagram pos built
  refine ⟨⟨S,built⟩,?_,step.1.exists_isSliceSurface step.2.1,step.2.2⟩
  intro T t
  have h := canonical_minimizes diagram pos t
  exact ⟨h.1,h.2.1⟩

/-- Fix a particular regular plane projection before choosing a surface.
This version retains the plane isotopy to the straightened crossing windows. -/
theorem positive_at_projection {D : PlaneDiagram 1} {L : Canonical.SpaceKnot}
    (k : K.IsotopicB L.toSphere) (mark : P.Presents o D)
    (d : D.IsDiagramOf L) (pos : P.IsPositive o) :
    (∃ S, Canonical.ForProjection o D K S) ∧
    ∀ S, Canonical.ForProjection o D K S →
      Knot.IsSeifertSurface K S ∧ Surface.IsOfType S (Knot.sliceGenus K) 1 0 := by
  refine ⟨Canonical.exists_for_projection k mark d, ?_⟩
  rintro S ⟨E,_,built⟩
  have h := canonical_minimizes (P := P) (K := K) ⟨L,k,D,mark,d⟩ pos (S := S) ⟨E,built⟩
  exact ⟨h.1,h.2.1⟩

#check theorem_1_1
#print axioms same_resolution
#print axioms canonical_minimizes
#print axioms theorem_1_1
#print axioms positive_at_projection
end MarkedEnds
