import ParityComparison
import Positive.PlaneFilm
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SliceMovie

/-!
# Genus estimate via marked ends

The surface and the specified diagram are arbitrary. Morse slicing gives
a movie. A Reidemeister sequence connects its final diagram to the one
in the statement. The count of marked ends selects a resolution.
-/

set_option autoImplicit false
noncomputable section
open scoped Manifold
open Diagram Positive

namespace MarkedEnds

variable {D : PD} {o : D.Orientation}

/-- The zero coloring keeps the original directions. The inward labels on
the last page are complementary to the labels of the planar code. -/
def seifert (o : D.Orientation) : D.State := planar D (oriented o 0)

/-- Characterize the smoothing directly by the directions at its two ends.
This test uses all the original darts, with no restriction on crossing signs. -/
theorem seifert_iff (o : D.Orientation) (s : D.State) :
    (∀ d : D.Dart, o.out (D.smooth s d) = !(o.out d)) ↔ s = seifert o := by
  have opposite : ∀ a b : Bool, bit a + bit b = 1 ↔ b = !a := by decide
  have twice (t : D.State) : planar D (planar D t) = t := by
    funext i
    simp [planar]
  have fit : (page o).fits (planar D s) 0 ↔
      ∀ d : D.Dart, o.out (D.smooth s d) = !(o.out d) := by
    rw [fits_dart, twice]
    simp only [arrow, Pi.zero_apply, add_zero, opposite]
  rw [← fit]
  constructor
  · intro hs
    obtain ⟨a, ha, h⟩ := clean_cover o (s := planar D s) (u := 0)
      ⟨hs, (clean_color o 0).2⟩
    have zero : a = 0 := color_inj D ha
    rw [zero] at h
    exact (twice s).symm.trans (congrArg (planar D) h.symm)
  · rintro rfl
    rw [seifert, twice]
    exact (clean_color o 0).1

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ}

/-- The inequality for a smooth embedded filling and any oriented diagram. -/
theorem genus_bound (surface : Knot.IsSliceSurface K F g)
    (diagram : D.IsDiagramOfSphere o K) :
    D.writhe o - (D.numCircles (seifert o) : ℤ) + 1 ≤ 2 * (g : ℤ) := by
  obtain ⟨k,M,D₀,D₁,hk,h₁,h₀,start,stop,euler,conn⟩ := surface.exists_planeMovie
  obtain ⟨Y,hY,f,hf,one⟩ := plane_film M h₀ start stop euler conn
  obtain ⟨L,hL,E,⟨comp,par,hm⟩,hE⟩ := diagram
  obtain ⟨e,he⟩ := hm.exists_componentEquiv
  let Z : Frame 1 := ⟨D,o,e⟩
  have hZ : Z.Placed E := ⟨comp,par,hm,he⟩
  have iso := Knot.Link.isotopic_of_isotopic_toSphere_both hk hL
  obtain ⟨_,a,pa⟩ := h₁
  obtain ⟨_,b,pb⟩ := hE
  have chain := numberedEquivalent_of_isotopic pa pb ((a.symm.trans iso).trans b)
  obtain ⟨v,⟨R,hR,eq⟩,hv⟩ := Z.end_count (Frame.track (hY.chain hZ chain) hf) one
  have built : R.Built (1 - 2 * (g : ℤ) + D.writhe o) := hR
  obtain ⟨l,hl,le,few⟩ := ParityComparison.estimate built
    (clean_color o 0).2 ((eq 0).trans hv) (count_fits o _ _ (clean_color o 0).1)
  change 1 - 2 * (g : ℤ) + D.writhe o ≤ (R.components l (oriented o 0) : ℤ) at le
  change R.components l (oriented o 0) ≤ D.numCircles (seifert o) at few
  omega

/-- Equivalent formulation with the smoothing specified solely by the
incoming and outgoing rays. No convention about 0 or 1 occurs here. -/
theorem bound_for_smoothing (surface : Knot.IsSliceSurface K F g)
    (diagram : D.IsDiagramOfSphere o K) (s : D.State)
    (hs : ∀ d : D.Dart, o.out (D.smooth s d) = !(o.out d)) :
    D.writhe o - (D.numCircles s : ℤ) + 1 ≤ 2 * (g : ℤ) := by
  rw [(seifert_iff o s).mp hs]
  exact genus_bound surface diagram

#check genus_bound
#check bound_for_smoothing
#print axioms genus_bound
#print axioms bound_for_smoothing

end MarkedEnds
