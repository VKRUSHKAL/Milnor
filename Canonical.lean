import Canon.Lemmas.Knot.SeifertAlgorithm.Main
import Canon.Lemmas.Knot.SeifertAlgorithm.Planar
import Canon.Lemmas.Knot.SeifertAlgorithm.BandModel
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Diagram.CircleCard

/-!
# The canonical Seifert surface for a specified diagram

The layout, cups, bands and genus calculation come from *Quantum topology
in Lean*, copyright 2026 Anthropic PBC, Apache-2.0. The passage from a
diagram to a layout and its boundary link is adapted from
Canon/Lemmas/Knot/SeifertAlgorithm/Planar.lean. We retain the layout of
the given diagram and the union of its cups and bands, then transport it
to the specified knot in the sphere.

No genus lower bound or positive-knot invariant is used here.
-/

set_option autoImplicit false
noncomputable section
open Diagram Knot.SeifertAlgorithm
open scoped ContDiff Manifold
namespace MarkedEnds.Canonical

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev SphereKnot := Knot.Link (𝓡 3) Sphere 1
abbrev SpaceKnot := Knot.Link (𝓡 3) E3 1

variable {K : SphereKnot} {P : PD} {o : P.Orientation}
  {D D₀ : PlaneDiagram 1} {S : Set Sphere}

/-- An actual realization of Seifert's construction. In a straightened
projection D, take the disjoint disks under the resolved circles, attach
the model bands at the crossings, and use an ambient isotopy on the sphere
to return the boundary to K. This predicate has no genus or Euler condition. -/
def BuiltFrom (o : P.Orientation) (D : PlaneDiagram 1) (K : SphereKnot)
    (S : Set Sphere) : Prop :=
  ∃ (par step : P.Dart → ℝ) (l : ℝ)
    (cup : P.Circle (P.seifertResolution o) → Set E3) (L : SpaceKnot)
    (H : ℝ → Sphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sphere),
    IsLayout o D par step l ∧ D.IsProjectionOf L ∧
    L.carrier = (layoutPicture o D par step l bandModel).edge bandModel ∧
    IsCupSystem (layoutPicture o D par step l bandModel).circle cup ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Sphere => H p.1 p.2) ∧
    H 0 = Diffeomorph.refl (𝓡 3) Sphere ∞ ∧ L.toSphere.mapDiffeo (H 1) = K ∧
    S = (H 1) '' (Knot.stereoInv '' ((layoutPicture o D par step l bandModel).surface bandModel cup))

/-- The planar diagram may first be straightened by a numbered plane
isotopy. This retains the original plane representative, not only its code. -/
def ForProjection (o : P.Orientation) (D₀ : PlaneDiagram 1) (K : SphereKnot)
    (S : Set Sphere) : Prop :=
  ∃ D : PlaneDiagram 1, D₀.NumberedIsotopic D ∧ BuiltFrom o D K S

/-- Every specified plane representative admits the construction. -/
theorem exists_for_projection {L : SpaceKnot} (hK : K.IsotopicB L.toSphere)
    (mark : P.Presents o D₀) (diagram : D₀.IsDiagramOf L) :
    ∃ S, ForProjection o D₀ K S := by
  obtain ⟨D,par,step,l,iso,layout⟩ := exists_isLayout mark
  obtain ⟨J,projection,carrier⟩ := layout.exists_link bandModel
  have edge : J.carrier = (layoutPicture o D par step l bandModel).edge bandModel := by
    rw [carrier, ← layout.iUnion_circle_diff bandModel]
    rfl
  obtain ⟨cup,hcup⟩ := (layout.isValid bandModel).exists_isCupSystem
  have motion := hK.trans ((iso.isDiagramOf diagram).isotopic projection.isDiagramOf).toSphere
  obtain ⟨H,d,h0,h1⟩ := motion.symm.exists_diffeomorph_family_sphere
  exact ⟨_,D,iso,par,step,l,cup,J,H,layout,projection,edge,hcup,d,h0,Knot.Link.ext h1,rfl⟩

/-- The genus follows from the topology of this surface of cups and bands.
The formula holds for every such choice, with no assumption on signs. -/
theorem type_and_count (built : BuiltFrom o D K S) :
    Knot.IsSeifertSurface K S ∧ ∃ h : ℕ, Surface.IsOfType S h 1 0 ∧
      2 * h + P.numCircles (P.seifertResolution o) = P.numCrossings + 1 := by
  obtain ⟨par,step,l,cup,L,H,layout,_,edge,hcup,_,_,h1,rfl⟩ := built
  obtain ⟨g,surface,type,count⟩ :=
    (layout.isValid bandModel).isSeifertSurface_surface hcup L edge
  have carry : K.carrier = (H 1) '' L.toSphere.carrier := by
    rw [← h1]
    exact Knot.Link.carrier_mapDiffeo L.toSphere (H 1)
  have t := Knot.isOfType_stereoInv_image type
  rw [PD.card_circle, Fintype.card_fin] at count
  exact ⟨surface.toSphere.image (H 1) le_rfl carry, g,
    t.of_homeomorph ((H 1).toHomeomorph.image _), count⟩

#print axioms exists_for_projection
#print axioms type_and_count

end MarkedEnds.Canonical
