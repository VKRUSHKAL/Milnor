import Correspondence.BoundaryConvention
import Correspondence.DoubleModel
import Correspondence.ProjectedCurve

/-!
# Verification of the Mathlib-only specification

The equivalence `inputs_iff` concerns the hypotheses, with exactly the
same subset and numbers on each side. It precedes the inequality and
does not use it. This file imports none of the new proof.
-/
set_option autoImplicit false
noncomputable section
open Specification Diagram
open scoped Manifold
open Set Metric

namespace Independent

variable {F : Set E4} {g c r : ℕ}
  {K : Knot.Link (𝓡 3) S3 1} {L : Knot.Link 𝓘(ℝ, E3) E3 1}

theorem coordinate (L : Knot.Link 𝓘(ℝ, E3) E3 1) (t : ℝ) :
    (L.toSphere 0 t).val = stereo (L 0 t) :=
  Knot.stereoInv_coe _

/-- Pass from the boundary as an actual subset of the sphere to a
parametrized knot, changing only the parametrization of that boundary. -/
theorem choose_boundary (b : Boundary F (L 0)) :
    ∃ K : Knot.Link (𝓡 3) S3 1,
      F ∩ sphere 0 1 = range (fun t => (K 0 t).val) ∧ K.IsotopicB L.toSphere := by
  obtain ⟨H,d,a,b⟩ := b
  let J := L.toSphere.mapDiffeo (H 1).symm
  have j (t : ℝ) : H 1 (J 0 t) = L.toSphere 0 t := by simp [J]
  refine ⟨J,?_,StatementCheck.ambient_iff.mpr ⟨H,d,a,j⟩⟩
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    let y : S3 := ⟨x,hx'⟩
    obtain ⟨t,e⟩ := (b y).mp hx
    have z : H 1 y = L.toSphere 0 t := Subtype.ext (e.trans (coordinate L t).symm)
    exact ⟨t,congrArg Subtype.val ((H 1).injective ((j t).trans z.symm))⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(b _).mpr ⟨t,by rw [j,coordinate]⟩,(J 0 t).property⟩

theorem boundary (eq : F ∩ sphere 0 1 = range (fun t => (K 0 t).val))
    (e : K.IsotopicB L.toSphere) : Boundary F (L 0) := by
  obtain ⟨H,d,a,b⟩ := StatementCheck.ambient_iff.mp e
  refine ⟨H,d,a,?_⟩
  intro x
  constructor
  · intro hx
    have f : x.val ∈ F ∩ sphere 0 1 := ⟨hx,x.property⟩
    rw [eq] at f
    obtain ⟨t,h⟩ := f
    have u : K 0 t = x := Subtype.ext h
    exact ⟨t,by rw [← u,b,coordinate]⟩
  · rintro ⟨t,h⟩
    have u : H 1 x = L.toSphere 0 t := Subtype.ext (h.trans (coordinate L t).symm)
    have k : K 0 t = x := (H 1).injective ((b t).trans u.symm)
    have f : x.val ∈ F ∩ sphere 0 1 := by rw [eq];exact ⟨t,congrArg Subtype.val k⟩
    exact f.1

/-- The definition in terms of the projected curve has no smooth
filling hypothesis beyond `Embedded` and the standard topological type. -/
theorem inputs_iff :
    (Embedded F ∧ Genus F g ∧ ∃ γ : ℝ → E3,
      Specification.Positive γ ∧ Boundary F γ ∧
      (crossings (plane γ)).ncard = c ∧ Nat.card (Circles (plane γ)) = r) ↔
    (∃ K : Knot.Link (𝓡 3) S3 1, Knot.IsSliceSurface K F g ∧
      ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.IsPositive o ∧
        P.numCrossings = c ∧ P.numCircles (fun _ => false) = r) := by
  constructor
  · rintro ⟨smooth,type,γ,pos,b,rfl,rfl⟩
    obtain ⟨L,D,rfl,p,s⟩ := CurveCheck.to_projection pos
    obtain ⟨K,hK,m⟩ := choose_boundary (L := L) b
    have surf : Knot.IsSliceSurface K F g := GeometricCheck.filling_iff.mpr
      ⟨SurfaceCheck.neat_of_regular smooth,hK,(DoubleCheck.genus_iff F g).mp type⟩
    have eq := CurveCheck.same_curve p
    let e := CurveCheck.circles eq
    have _ := (CurveCheck.finite pos).2
    exact ⟨K,surf,StatementCheck.counts_iff.mpr ⟨L,D,m,p,s,D.finite_crossings,
      Finite.of_surjective e.symm e.symm.surjective,by rw [CurveCheck.crossing_set eq],
      Nat.card_congr e⟩⟩
  · rintro ⟨K,f,a⟩
    obtain ⟨charts,b,t⟩ := GeometricCheck.filling_iff.mp f
    obtain ⟨L,D,m,p,s,_,_,rfl,rfl⟩ := StatementCheck.counts_iff.mp a
    have eq := CurveCheck.same_curve p
    exact ⟨SurfaceCheck.regular_of_neat charts,(DoubleCheck.genus_iff F g).mpr t,
      L 0,CurveCheck.from_projection p s,boundary b m,by rw [CurveCheck.crossing_set eq],
      Nat.card_congr (CurveCheck.circles eq).symm⟩

/-- The map used for the surface has no role in specifying its genus.
We independently recover twice the genus from circle-valued functions on F. -/
theorem genus_rank {γ : ℝ → E3} (smooth : Embedded F) (type : Genus F g)
    (pos : Specification.Positive γ) (b : Boundary F γ) :
    Module.Finite ℤ (Bruschlinsky.H1 F) ∧ Module.finrank ℤ (Bruschlinsky.H1 F) = 2 * g := by
  obtain ⟨_,f,_⟩ := inputs_iff.mp ⟨smooth,type,γ,pos,b,rfl,rfl⟩
  exact SurfaceCheck.rank f


end Independent
