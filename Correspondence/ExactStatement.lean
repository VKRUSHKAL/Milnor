import Correspondence.SurfaceRank
import Correspondence.Transverse
import Canon.Lemmas.Knot.Sphere

/-!
# Compare hypotheses before comparing conclusions

For each fixed knot, subset, and triple of numbers, prove that the
original hypotheses are equivalent to intrinsic surface data and the
existence of a regular projection with the same two counts. This comparison
does not need the genus inequality, even in the reverse direction.
-/

set_option autoImplicit false
noncomputable section
open Diagram GeometricCheck SurfaceCheck
open scoped Manifold ContDiff
open Metric Set
namespace StatementCheck

variable {K : Knot.Link (𝓡 3) (sphere (0 : R4) 1) 1} {S : Set R4} {g c r : ℕ}

/-- A smooth space representative of the knot projects regularly.
At each crossing order the tangents by decreasing height. Count distinct
double points and the components of the directed smoothing. -/
def Picture (K : Knot.Link (𝓡 3) (sphere (0 : R4) 1) 1) (c r : ℕ) : Prop :=
  ∃ (L : Knot.Link 𝓘(ℝ, R3) R3 1) (D : PlaneDiagram 1),
    K.IsotopicB L.toSphere ∧ D.IsProjectionOf L ∧
    (∀ i j u v, D i u = D j v → L j v 2 < L i u 2 →
      0 < planeDet (deriv (D i) u) (deriv (D j) v)) ∧
    D.crossings.Finite ∧ Finite (SeifertCircles D) ∧
    D.crossings.ncard = c ∧ Nat.card (SeifertCircles D) = r

/-- Equality of the sets of attainable pairs of counts, for each fixed
boundary knot. The diagram need have no relation to a filling. -/
theorem counts_iff :
    (∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.IsPositive o ∧
      P.numCrossings = c ∧ P.numCircles (fun _ => false) = r) ↔ Picture K c r := by
  constructor
  · rintro ⟨P,o,⟨L,hK,D,⟨comp,par,m⟩,L',hL,hD⟩,pos,rfl,rfl⟩
    have rp := (positive_iff m).mp pos
    have hc : P.numCrossings = D.crossings.ncard := m.numCrossings_eq
    have hs := number_of_circles m ((SignCheck.oriented_iff _ pos _).mpr rfl)
    refine ⟨L',D,hK.trans hL.toSphere,hD,?_,D.finite_crossings,hs.1,hc.symm,hs.2⟩
    intro i j u v eq lt
    have ne : ¬ SameParam i j u v := by
      intro s
      have e : L' i u = L' j v := by
        obtain ⟨rfl,a,h⟩ := s
        have e : u = v + a * (2 * Real.pi) := by linarith
        simpa only [e, zsmul_eq_mul] using (L'.periodic i).zsmul a v
      rw [e] at lt
      exact lt_irrefl _ lt
    exact rp _ _ _ _ eq ne ((hD.2 _ _ _ _ eq ne).mpr lt)
  · rintro ⟨L,D,hK,hD,h,_,_,rfl,rfl⟩
    have rp : RightHanded D := fun i j u v eq ne over =>
      h i j u v eq ((hD.2 _ _ _ _ eq ne).mp over)
    obtain ⟨P,o,comp,par,m⟩ := PD.exists_marking D
    change P.IsMarking o D comp par at m
    have pos := (positive_iff m).mpr rp
    have hs := number_of_circles m ((SignCheck.oriented_iff _ pos _).mpr rfl)
    exact ⟨P,o,⟨L,hK,D,⟨comp,par,m⟩,L,Knot.Link.IsotopicB.refl L,hD⟩,
      pos,m.numCrossings_eq,hs.2.symm⟩

/-- The same input data on either side, for the very same K, S, g, c, r.
No inequality occurs on either side. -/
theorem inputs_iff_charts :
    (Knot.IsSliceSurface K S g ∧
      ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.IsPositive o ∧
        P.numCrossings = c ∧ P.numCircles (fun _ => false) = r) ↔
    (IsCompact S ∧ IsConnected S ∧ Neat S ∧
      S ∩ sphere 0 1 = range (fun t => (K 0 t).val) ∧ Orientable S ∧
      Module.finrank ℤ (Bruschlinsky.H1 S) = 2 * g) ∧ Picture K c r :=
  and_congr filling_iff_rank counts_iff

/-- Replace the simultaneous charts by ordinary regular defining equations
in four-space, transverse to the unit sphere. -/
theorem inputs_iff :
    (Knot.IsSliceSurface K S g ∧
      ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.IsPositive o ∧
        P.numCrossings = c ∧ P.numCircles (fun _ => false) = r) ↔
    (IsCompact S ∧ IsConnected S ∧ Regular S ∧
      S ∩ sphere 0 1 = range (fun t => (K 0 t).val) ∧ Orientable S ∧
      Module.finrank ℤ (Bruschlinsky.H1 S) = 2 * g) ∧ Picture K c r := by
  rw [← neat_iff_regular,inputs_iff_charts]


end StatementCheck
