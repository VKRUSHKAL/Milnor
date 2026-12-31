import Correspondence.IndependentInputs
import Correspondence.Signed

/-!
# Comparing all signed inputs before proving the inequality

Neither MarkedEnds nor the resolution argument is imported. Each direction
keeps the subset of four-space, the genus, the writhe and the circle count.
-/

set_option autoImplicit false
noncomputable section
open Specification Diagram GeometricCheck
open scoped ContDiff Manifold
namespace SignedInputs

variable {γ : ℝ → E3} {L : Knot.Link 𝓘(ℝ,E3) E3 1} {D : PlaneDiagram 1}

/-- Build the link and the actual projected plane diagram, with the specified
function as parametrization. Transversality is independent of the sign. -/
theorem to_projection (h : RegularProjection γ) :
    ∃ (L : Knot.Link 𝓘(ℝ,E3) E3 1) (D : PlaneDiagram 1),
      L 0 = γ ∧ D.IsProjectionOf L := by
  obtain ⟨smooth,per,inj,imm,three,trans⟩ := h
  have vel (t : ℝ) : deriv (plane γ) t = vertProj (deriv γ t) :=
    deriv_vertProj_comp (smooth.differentiable (by simp) t)
  have nz (t : ℝ) : vertProj (deriv γ t) ≠ 0 := by rw [← vel]; exact imm t
  have nz' (t : ℝ) : deriv γ t ≠ 0 := by
    intro z
    apply nz t
    rw [z]
    ext i
    fin_cases i <;> rfl
  let M : Knot.Link 𝓘(ℝ,E3) E3 1 := Knot.Link.ofContDiff (fun _ => γ)
    (fun _ => smooth) (fun _ => per) (fun _ => nz')
    (fun i j s t e => ⟨Subsingleton.elim i j,inj s t e⟩)
  have independent (i j : Fin 1) (s t : ℝ) (e : vertProj (M i s) = vertProj (M j t))
      (ne : ¬ SameParam i j s t) :
      LinearIndependent ℝ ![vertProj (deriv (M i) s),vertProj (deriv (M j) t)] := by
    apply linearIndependent_of_planeDet_ne_zero
    change planeDet (vertProj (deriv γ s)) (vertProj (deriv γ t)) ≠ 0
    rw [← vel,← vel]
    exact trans s t e (fun h => ne ⟨Subsingleton.elim i j,h⟩)
  have no_three (i j k : Fin 1) (s t u : ℝ) (a : vertProj (M i s) = vertProj (M j t))
      (b : vertProj (M j t) = vertProj (M k u)) :
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u :=
    (three s t u a b).imp (And.intro (Subsingleton.elim i j))
      (Or.imp (And.intro (Subsingleton.elim j k)) (And.intro (Subsingleton.elim i k)))
  exact ⟨M,_,rfl,PlaneDiagram.isProjectionOf_ofLink M (fun _ => nz) independent no_three⟩

theorem from_projection (p : D.IsProjectionOf L) : RegularProjection (L 0) := by
  refine ⟨L.contDiff 0,L.periodic 0,fun _ _ h => (L.injective h).2,?_,?_,?_⟩
  · rw [← CurveCheck.same_curve p 0]
    exact D.deriv_ne_zero 0
  · rw [← CurveCheck.same_curve p 0]
    intro s t u a b
    exact (D.no_triple a b).imp And.right (Or.imp And.right And.right)
  · unfold area
    rw [← CurveCheck.same_curve p 0]
    intro s t e n
    exact D.planeDet_deriv_ne_zero e (fun h => n h.2)

/-- The signed sets are sets of plane points, so do not double-count the
two visits to a crossing or count any of the periodic lifts separately. -/
theorem crossing_set (p : D.IsProjectionOf L) (ε : ℤ) :
    {z ∈ D.crossings | D.localWrithe z = ε} = crossingSet (L 0) ε := by
  have E := CurveCheck.same_curve p
  ext z
  constructor
  · rintro ⟨hz,hw⟩
    obtain ⟨i,j,s,t,h,k,n,over,_⟩ := D.exists_over_of_mem_crossings hz
    have e := h.trans k.symm
    have lt := (p.2 _ _ _ _ e n).mp over
    have lw := D.localWrithe_of_over e n over
    rw [h,hw,E i,E j] at lw
    rw [E i] at h
    rw [E j] at k
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0] at lt
    exact ⟨s,t,h,k,fun r => n ⟨Subsingleton.elim i j,r⟩,lt,lw.symm⟩
  · rintro ⟨s,t,h,k,n,lt,hw⟩
    rw [← E 0] at h k
    have e := h.trans k.symm
    have ne : ¬ SameParam (0 : Fin 1) 0 s t := fun a => n a.2
    have over := (p.2 _ _ _ _ e ne).mpr lt
    have lw := D.localWrithe_of_over e ne over
    rw [h,E 0] at lw
    exact ⟨⟨0,0,s,t,h,k,ne⟩,lw.trans hw⟩

theorem writhe_eq (p : D.IsProjectionOf L) : D.writhe = Specification.writhe (L 0) := by
  rw [D.writhe_eq_sub,crossing_set p 1,crossing_set p (-1)]
  rfl

variable {F : Set E4} {g r : ℕ} {w : ℤ}

/-- No estimate occurs on either side. Every particular regular projection is
sent to a code, and every permitted code has a regular representative. -/
theorem inputs_iff :
    (Embedded F ∧ Genus F g ∧ ∃ γ : ℝ → E3,
      RegularProjection γ ∧ Boundary F γ ∧ Specification.writhe γ = w ∧
        Nat.card (Circles (plane γ)) = r) ↔
    (∃ K : Knot.Link (𝓡 3) S3 1, Knot.IsSliceSurface K F g ∧
      ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
        P.writhe o = w ∧ P.numCircles (SignCheck.signState o) = r) := by
  constructor
  · rintro ⟨smooth,type,γ,reg,b,rfl,rfl⟩
    obtain ⟨L,D,rfl,p⟩ := to_projection reg
    obtain ⟨K,hK,m⟩ := Independent.choose_boundary (L := L) b
    have surf : Knot.IsSliceSurface K F g := filling_iff.mpr
      ⟨SurfaceCheck.neat_of_regular smooth,hK,(DoubleCheck.genus_iff F g).mp type⟩
    obtain ⟨P,o,c,t,mark⟩ := PD.exists_marking D
    change P.IsMarking o D c t at mark
    have hs := number_of_circles mark ((SignCheck.signed_iff o _).mpr rfl)
    exact ⟨K,surf,P,o,⟨L,m,D,⟨c,t,mark⟩,L,Knot.Link.IsotopicB.refl L,p⟩,
      mark.writhe_eq.trans (writhe_eq p),
      hs.2.symm.trans (Nat.card_congr (CurveCheck.circles (CurveCheck.same_curve p)))⟩
  · rintro ⟨K,f,P,o,⟨L,hK,D,⟨c,t,mark⟩,M,hL,p⟩,rfl,rfl⟩
    obtain ⟨charts,b,type⟩ := filling_iff.mp f
    have hs := number_of_circles mark ((SignCheck.signed_iff o _).mpr rfl)
    exact ⟨SurfaceCheck.regular_of_neat charts,(DoubleCheck.genus_iff F g).mpr type,
      M 0,from_projection p,Independent.boundary b (hK.trans hL.toSphere),
      (mark.writhe_eq.trans (writhe_eq p)).symm,
      (Nat.card_congr (CurveCheck.circles (CurveCheck.same_curve p))).symm.trans hs.2⟩

theorem finite (reg : RegularProjection γ) :
    (crossings (plane γ)).Finite ∧ Finite (Circles (plane γ)) := by
  obtain ⟨L,D,rfl,p⟩ := to_projection reg
  obtain ⟨P,o,c,t,mark⟩ := PD.exists_marking D
  change P.IsMarking o D c t at mark
  have _ := (number_of_circles mark ((SignCheck.signed_iff o _).mpr rfl)).1
  let e := CurveCheck.circles (CurveCheck.same_curve p)
  exact ⟨CurveCheck.crossing_set (CurveCheck.same_curve p) ▸ D.finite_crossings,
    Finite.of_surjective e e.surjective⟩

#print axioms inputs_iff
#print axioms finite
end SignedInputs
