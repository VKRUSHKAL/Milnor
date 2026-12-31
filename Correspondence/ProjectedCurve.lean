import Correspondence.Specification
import Correspondence.GeometricStatement
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet

/-!
# From a periodic space curve to a positive regular diagram and back

Both directions preserve the actual functions. The identification of
smoothed components is an equivalence on quotients.
-/

set_option autoImplicit false
noncomputable section
open Specification Diagram
open scoped ContDiff Manifold
namespace CurveCheck

variable {γ : ℝ → E3} {d : ℝ → E2} {L : Knot.Link 𝓘(ℝ, E3) E3 1} {D : PlaneDiagram 1}

def Right (D : PlaneDiagram 1) (L : Knot.Link 𝓘(ℝ, E3) E3 1) : Prop :=
  ∀ i j u v, D i u = D j v → L j v 2 < L i u 2 →
    0 < planeDet (deriv (D i) u) (deriv (D j) v)

theorem same_curve (p : D.IsProjectionOf L) (i : Fin 1) : D i = plane (L 0) := by
  rw [Subsingleton.elim i 0]
  exact funext (p.1 0)

theorem from_projection (p : D.IsProjectionOf L) (r : Right D L) : Specification.Positive (L 0) := by
  refine ⟨L.contDiff 0,L.periodic 0,fun s t h => (L.injective h).2,?_,?_,?_⟩
  · rw [← same_curve p 0]
    exact D.deriv_ne_zero 0
  · rw [← same_curve p 0]
    intro s t u a b
    exact (D.no_triple a b).imp And.right (Or.imp And.right And.right)
  · rw [← same_curve p 0]
    exact r 0 0

theorem to_projection (h : Specification.Positive γ) :
    ∃ (L : Knot.Link 𝓘(ℝ, E3) E3 1) (D : PlaneDiagram 1),
      L 0 = γ ∧ D.IsProjectionOf L ∧ Right D L := by
  obtain ⟨smooth,per,inj,imm,three,pos⟩ := h
  have vel (t : ℝ) : deriv (plane γ) t = vertProj (deriv γ t) :=
    deriv_vertProj_comp (smooth.differentiable (by simp) t)
  have nz (t : ℝ) : vertProj (deriv γ t) ≠ 0 := by rw [← vel];exact imm t
  have nz' (t : ℝ) : deriv γ t ≠ 0 := by
    intro z
    apply nz t
    rw [z]
    ext i
    fin_cases i <;> rfl
  let M : Knot.Link 𝓘(ℝ, E3) E3 1 := Knot.Link.ofContDiff (fun _ => γ)
    (fun _ => smooth) (fun _ => per) (fun _ => nz')
    (fun i j s t e => ⟨Subsingleton.elim i j,inj s t e⟩)
  have independent (i j : Fin 1) (s t : ℝ) (e : vertProj (M i s) = vertProj (M j t))
      (ne : ¬ SameParam i j s t) :
      LinearIndependent ℝ ![vertProj (deriv (M i) s),vertProj (deriv (M j) t)] := by
    have diff : γ s 2 ≠ γ t 2 := fun e' =>
      ne ⟨Subsingleton.elim i j, inj _ _ (eq_of_vertProj_eq_of_apply_two_eq e e')⟩
    apply linearIndependent_of_planeDet_ne_zero
    change planeDet (vertProj (deriv γ s)) (vertProj (deriv γ t)) ≠ 0
    rw [← vel,← vel]
    rcases lt_or_gt_of_ne diff with lo|hi
    · have a : 0 < planeDet (deriv (plane γ) t) (deriv (plane γ) s) := pos t s e.symm lo
      unfold planeDet at a ⊢
      nlinarith
    · exact ne_of_gt (pos s t e hi)
  have no_three (i j k : Fin 1) (s t u : ℝ) (a : vertProj (M i s) = vertProj (M j t))
      (b : vertProj (M j t) = vertProj (M k u)) :
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u :=
    (three s t u a b).imp (And.intro (Subsingleton.elim i j))
      (Or.imp (And.intro (Subsingleton.elim j k)) (And.intro (Subsingleton.elim i k)))
  exact ⟨M,_,rfl,PlaneDiagram.isProjectionOf_ofLink M (fun _ => nz) independent no_three,
    fun _ _ => pos⟩

theorem crossing_set (eq : ∀ i, D i = d) : D.crossings = crossings d := by
  ext z
  constructor
  · rintro ⟨i,j,s,t,u,v,n⟩
    rw [eq i] at u
    rw [eq j] at v
    exact ⟨s,t,u,v,fun w => n ⟨Subsingleton.elim i j,w⟩⟩
  · rintro ⟨s,t,u,v,n⟩
    exact ⟨0,0,s,t,by rw [eq 0];exact u,by rw [eq 0];exact v,fun w => n w.2⟩

private def visit (eq : ∀ i, D i = d) : GeometricCheck.Visit D ≃ Visit d where
  toFun p := ⟨p.val.2,by rw [← crossing_set eq,← eq p.val.1];exact p.property⟩
  invFun p := ⟨(0,p.val),by rw [crossing_set eq];change D 0 _ ∈ _;rw [eq 0];exact p.property⟩
  left_inv x := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

private theorem step (eq : ∀ i, D i = d) (x y : GeometricCheck.Visit D) :
    GeometricCheck.follows x y ↔ follows (visit eq x) (visit eq y) := by
  have m (i j : Fin 1) (s t : ℝ) : SameParam i j s t ↔ same s t :=
    ⟨And.right,And.intro (Subsingleton.elim i j)⟩
  simp only [GeometricCheck.follows,follows,visit,Equiv.coe_fn_mk,m,eq,crossing_set eq]

private theorem send {X Y : Type} {a : X → X → Prop} {b : Y → Y → Prop} (e : X → Y)
    (m : ∀ x y, a x y → b (e x) (e y)) {x y : X} (h : Relation.EqvGen a x y) :
    Relation.EqvGen b (e x) (e y) := by
  induction h with
  | rel x y h => exact .rel _ _ (m x y h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

private def classes {X Y : Type} {a : X → X → Prop} {b : Y → Y → Prop} (e : X ≃ Y)
    (m : ∀ x y, a x y ↔ b (e x) (e y)) :
    Quotient (Relation.EqvGen.setoid a) ≃ Quotient (Relation.EqvGen.setoid b) := by
  apply Quotient.congr e
  intro x y
  change Relation.EqvGen a x y ↔ Relation.EqvGen b (e x) (e y)
  refine ⟨send e (fun x y => (m x y).mp),?_⟩
  have back (s t : Y) (h : b s t) : a (e.symm s) (e.symm t) :=
    (m _ _).mpr (by simpa using h)
  intro h
  simpa using send e.symm back h

private theorem empty (eq : ∀ i, D i = d) (i : Fin 1) :
    (∀ t, D i t ∉ D.crossings) ↔ crossings d = ∅ := by
  rw [eq i,crossing_set eq]
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨s,t,e,e',n⟩ := hp
    exact h s ⟨s,t,rfl,e'.trans e.symm,n⟩
  · intro none
    simp [none]

/-- In particular the zero-crossing case is part of the same equivalence. -/
def circles (eq : ∀ i, D i = d) : GeometricCheck.SeifertCircles D ≃ Circles d :=
  Equiv.sumCongr (classes (visit eq) (step eq)) {
    toFun := fun i => ⟨(),(empty eq i.val).mp i.property⟩
    invFun := fun u => ⟨0,(empty eq 0).mpr u.property⟩
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }

theorem finite (h : Specification.Positive γ) :
    (crossings (plane γ)).Finite ∧ Finite (Circles (plane γ)) := by
  obtain ⟨L,D,rfl,p,r⟩ := to_projection h
  obtain ⟨P,o,c,t,m⟩ := PD.exists_marking D
  change P.IsMarking o D c t at m
  have hp := GeometricCheck.positive m (fun i j u v e ne a => r i j u v e ((p.2 _ _ _ _ e ne).mp a))
  have _ := (GeometricCheck.number_of_circles m ((SignCheck.oriented_iff _ hp _).mpr rfl)).1
  let e := circles (same_curve p)
  exact ⟨crossing_set (same_curve p) ▸ D.finite_crossings,Finite.of_surjective e e.surjective⟩

end CurveCheck
