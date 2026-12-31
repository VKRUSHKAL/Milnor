import Positive.Seat
import Positive.Placement

/-!
# The incident curves of a geometric saddle

We use the marking and branch lemmas of Quantum topology in Lean.
The choice of numbering for the circles disjoint from the disk follows
Canon/Lemmas/Diagram/SaddleBridge.lean (copyright 2026 Anthropic PBC,
Apache-2.0). Here we stop at incidence of curves. No merge or split
classification of the auxiliary code is needed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD Diagram.PlaneDiagram Metric
namespace Positive
namespace Seat

variable {m n : ℕ} {D : PlaneDiagram m} {D' : PlaneDiagram n}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

abbrev Remote (D : PlaneDiagram m) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :=
  {i : Fin m // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r}

theorem side {Q : PD} {c : Q.Crossing} {b : Bool} {out : Q.Dart → Bool}
    {comp : Q.Dart → Fin m} {par : Q.Dart → ℝ}
    (hm : Q.IsSaddleMarking c out D x r comp par) (ha : Q.HasSaddleArcs c b D x r comp par)
    {o : (Q.resolve c b).Orientation} (ho : ∀ u, o.out u = out (Q.resolveDart c b u))
    (γ : Fin Q.loops ≃ Remote D x r) :
    ∃ e : (Q.resolve c b).Component ≃ Fin m, Frame.Placed ⟨_,o,e⟩ D ∧
      (∀ u, e ((Q.resolve c b).componentOf u) = comp (Q.resolveDart c b u)) ∧
      (∀ l, e ((Q.resolve c b).loopComponent (Saddle.old c b l)) = (γ l).val) ∧
      ∀ i, (∃ t, D i t ∈ closedBall x r) → Saddle.Meets c b (e.symm i) := by
  have mark := hm.isMarking_resolve ha o ho
  obtain ⟨g,hg,_⟩ := exists_equiv_castAdd
    (P := fun i : Fin m => (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r)
    (Q := fun i : Fin m => ∀ t, D i t ∉ D.crossings) (b := Q.resolveLoops c b)
    (fun _ h => h.1) γ mark.2.2.2.2.2.2
  obtain ⟨e,he,hl⟩ := mark.exists_componentEquiv_of_loops g
  have old (l) : e ((Q.resolve c b).loopComponent (Saddle.old c b l)) = (γ l).val :=
    (hl _).trans (hg l)
  refine ⟨e,⟨_,_,mark,he⟩,he,old,?_⟩
  intro i hi
  by_cases hc : ∃ t, D i t ∈ D.crossings
  · obtain ⟨u,h,k⟩ := hm.exists_dart_of_mem_closedBall ha hi hc
    exact Or.inl ⟨u,h,(e.symm_apply_eq).mpr ((he u).trans k).symm⟩
  obtain ⟨t,ht⟩ := hi
  rcases (Q.resolve c b).exists_eq_componentOf_or_loopComponent (e.symm i) with
      ⟨u,hu⟩|⟨l,hl'⟩
  · have h := mark.mem_crossings u
    have eq : i = comp (Q.resolveDart c b u) := (e.symm_apply_eq.mp hu).trans (he u)
    exact (hc ⟨_,eq.symm ▸ h⟩).elim
  · rcases Saddle.loop_cases c b l with ⟨j,rfl⟩|⟨p,rfl⟩
    · have eq := (e.symm_apply_eq.mp hl').trans (old j)
      exact ((γ j).property.2 t (eq ▸ ht)).elim
    · exact Or.inr ⟨_,Saddle.fresh_ge c b p,hl'⟩

theorem saddle (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r) :
    ∃ (X : Frame m) (Y : Frame n), X.Placed D ∧ Y.Placed D' ∧
      X.Motion Y (-1) (D.SharesBranchOff D' x r) := by
  obtain ⟨Q,c,out,comp,par,comp',par',hm,a,hm',a',same,off,off'⟩ :=
    exists_saddleCode_of_isSaddleIn h
  obtain ⟨o,ho⟩ := hm.exists_orientation false
  obtain ⟨p,hp⟩ := hm'.exists_orientation true
  have dir : p.out = o.out := funext fun u => (hp u).trans (ho u).symm
  let γ : Fin Q.loops ≃ Remote D x r := (Finite.equivFinOfCardEq hm.loops.symm).symm
  obtain ⟨β,hβ⟩ := exists_equiv_sameBranch hm.free hm'.free off off'
  obtain ⟨e,hX,ed,el,ec⟩ := side hm a ho γ
  obtain ⟨f,hY,fd,fl,fc⟩ := side hm' a' hp (γ.trans β)
  refine ⟨_,_,hX,hY,Saddle.bridge c dir e f _ ?_⟩
  intro i j h
  rcases hm.sharesBranchOff_cases hm' same off off' h with
      ⟨hi,hj⟩|⟨u,hu,rfl,rfl⟩|⟨hi,hi',_,_⟩
  · exact Or.inl ⟨ec i hi,fc j hj⟩
  · obtain ⟨u,rfl⟩ := Q.exists_resolveDart_eq c false hu
    exact Or.inr (Or.inl ⟨u,e.symm_apply_eq.mpr (ed u).symm,
        f.symm_apply_eq.mpr (fd u).symm⟩)
  · obtain ⟨l,hl⟩ := γ.surjective ⟨i,hi,hi'⟩
    have hl' : (γ l).val = i := congrArg Subtype.val hl
    have hj : (β (γ l)).val = j := by
      obtain ⟨s,t,hst⟩ := hβ (γ l)
      obtain ⟨_,_,_,h'⟩ := h
      rw [hl'] at hst
      exact SameBranch.eq_of_forall_notMem_closedBall off hi' hst h'
    exact Or.inr (Or.inr ⟨l,e.symm_apply_eq.mpr ((el l).trans hl').symm,
      f.symm_apply_eq.mpr ((fl l).trans hj).symm⟩)

end Seat
end Positive
