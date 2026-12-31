import Positive.Straight

/-!
# Arc signs before and after erasing crossings

An erasure keeps the surviving darts up to a rotation at each crossing.
The component correspondence also names the circles having no surviving
dart. These two pieces of information determine the sign on every arc,
including every component contained entirely in the local picture.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive

variable {D Q : PD} {o : D.Orientation} {q : Q.Orientation}

structure Erasure (o : D.Orientation) (q : Q.Orientation) where
  removed : List Q.Crossing
  nodup : removed.Nodup
  keep : D.Crossing → Q.Crossing
  spin : D.Crossing → Turn
  erase : Q.ErasesVia removed D keep spin
  comp : D.Component ≃ Q.Component
  dirs : ∀ c i, q.out (keep c,i + spin c) = o.out (c,i)
  track : ∀ c i, comp (D.componentOf (c,i)) = Q.componentOf (keep c,i + spin c)

namespace Erasure
variable (E : Erasure o q)

def dart (d : D.Dart) : Q.Dart := (E.keep d.1,d.2+E.spin d.1)

theorem dart_injective : Function.Injective E.dart := by
  rintro ⟨c,i⟩ ⟨c',j⟩ e
  have h := congrArg Prod.fst e
  have hc : c=c' := E.erase.2.1 h
  subst c'
  exact Prod.ext rfl (add_right_cancel (show i+E.spin c = j+E.spin c from congrArg Prod.snd e))

theorem not_removed (c : D.Crossing) : E.keep c ∉ E.removed :=
  fun h => (E.erase.2.2.1 _).mp h c rfl

theorem kept {c : Q.Crossing} (h : c ∉ E.removed) : ∃ k, E.keep k = c := by
  by_contra! hn
  exact h ((E.erase.2.2.1 c).mpr hn)

theorem kept_dart {d : Q.Dart} (h : d.1 ∉ E.removed) : ∃ e, E.dart e = d := by
  obtain ⟨k,hk⟩ := E.kept h
  exact ⟨(k,d.2-E.spin k),Prod.ext hk (sub_add_cancel _ _)⟩

theorem straightened (d : D.Dart) : Q.straightened E.removed (E.dart d) = E.dart (D.edge d) :=
  E.erase.2.2.2.1 d.1 d.2

theorem component (d : D.Dart) : E.comp (D.componentOf d) = Q.componentOf (E.dart d) :=
  E.track _ _

theorem over (d : D.Dart) : Q.isOver (E.dart d) = D.isOver d := E.erase.2.2.2.2 _ _
theorem direction (d : D.Dart) : q.out (E.dart d) = o.out d := E.dirs _ _

theorem loop_old (l : Fin Q.loops) : ∃ i, Q.loopComponent l = E.comp (D.loopComponent i) := by
  obtain ⟨a,ha⟩ := E.comp.surjective (Q.loopComponent l)
  rcases D.exists_eq_componentOf_or_loopComponent a with ⟨d,rfl⟩|⟨i,rfl⟩
  · rw [E.component] at ha
    exact (Q.componentOf_ne_loopComponent _ _ ha).elim
  · exact ⟨i,ha.symm⟩

theorem loop_hidden (d : Q.Dart) (l : Fin D.loops)
    (h : Q.componentOf d = E.comp (D.loopComponent l)) : d.1 ∈ E.removed := by
  by_contra hn
  obtain ⟨x,rfl⟩ := E.kept_dart hn
  rw [← E.component] at h
  exact D.componentOf_ne_loopComponent _ _ (E.comp.injective h)

/-- Agreement on visible arcs and on the original components that
become crossingless. -/
structure Match (u : Stripes D) (v : Stripes Q) : Prop where
  through : tied Q E.removed (atDart v)
  on_dart : ∀ d, v (Q.edgeOf (E.dart d)) = u (D.edgeOf d)
  on_ring : ∀ e l, owner Q e = E.comp (D.loopComponent l) → v e = u (ringArc D l)

theorem interpolate (u : Stripes D) :
    ∃ f, Hold Q.edge f ∧ tied Q E.removed f ∧ ∀ d, f (E.dart d) = u (D.edgeOf d) := by
  let v : Paint Q.Dart := fun x =>
    if h : ∃ d, E.dart d = x then u (D.edgeOf h.choose) else 0
  have hv (d : D.Dart) : v (E.dart d) = u (D.edgeOf d) := by
    have h : ∃ z, E.dart z = E.dart d := ⟨d,rfl⟩
    simp only [v,dif_pos h,E.dart_injective h.choose_spec]
  have hh : Hold (Q.straightened E.removed) v := by
    intro x
    by_cases h : ∃ d, E.dart d = x
    · obtain ⟨d,rfl⟩ := h
      rw [E.straightened,hv,hv,edge_same]
    · have h' : ¬∃ d, E.dart d = Q.straightened E.removed x := by
        rintro ⟨d,e⟩
        exact h ⟨D.edge d,by rw [← E.straightened,e,Q.straightened_straightened]⟩
      simp only [v,dif_neg h,dif_neg h']
  obtain ⟨g,a,b,e⟩ := reopen_many E.nodup hh
  exact ⟨g,a,b,fun d => (e (E.dart d) (E.not_removed _)).trans (hv d)⟩

theorem exists_read (u : Stripes D) : ∃ v, E.Match u v := by
  obtain ⟨f,a,b,e⟩ := E.interpolate u
  let raw : Stripes Q := onEdges f a 0
  have raw_d (d : Q.Dart) : raw (Q.edgeOf d) = f d := rfl
  let test (x : Q.Component) (l : Fin D.loops) := x = E.comp (D.loopComponent l)
  let val := fun x : Q.Component => if h : ∃ l, test x l then u (ringArc D h.choose) else 0
  let v : Stripes Q := fun z => if ∃ l, test (owner Q z) l then val (owner Q z) else raw z
  refine ⟨v,?_,?_,?_⟩
  · intro d h
    simp only [atDart,v,owner_edge,Q.componentOf_opp,raw_d,b d h]
  · intro d
    have h : ¬∃ l, test (Q.componentOf (E.dart d)) l := by
      rintro ⟨l,hl⟩
      exact E.not_removed d.1 (E.loop_hidden _ _ hl)
    have hn : ¬∃ l, test (owner Q (Q.edgeOf (E.dart d))) l := h
    exact (if_neg hn).trans (show raw (Q.edgeOf (E.dart d)) = u (D.edgeOf d) from e d)
  · intro z l h
    have ht : ∃ i, test (owner Q z) i := ⟨l,h⟩
    have e' : ht.choose = l :=
      D.loopComponent_injective (E.comp.injective (ht.choose_spec.symm.trans h))
    simp only [v,if_pos ht,val,dif_pos ht,e']

theorem unique_read {u : Stripes D} {v w : Stripes Q} (a : E.Match u v) (b : E.Match u w) :
    v = w := by
  let p := fun d => v (Q.edgeOf d) = w (Q.edgeOf d)
  have eq (d : D.Dart) : p (E.dart d) := (a.on_dart d).trans (b.on_dart d).symm
  have hp (d : Q.Dart) : p (Q.opp d) = p d := by
    by_cases hd : d.1 ∈ E.removed
    · change (atDart v (Q.opp d) = atDart w (Q.opp d)) = (atDart v d = atDart w d)
      rw [a.through d hd,b.through d hd]
    · have hh : (Q.opp d).1 ∉ E.removed := hd
      obtain ⟨k,hk⟩ := E.kept_dart hh
      obtain ⟨j,hj⟩ := E.kept_dart hd
      rw [← hk,← hj]
      exact propext (iff_of_true (eq k) (eq j))
  have he (d : Q.Dart) : p (Q.edge d) = p d := by simp [p,edge_same]
  apply edge_ext
  · intro d
    obtain ⟨c,hc⟩ := E.comp.surjective (Q.componentOf d)
    rcases D.exists_eq_componentOf_or_loopComponent c with ⟨j,rfl⟩|⟨l,rfl⟩
    · rw [E.component] at hc
      exact Eq.mp (Q.eq_of_componentOf_eq p he hp hc) (eq j)
    · exact (a.on_ring (Q.edgeOf d) l hc.symm).trans (b.on_ring (Q.edgeOf d) l hc.symm).symm
  · intro l
    obtain ⟨i,h⟩ := E.loop_old l
    exact (a.on_ring (ringArc Q l) i h).trans (b.on_ring (ringArc Q l) i h).symm

end Erasure
end Positive
