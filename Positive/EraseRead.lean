import Positive.Erasing

/-!
# Restoring the values at erased crossings

For assignments passing straight through the erased crossings, restriction
to the smaller diagram loses no data. In particular pulling back commutes
with taking differences of orientations and with the reversal of entire
components.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive

variable {D Q : PD} {o : D.Orientation} {q : Q.Orientation}

theorem owner_surjective (D : PD) : Function.Surjective (owner D) := by
  intro c
  rcases D.exists_eq_componentOf_or_loopComponent c with ⟨d,rfl⟩|⟨l,rfl⟩
  · exact ⟨D.edgeOf d,rfl⟩
  · exact ⟨ringArc D l,rfl⟩

theorem owner_const (v : Stripes Q) (c : Q.Component)
    (h : ∀ d, Q.componentOf d = c → v (Q.edgeOf (Q.opp d)) = v (Q.edgeOf d))
    {e f : Q.Edge} (he : owner Q e = c) (hf : owner Q f = c) : v e = v f := by
  let u : Stripes Q := fun z => if owner Q z = c then v z else 0
  obtain ⟨a,ha⟩ : ∃ a, color a = u := (color_iff u).mpr (by
    intro d
    by_cases hd : Q.componentOf d = c
    · simp [u,Q.componentOf_opp,hd,h d hd]
    · simp [u,Q.componentOf_opp,hd])
  have ew : u e = u f := by rw [← ha,color,color,he,hf]
  simpa only [u,if_pos he,if_pos hf] using ew

namespace Erasure
variable (E : Erasure o q)

theorem exists_write (v : Stripes Q) (hv : tied Q E.removed (atDart v)) :
    ∃ u, E.Match u v := by
  choose rep hr using owner_surjective Q
  let g := fun d => v (Q.edgeOf (E.dart d))
  have hg (d) : g (D.edge d) = g d := by
    have ht := hold_straight (atDart_hold v) hv (E.dart d)
    rw [E.straightened] at ht
    exact ht
  let k := fun l => v (rep (E.comp (D.loopComponent l)))
  refine ⟨onEdges g hg k,hv,fun _ => rfl,?_⟩
  intro e l h
  exact owner_const v _ (fun d hd => hv d (E.loop_hidden d l hd)) h (hr _)

theorem unique_write {u w : Stripes D} {v : Stripes Q} (a : E.Match u v) (b : E.Match w v) :
    u = w := by
  refine edge_ext (fun d => (a.on_dart d).symm.trans (b.on_dart d)) ?_
  intro l
  obtain ⟨e,he⟩ := owner_surjective Q (E.comp (D.loopComponent l))
  exact (a.on_ring e l he).symm.trans (b.on_ring e l he)

def read (u : Stripes D) : Stripes Q := (E.exists_read u).choose

theorem match_read (u : Stripes D) : E.Match u (E.read u) := (E.exists_read u).choose_spec

theorem inj : Function.Injective E.read := by
  intro u v h
  have a := E.match_read u
  rw [h] at a
  exact E.unique_write a (E.match_read v)

theorem lift (v : Stripes Q) (h : tied Q E.removed (atDart v)) :
    ∃! u, E.read u = v := by
  obtain ⟨u,hu⟩ := E.exists_write v h
  have e := E.unique_read (E.match_read u) hu
  exact ⟨u,e,fun w hw => E.inj (hw.trans e.symm)⟩

theorem read_edge (u : Stripes D) (d : D.Dart) :
    E.read u (Q.edgeOf (E.dart d)) = u (D.edgeOf d) := (E.match_read u).on_dart d

def strands : Copies E.read :=
  Copies.of_equalities _ (by
    intro f
    apply E.unique_read (E.match_read _)
    constructor
    · intro d hd
      exact congrArg f (funext fun x => (E.match_read x).through d hd)
    · intro d
      exact congrArg f (funext fun x => (E.match_read x).on_dart d)
    · intro e l h
      exact congrArg f (funext fun x => (E.match_read x).on_ring e l h))

theorem read_affine : AffineSigns E.read := by
  intro x y z
  funext i
  simp only [Pi.add_apply,E.strands.read]

theorem read_color (a : Color D) : E.read (color a) = color (a ∘ E.comp.symm) := by
  apply E.unique_read (E.match_read _)
  refine ⟨fun d _ => (color_iff _).mp ⟨_,rfl⟩ d,?_,?_⟩
  · intro d
    simp [color,← E.component]
  · intro e l h
    simp [color,h]

theorem read_arrow (u : Stripes D) (d : D.Dart) :
    arrow q (E.read u) (E.dart d) = arrow o u d := by
  rw [arrow,arrow,E.read_edge,E.direction]

theorem read_rays (u : Stripes D) (d : D.Dart) :
    rays q (E.read u) (E.dart d) = rays o u d := by
  funext i
  have e : ((E.dart d).1,(E.dart d).2+i) = E.dart (d.1,d.2+i) := by
    simp [dart,add_right_comm]
  rw [rays,rays,e,E.read_arrow]

theorem read_view (u : Stripes D) (c : D.Crossing) :
    rays q (E.read u) (E.dart (c,0)) = view o u c := by rw [E.read_rays,rays_base]

theorem read_loose (u : Stripes D) (c : D.Crossing) :
    loose (view q (E.read u) (E.keep c)) = loose (view o u c) := by
  rw [← E.read_view,loose_rays]
  rfl

theorem read_fit (u : Stripes D) (c : D.Crossing) (s : Bool) :
    smooths (Q.isOver (E.keep c,0)) s (view q (E.read u) (E.keep c)) ↔
      smooths (D.isOver (c,0)) s (view o u c) := by
  rw [← E.read_view,← E.over (c,0),smooths_rays]
  rfl

theorem read_label (a : Color D) (c : D.Crossing) :
    oriented q (a ∘ E.comp.symm) (E.keep c) = oriented o a c := by
  have h := oriented_rays q (a ∘ E.comp.symm) (E.dart (c,0))
  rw [E.over,← E.read_color,E.read_view] at h
  exact h.symm

theorem sign (c : D.Crossing) : Q.sign q (E.keep c) = D.sign o c := by
  rw [sign_oriented,sign_oriented]
  have h := E.read_label 0 c
  change oriented q 0 (E.keep c) = oriented o 0 c at h
  rw [h]

end Erasure
end Positive
