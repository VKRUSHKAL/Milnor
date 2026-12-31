import Positive.SaddlePorts

/-!
# Cutting and gluing a saddle page

The four ends must be filled in even when a component of the smoothed
diagram has no crossing. The two maps here use the new loop coordinates
from the two successive contractions of dart pairs.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
namespace Saddle
variable {Q : PD} (c : Q.Crossing) (b : Bool)

theorem exists_read (u : Stripes (Q.resolve c b)) : ∃ v, Match c b u v := by
  obtain ⟨g,hg,agree⟩ := lift0 c b u
  rw [Q.resolveEdge_eq_detach] at hg
  let z (j : Bool) : Bit :=
    if h : closes c b j then u (ringArc _ (fresh c b ⟨j,h⟩)) else 0
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := Q.smooth_zero_two_ne (fun _ => b) c
  obtain ⟨f,hf,one,two,off,x,y⟩ := reopen_two Q.edge_edge Q.edge_ne h1 h6
    h2.symm h4.symm h3.symm h5.symm hg (z false) (z true)
  refine ⟨onEdges (D := Q) f hf (fun l => u (ringArc _ (old c b l))),
    one,two,?_,fun _ => rfl,?_⟩
  · intro t
    have ne (r : Q.Dart) (h : r.1 = c) : Q.resolveDart c b t ≠ r :=
      fun e => Q.resolveDart_fst_ne c b t ((congrArg Prod.fst e).trans h)
    exact (off _ (ne _ rfl) (ne _ (Q.smooth_fst _ _)) (ne _ rfl)
      (ne _ (Q.smooth_fst _ _))).trans (agree t)
  · rintro ⟨_|_,h⟩
    · exact (x h).trans (dif_pos h)
    · exact (y h).trans (dif_pos h)

theorem unique_read {u : Stripes (Q.resolve c b)} {v w : Stripes Q}
    (h : Match c b u v) (k : Match c b u w) : v = w := by
  obtain ⟨h1,h2,_,h4,_,_⟩ := Q.smooth_zero_two_ne (fun _ => b) c
  have e : atDart v = atDart w := by
    refine unique_two Q.edge_edge Q.edge_ne h1 h2.symm h4.symm
      (atDart_hold v) (atDart_hold w) h.one k.one h.two k.two ?_ ?_ ?_
    · intro t ha ha' hd hd'
      have hn : t.1 ≠ c := by
        rintro rfl
        rcases Q.eq_zero_or_smooth (fun _ => b) t.1 t.2 with a|a|a|a
        · exact ha a
        · exact ha' a
        · exact hd a
        · exact hd' a
      obtain ⟨x,rfl⟩ := Q.exists_resolveDart_eq c b hn
      exact (h.dart x).trans (k.dart x).symm
    · intro hc
      exact (h.new ⟨false,hc⟩).trans (k.new _).symm
    · intro hc
      exact (h.new ⟨true,hc⟩).trans (k.new _).symm
  exact edge_ext (congrFun e) (fun l => (h.loop l).trans (k.loop l).symm)

theorem exists_write (v : Stripes Q)
    (x : atDart v (a c) = atDart v (first c b))
    (y : atDart v (d c) = atDart v (second c b)) :
    ∃ u, Match c b u v := by
  have h : Hold (Q.resolveEdge c b) (atDart v) := by
    rw [Q.resolveEdge_eq_detach]
    exact ((atDart_hold v).move x).move y
  let g := atDart v ∘ Q.resolveDart c b
  have hg : Hold (Q.resolve c b).edge g := by
    intro t
    unfold g
    rw [Function.comp_apply,Q.resolveDart_edge]
    exact h _
  let z : Fin (Q.resolve c b).loops → Bit :=
    Fin.addCases (motive := fun _ => Bit) (fun l => v (ringArc Q l))
      (fun l => atDart v (pick c ((index c b).symm l).val))
  refine ⟨onEdges (D := Q.resolve c b) g hg z,x,y,fun _ => rfl,?_,?_⟩
  · intro l
    change _ = z (old c b l)
    simp [z,old]
  · intro p
    change _ = z (fresh c b p)
    simp [z,fresh]

theorem unique_write {u t : Stripes (Q.resolve c b)} {v : Stripes Q}
    (h : Match c b u v) (k : Match c b t v) : u = t := by
  refine edge_ext (fun x => (h.dart x).symm.trans (k.dart x)) ?_
  intro l
  rcases loop_cases c b l with ⟨l,rfl⟩|⟨p,rfl⟩
  · exact (h.loop l).symm.trans (k.loop l)
  · exact (h.new p).symm.trans (k.new p)

def read (u : Stripes (Q.resolve c b)) := (exists_read c b u).choose

theorem match_read (u : Stripes (Q.resolve c b)) : Match c b u (read c b u) :=
  (exists_read c b u).choose_spec

theorem inj : Function.Injective (read c b) := by
  intro u t h
  have e := match_read c b u
  rw [h] at e
  exact unique_write c b e (match_read c b t)

theorem lift (v : Stripes Q)
    (x : atDart v (a c) = atDart v (first c b))
    (y : atDart v (d c) = atDart v (second c b)) :
    ∃! u, read c b u = v := by
  obtain ⟨u,h⟩ := exists_write c b v x y
  have eq := unique_read c b (match_read c b u) h
  exact ⟨u,eq,fun t ht => inj c b (ht.trans eq.symm)⟩

def strands : Copies (read c b) :=
  Copies.of_equalities _ (by
    intro f
    apply unique_read c b (match_read c b _)
    constructor
    · exact congrArg f (funext fun x => (match_read c b x).one)
    · exact congrArg f (funext fun x => (match_read c b x).two)
    · intro t
      exact congrArg f (funext fun x => (match_read c b x).dart t)
    · intro l
      exact congrArg f (funext fun x => (match_read c b x).loop l)
    · intro p
      exact congrArg f (funext fun x => (match_read c b x).new p))

theorem read_affine : AffineSigns (read c b) := by
  intro x y z
  funext i
  simp only [Pi.add_apply,(strands c b).read]

end Saddle
end Positive
