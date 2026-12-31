import Positive.SaddleWindow

/-!
# Components meeting the saddle

Constant reversal at the four cut ends is equivalent to constant
reversal on the components touching the saddle. This includes a
smoothing whose local arcs both close up without meeting any further
crossing.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
namespace Saddle
variable {Q : PD} (c : Q.Crossing) (b : Bool)

/-- The cut meets a component along an edge adjacent to the removed
crossing, or it has just closed that component into a new loop. -/
def Meets (C : (Q.resolve c b).Component) : Prop :=
  (∃ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 = c ∧
    C = (Q.resolve c b).componentOf u) ∨
  ∃ l : Fin (Q.resolve c b).loops, Q.loops ≤ l.val ∧ C = (Q.resolve c b).loopComponent l

def near (x : Color (Q.resolve c b)) (z : Bit) : Prop :=
  ∀ C, Meets c b C → x C = z

theorem near_of_ports (x : Color (Q.resolve c b)) (z : Bit)
    (hu : ∀ i, ports c (read c b (color x)) i = z) : near c b x z := by
  let v := read c b (color x)
  have h := match_read c b (color x)
  have e (d : Q.Dart) (hd : d.1 = c) : atDart v d = z := by
    obtain ⟨k,i⟩ := d
    change k = c at hd
    subst k
    exact hu i
  rintro C (⟨d,hd,rfl⟩ | ⟨l,hl,rfl⟩)
  · exact (h.dart d).symm.trans
      (((atDart_hold v) (Q.resolveDart c b d)).symm.trans (e _ hd))
  · obtain ⟨p,rfl⟩ := fresh_of_ge c b l hl
    exact (h.new p).symm.trans (e _ (pick_fst c p.val))

theorem ports_of_near (x : Color (Q.resolve c b)) (z : Bit)
    (hn : near c b x z) : ∀ i, ports c (read c b (color x)) i = z := by
  let v := read c b (color x)
  have h := match_read c b (color x)
  let f (t : Q.Dart) := if t.1 = c ∨ (Q.edge t).1 = c then z else atDart v t
  have hf : Hold Q.edge f := by
    intro t
    simp only [f,Q.edge_edge,atDart,edge_same,or_comm]
  let w := onEdges (D := Q) f hf (fun l => v (ringArc Q l))
  have port (t : Q.Dart) (ht : t.1 = c) : atDart w t = z :=
    if_pos (Or.inl ht)
  have hw : Match c b (color x) w := by
    refine ⟨(port _ rfl).trans (port _ (Q.smooth_fst _ _)).symm,
      (port _ rfl).trans (port _ (Q.smooth_fst _ _)).symm,?_,h.loop,?_⟩
    · intro u
      change f (Q.resolveDart c b u) = _
      by_cases e : (Q.edge (Q.resolveDart c b u)).1 = c
      · exact (if_pos (Or.inr e)).trans (hn _ (.inl ⟨u,e,rfl⟩)).symm
      · exact (if_neg (not_or.mpr ⟨Q.resolveDart_fst_ne c b u,e⟩)).trans (h.dart u)
    · intro p
      exact (port _ (pick_fst c p.val)).trans (hn _ (.inr ⟨_,fresh_ge c b p,rfl⟩)).symm
  rw [unique_read c b h hw]
  exact fun _ => port _ rfl

theorem touched : ∃ C, Meets c b C := by
  by_contra hn
  have h (z : Bit) : near c b 0 z := fun C hc => (hn ⟨C,hc⟩).elim
  exact zero_ne_one ((ports_of_near c b 0 0 (h 0) 0).symm.trans
    (ports_of_near c b 0 1 (h 1) 0))

/-- Description of agreement without reference to the arcs which were cut:
the outside arcs and old loops agree, and all incident components have
one common sign. -/
structure Agrees (b t : Bool) (x : Color (Q.resolve c b)) (y : Color (Q.resolve c t)) : Prop where
  dart : ∀ u : (Q.resolve c b).Dart, x ((Q.resolve c b).componentOf u) =
    y ((Q.resolve c t).componentOf u)
  loop : ∀ l : Fin Q.loops, x ((Q.resolve c b).loopComponent (old c b l)) =
    y ((Q.resolve c t).loopComponent (old c t l))
  same : ∃ z, near c b x z ∧ near c t y z

theorem Agrees.symm {c : Q.Crossing} {b t : Bool} {x : Color (Q.resolve c b)}
    {y : Color (Q.resolve c t)} (h : Agrees c b t x y) :
    Agrees c t b y x :=
  ⟨fun u => (h.dart u).symm,fun l => (h.loop l).symm,
    h.same.imp (fun _ a => a.symm)⟩

theorem agrees_iff (x : Color (Q.resolve c false)) (y : Color (Q.resolve c true)) :
    Agrees c false true x y ↔ related c x y := by
  let w := read c true (color y)
  have hx := match_read c false (color x)
  have hy := match_read c true (color y)
  constructor
  · intro h
    obtain ⟨z,h₀,h₁⟩ := h.same
    refine edge_ext ?_ (fun l => (hx.loop l).trans ((h.loop l).trans (hy.loop l).symm))
    intro t
    by_cases ht : t.1 = c
    · rcases t with ⟨k,i⟩
      change k = c at ht
      subst k
      exact (ports_of_near c false x z h₀ i).trans (ports_of_near c true y z h₁ i).symm
    · obtain ⟨u,rfl⟩ := Q.exists_resolveDart_eq c false ht
      exact (hx.dart u).trans ((h.dart u).trans (hy.dart u).symm)
  · intro e
    unfold related at e
    rw [e] at hx
    refine ⟨fun u => (hx.dart u).symm.trans (hy.dart u),
      fun l => (hx.loop l).symm.trans (hy.loop l),ports c w 0,
      near_of_ports c false _ _ ?_,near_of_ports c true _ _ ?_⟩
    · rw [e]
      exact uniform ((fits_ports c false w).mpr ⟨hx.one,hx.two⟩) (read_ports c true _)
    · exact uniform ((fits_ports c false w).mpr ⟨hx.one,hx.two⟩) (read_ports c true _)

end Saddle
end Positive
