import Positive.Straight
import Positive.Polygon
import Canon.Lemmas.Diagram.ResolveCircles

/-!
# Pairs of ends at a saddle

We use the four darts of the unsmoothed code as the cut ends. Every
component that closes up inside the disk has its own bit. To keep track
of them, remove the two pairs in order, the pair at ray 0 first.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset

namespace Positive
namespace Saddle

variable {Q : PD} (c : Q.Crossing) (b : Bool)

abbrev mate (b : Bool) (d : Q.Dart) := Q.smooth (fun _ => b) d
abbrev a (c : Q.Crossing) : Q.Dart := (c,0)
abbrev d (c : Q.Crossing) : Q.Dart := (c,2)
abbrev first (c : Q.Crossing) (b : Bool) := mate b (a c)
abbrev second (c : Q.Crossing) (b : Bool) := mate b (d c)

def closes (j : Bool) : Prop :=
  if j then detach Q.edge (a c) (first c b) (d c) = second c b
  else Q.edge (a c) = first c b

def pick (c : Q.Crossing) (j : Bool) := if j then d c else a c

@[simp] theorem pick_fst (j : Bool) : (pick c j).1 = c := by cases j <;> rfl

abbrev ClosedPair := {j : Bool // closes c b j}

theorem card_closed : Fintype.card (ClosedPair c b) = Q.resolveLoops c b := by
  rw [Q.resolveLoops_eq_detach,Fintype.card_subtype]
  let p := Q.edge (a c) = first c b
  let r := detach Q.edge (a c) (first c b) (d c) = second c b
  change (univ.filter (closes c b)).card = (if p then 1 else 0) + (if r then 1 else 0)
  have count (t : Bool → Prop) [DecidablePred t] :
      (univ.filter t).card = (if t false then 1 else 0) + (if t true then 1 else 0) := by
    rw [show (univ : Finset Bool) = {false,true} by decide]
    rw [Finset.card_filter,sum_insert (by decide),sum_singleton]
  rw [count]
  simp [closes,p,r]

def index : ClosedPair c b ≃ Fin (Q.resolveLoops c b) :=
  Fintype.equivFinOfCardEq (card_closed c b)

def old (l : Fin Q.loops) : Fin (Q.resolve c b).loops := l.castAdd _
def fresh (p : ClosedPair c b) : Fin (Q.resolve c b).loops :=
  Fin.natAdd Q.loops (index c b p)

theorem fresh_ge (p : ClosedPair c b) : Q.loops ≤ (fresh c b p).val :=
  Nat.le_add_right _ _

theorem loop_cases (l : Fin (Q.resolve c b).loops) :
    (∃ k, l = old c b k) ∨ ∃ p, l = fresh c b p := by
  induction l using Fin.addCases with
  | left k => exact Or.inl ⟨k,rfl⟩
  | right k =>
    obtain ⟨p,rfl⟩ := (index c b).surjective k
    exact Or.inr ⟨p,rfl⟩

theorem fresh_of_ge (l : Fin (Q.resolve c b).loops) (h : Q.loops ≤ l.val) :
    ∃ p, l = fresh c b p := by
  rcases loop_cases c b l with ⟨k,rfl⟩|hf
  · exact (Nat.not_le_of_lt k.isLt h).elim
  · exact hf

/-- Match the signs both on visible arcs and on circles closed by the
smoothing. At the saddle we use reversal bits, not absolute directions. -/
structure Match (u : Stripes (Q.resolve c b)) (v : Stripes Q) : Prop where
  one : atDart v (a c) = atDart v (first c b)
  two : atDart v (d c) = atDart v (second c b)
  dart : ∀ x, atDart v (Q.resolveDart c b x) = atDart u x
  loop : ∀ l, v (ringArc Q l) = u (ringArc _ (old c b l))
  new : ∀ p : ClosedPair c b, atDart v (pick c p.val) = u (ringArc _ (fresh c b p))

theorem lift0 (u : Stripes (Q.resolve c b)) :
    ∃ f, Hold (Q.resolveEdge c b) f ∧ ∀ x, f (Q.resolveDart c b x) = atDart u x := by
  let ξ := Q.resolveDart c b
  let e := Q.resolveEdge c b
  let v : Paint Q.Dart := fun x =>
    if h : ∃ z, ξ z = x then atDart u h.choose else 0
  have hv (d) : v (ξ d) = atDart u d := by
    have h : ∃ z, ξ z = ξ d := ⟨d,rfl⟩
    have hh : h.choose = d := Q.resolveDart_injective c b h.choose_spec
    simp only [v,dif_pos h,hh]
  have hx (d) : e (ξ d) = ξ ((Q.resolve c b).edge d) := (Q.resolveDart_edge c b d).symm
  refine ⟨v,?_,hv⟩
  intro x
  change v (e x) = v x
  by_cases h : ∃ z, ξ z = x
  · obtain ⟨d,rfl⟩ := h
    rw [hx,hv,hv]
    exact atDart_hold _ _
  · have h' : ¬∃ z, ξ z = e x := by
      rintro ⟨z,hz⟩
      exact h ⟨(Q.resolve c b).edge z,by rw [← hx,hz]; exact Q.resolveEdge_involutive _ _ _⟩
    simp only [v,dif_neg h',dif_neg h]

end Saddle
end Positive
