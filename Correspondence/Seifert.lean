import Canon.Diagram.Positive
import Canon.Lemmas.Diagram.CircleCard

/-!
# Reading the boundary without a predetermined smoothing bit

The local check uses the crossing signs and directed darts of the library
directly. It does not invoke any sign lemma of the resolution proof.
Define circles by following original edges and smoothing arcs in either
direction, including components that have no crossings.
-/

set_option autoImplicit false
noncomputable section
open Diagram
namespace SignCheck

variable {D : PD}

/-- At every new pairing, one end points in and the other points out. -/
def IsSeifert (o : D.Orientation) (s : D.State) : Prop :=
  ∀ d, o.out (D.smooth s d) = !o.out d

private def directions (x y : Bool) (i : ZMod 4) : Bool :=
  if i = 0 then x else if i = 1 then y else if i = 2 then !x else !y

private theorem out_eq (o : D.Orientation) (c : D.Crossing) (i : ZMod 4) :
    o.out (c,i) = directions (o.out (c,0)) (o.out (c,1)) i := by
  have four : ∀ i : ZMod 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases four i with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact o.out_opp (c,0)
  · exact o.out_opp (c,1)

/-- Choose B just at the negative crossings, independently of the movie. -/
def signState (o : D.Orientation) : D.State := fun c => decide (D.sign o c = -1)

private theorem signedJoin (o : D.Orientation)
    (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    o.out (D.smooth s (c,i)) = !o.out (c,i) ↔ s c = signState o c := by
  have localTest : ∀ (x y b a : Bool) (j : ZMod 4),
      (directions x y (if (decide (j=1 ∨ j=3) == b) = a then j+1 else j-1)
       = !directions x y j ↔ a = decide ((if (x == y) != b then (1 : ℤ) else -1) = -1)) := by decide
  have e : D.smooth s (c,i) = (c, if (decide (i=1 ∨ i=3) == D.oddOver c) = s c
      then i+1 else i-1) := by
    rw [PD.smooth,PD.isOver_eq]
    split <;> rfl
  rw [e,out_eq,out_eq o c i]
  exact localTest (o.out (c,0)) (o.out (c,1)) (D.oddOver c) (s c) i

/-- The sign prescription is equivalent to the directed smoothing condition. -/
theorem signed_iff (o : D.Orientation) (s : D.State) :
    IsSeifert o s ↔ s = signState o := by
  constructor
  · intro hs
    exact funext fun c => (signedJoin o s c 0).mp (hs (c,0))
  · rintro rfl ⟨c,i⟩
    exact (signedJoin o _ c i).mpr rfl

private theorem join (o : D.Orientation) (h : D.IsPositive o)
    (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    o.out (D.smooth s (c,i)) = !o.out (c,i) ↔ s c = false := by
  have localTest : ∀ (x y b a : Bool) (j : ZMod 4),
      (if (x == y) != b then (1 : ℤ) else -1) = 1 →
      (directions x y (if (decide (j=1 ∨ j=3) == b) = a then j+1 else j-1)
       = !directions x y j ↔ a = false) := by decide
  have e : D.smooth s (c,i) = (c, if (decide (i=1 ∨ i=3) == D.oddOver c) = s c
      then i+1 else i-1) := by
    rw [PD.smooth,PD.isOver_eq]
    split <;> rfl
  rw [e,out_eq,out_eq o c i]
  exact localTest _ _ _ _ _ (h c)

theorem oriented_iff (o : D.Orientation) (h : D.IsPositive o) (s : D.State) :
    IsSeifert o s ↔ s = (fun _ => false) := by
  constructor
  · intro hs
    exact funext fun c => (join o h s c 0).mp (hs (c,0))
  · rintro rfl ⟨c,i⟩
    exact (join o h _ c i).mpr rfl

def Circles (D : PD) (s : D.State) :=
  Quotient (Relation.EqvGen.setoid (fun d e : D.Dart => e = D.edge d ∨ e = D.smooth s d))
    ⊕ Fin D.loops

def toCircle (D : PD) (s : D.State) : Circles D s → D.Circle s :=
  Sum.elim (Quotient.lift (D.dartCircle s) (fun d e h =>
    (D.dartCircle_eq_iff_circleSetoid s d e).mpr h)) (D.loopCircle s)

theorem count (D : PD) (s : D.State) :
    Nat.card (Circles D s) = D.numCircles s := by
  have bij : Function.Bijective (toCircle D s) := by
    constructor
    · rintro (d|i) (e|j) h
      · obtain ⟨d,rfl⟩ := Quotient.mk_surjective d
        obtain ⟨e,rfl⟩ := Quotient.mk_surjective e
        exact congrArg Sum.inl (Quotient.sound ((D.dartCircle_eq_iff_circleSetoid s d e).mp h))
      · obtain ⟨d,rfl⟩ := Quotient.mk_surjective d
        exact (D.dartCircle_ne_loopCircle s d j h).elim
      · obtain ⟨e,rfl⟩ := Quotient.mk_surjective e
        exact (D.dartCircle_ne_loopCircle s e i h.symm).elim
      · exact congrArg Sum.inr (D.loopCircle_injective s h)
    · intro a
      rcases D.exists_eq_dartCircle_or_eq_loopCircle s a with ⟨d,rfl⟩|⟨i,rfl⟩
      · exact ⟨.inl (Quotient.mk _ d),rfl⟩
      · exact ⟨.inr i,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card,D.card_circle]


end SignCheck
