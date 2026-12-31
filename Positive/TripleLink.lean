import Positive.ReturnMap
import Positive.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Components of the link of a resolved triple

The circuits are the orbits of two explicit perfect matchings.
Keep all 24 darts. Each belongs to one arc of the sphere diagram and
one of the new joins. The orbits therefore count the smoothed circles.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Positive Positive.Polygon Positive.Triple

namespace TripleLink

abbrev Half := J × Turn
abbrev Dart := Half ⊕ Half

/-- On each half, dart 1 goes to 0 on the next crossing. Dart 3
instead goes to 2 on the next crossing of the other half. -/
def along (here there : Half → Dart) (d : Half) : Dart :=
  if d.2 = 0 then here (next.symm d.1,1) else
  if d.2 = 1 then here (next d.1,0) else
  if d.2 = 2 then there (next.symm d.1,3) else there (next d.1,2)

def arc : Dart → Dart :=
  Sum.elim (along .inl .inr) (along .inr .inl)

/-- The two pairings are 03,12 and 01,23. -/
def turn (o s : Bool) (j : Turn) : Turn :=
  if o = s then 3-j else 1-j

def localJoin (b : Bool) (s : State) (d : Half) : Half :=
  (d.1,turn (over b d.1) (s d.1) d.2)

def join (b : Bool) (s t : State) : Dart → Dart :=
  Sum.map (localJoin b s) (localJoin b t)

/-- The matching graph of the link. -/
def Adj (b : Bool) (s t : State) (d e : Dart) : Prop :=
  e = arc d ∨ e = join b s t d

def Circuits (b : Bool) (s t : State) :=
  Quotient (Relation.EqvGen.setoid (Adj b s t))

theorem arc_matching (d : Dart) : arc (arc d) = d ∧ arc d ≠ d := by
  revert d
  decide

private theorem local_matching (b : Bool) (s : State) (d : Half) :
    localJoin b s (localJoin b s d) = d ∧ localJoin b s d ≠ d := by
  have h : ∀ (o l : Bool) (j : Turn), turn o l (turn o l j) = j ∧ turn o l j ≠ j := by
    decide
  obtain ⟨i,j⟩ := d
  exact ⟨congrArg (Prod.mk i) (h _ _ j).1,fun e => (h _ _ j).2 (congrArg Prod.snd e)⟩

theorem join_matching (b : Bool) (s t : State) (d : Dart) :
    join b s t (join b s t d) = d ∧ join b s t d ≠ d := by
  rcases d with d|d
  · exact ⟨congrArg Sum.inl (local_matching b s d).1,
      fun e => (local_matching b s d).2 (Sum.inl.inj e)⟩
  · exact ⟨congrArg Sum.inr (local_matching b t d).1,
      fun e => (local_matching b t d).2 (Sum.inr.inj e)⟩

theorem distinct (b : Bool) (s t : State) (d : Dart) : arc d ≠ join b s t d := by
  have h : ∀ i : J, ∀ j k : Turn,
      arc (.inl (i,j)) ≠ .inl (i,k) ∧ arc (.inr (i,j)) ≠ .inr (i,k) := by
    decide
  rcases d with ⟨i,j⟩|⟨i,j⟩
  · exact (h i j _).1
  · exact (h i j _).2

/-- Across the seam the same arrow is read twice. Within either
hemisphere the two end readings of an arc point in opposite directions. -/
def jump : Dart → Bit :=
  Sum.elim (fun d => if d.2 = 0 ∨ d.2 = 1 then 1 else 0)
           (fun d => if d.2 = 0 ∨ d.2 = 1 then 1 else 0)

def valid (b : Bool) (s t : State) (w : Paint Dart) : Prop :=
  (∀ d, w d + w (arc d) = jump d) ∧
  ∀ d, w d + w (join b s t d) = 1

private theorem join_test (o s : Bool) (x : Rays) :
    (∀ j : Turn, x j + x (turn o s j) = 1) ↔ smooths o s x := by
  have all (p : Turn → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
    · rintro ⟨a,c,d,e⟩ j
      have h : ∀ j : Turn, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases h j with rfl|rfl|rfl|rfl <;> assumption
  rw [all]
  have he : ∀ (o s : Bool) (a b c d : Bit),
      (a + four a b c d (turn o s 0) = 1 ∧
       b + four a b c d (turn o s 1) = 1 ∧
       c + four a b c d (turn o s 2) = 1 ∧
       d + four a b c d (turn o s 3) = 1) ↔ joins o s a b c d := by decide
  have hx : four (x 0) (x 1) (x 2) (x 3) = x := by
    funext j
    have h : ∀ j : Turn, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases h j with rfl|rfl|rfl|rfl <;> rfl
  simpa only [hx,smooths] using he o s (x 0) (x 1) (x 2) (x 3)

private theorem valid_iff (b : Bool) (s t : State) (w : Paint Dart) :
    valid b s t w ↔ Picture b s t (w ∘ Sum.inl) (w ∘ Sum.inr) := by
  constructor
  · rintro ⟨a,c⟩
    refine ⟨fun i => a (.inl (i,1)),fun i => a (.inr (i,1)),?_,?_,?_,?_⟩
    · intro i
      exact bit_add_zero.mp (a (.inl (i,3)))
    · intro i
      exact (bit_add_zero.mp (a (.inr (i,3)))).symm
    · intro i
      exact (join_test _ _ _).mp (fun j => c (.inl (i,j)))
    · intro i
      exact (join_test _ _ _).mp (fun j => c (.inr (i,j)))
  · intro h
    constructor
    · have zero (i : J) :
          w (.inl (i,0)) + w (.inl (next.symm i,1)) = 1 ∧
          w (.inr (i,0)) + w (.inr (next.symm i,1)) = 1 := by
        have g := h.low (next.symm i)
        have k := h.high (next.symm i)
        rw [next.apply_symm_apply,add_comm] at g k
        exact ⟨g,k⟩
      have two (i : J) :
          w (.inl (i,2)) + w (.inr (next.symm i,3)) = 0 ∧
          w (.inr (i,2)) + w (.inl (next.symm i,3)) = 0 := by
        have g := h.join₁ (next.symm i)
        have k := h.join₂ (next.symm i)
        rw [next.apply_symm_apply] at g k
        exact ⟨bit_add_zero.mpr k,bit_add_zero.mpr g.symm⟩
      have ht : ∀ j : Turn, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rintro (⟨i,j⟩|⟨i,j⟩)
      · rcases ht j with rfl|rfl|rfl|rfl
        · exact (zero i).1
        · exact h.low i
        · exact (two i).1
        · exact bit_add_zero.mpr (h.join₁ i)
      · rcases ht j with rfl|rfl|rfl|rfl
        · exact (zero i).2
        · exact h.high i
        · exact (two i).2
        · exact bit_add_zero.mpr (h.join₂ i).symm
    · rintro (⟨i,j⟩|⟨i,j⟩)
      · exact (join_test _ _ _).mpr (h.fit₁ i) j
      · exact (join_test _ _ _).mpr (h.fit₂ i) j

def sewing (b : Bool) (s t : State) : Sewing (valid b s t) :=
  (Sewing.all (fun d => Sewing.pair d (arc d) (jump d))).both
    (Sewing.all (fun d => Sewing.pair d (join b s t d) 1))

/-- No further identifications are used in counting the components. -/
theorem sewing_edge (b : Bool) (s t : State) : (sewing b s t).edge = Adj b s t := by
  funext a c
  change ((∃ d, a=d ∧ c=arc d) ∨ (∃ d, a=d ∧ c=join b s t d)) = _
  simp [Adj]

/-- One independent choice of arrow per actual circuit of the link. -/
theorem circuit_count (b : Bool) (s t : State) :
    number (matched b s t) = 2 ^ Nat.card (Circuits b s t) := by
  have he : number (valid b s t) = number (matched b s t) :=
    number_eq (Equiv.sumArrowEquivProdArrow Half Half Bit) (valid_iff b s t)
  have hw : Nonempty {w // valid b s t w} := Fintype.card_pos_iff.mp
    (show 0 < number (valid b s t) from he.symm ▸ ReturnMap.inhabited b s t)
  obtain ⟨⟨w,hw⟩⟩ := hw
  have eq : Nat.card (Circuits b s t) = (sewing b s t).components := by
    unfold Circuits
    rw [← sewing_edge]
    let _ := Fintype.ofFinite (sewing b s t).Piece
    exact Nat.card_eq_fintype_card
  rw [eq,← he]
  exact (sewing b s t).cardinal hw

open ReturnMap

/-- The triple-point rule in terms of the actual matching on 24 darts.
Three 1s, three circuits, and the pair A is not wholly marked. -/
def allowed (b : Bool) (s t : State) : Prop :=
  ones s t 0 + ones s t 1 + ones s t 2 = 3 ∧
  Nat.card (Circuits b s t) = 3 ∧ ones s t A ≠ 2

/-- The three-row description is an exact test in both directions. -/
theorem allowed_iff (b : Bool) (s t : State) :
    allowed b s t ↔ table b s t = true := by
  constructor
  · rintro ⟨h,n,ha⟩
    have eight := circuit_count b s t
    rw [n] at eight
    exact (rule_iff b s t).mpr ⟨h,swap_of_eight b s t h eight,ha⟩
  · intro ok
    obtain ⟨h,_,ha⟩ := (rule_iff b s t).mp ok
    have count : 2 ^ Nat.card (Circuits b s t) = (2 : ℕ) ^ 3 :=
      (circuit_count b s t).symm.trans (Positive.Triple.three_disks b s t ok)
    exact ⟨h,(Nat.pow_right_injective (by decide : 2 ≤ 2)) count,ha⟩

/-- The Euler computation uses three filling disks. -/
theorem disk_count (b : Bool) (s t : State) (h : allowed b s t) :
    number (matched b s t) = 8 := by
  rw [circuit_count,h.2.1]
  rfl

end TripleLink
