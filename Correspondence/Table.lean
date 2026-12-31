import Positive.TripleRule

/-!
# Counting the three rows in Section 2.3 of the manuscript

This is an extra check outside the proof of the genus estimate.
In row I, directly require
arrows which go straight through all six crossings of the link sphere
and give the desired oriented smoothings. For rows II and III count
the marked ends in each opposite pair. In particular the converse for
row I is checked, even though only the forward implication is needed
when counting resolutions.
-/

set_option autoImplicit false
noncomputable section

namespace Positive.Triple.Inspection
open Polygon

/-- Arrows of orientations of the three original link circles.
The arrows at opposite rays must continue straight through a crossing. -/
def first (b : Bool) (s t : State) : Prop :=
  ∃ x y : Arrows, Picture b s t x y ∧ uncut x ∧ uncut y

private def strands (u : J → Bit) : Arrows :=
  fun p => if p.2 = 0 then u p.1 else if p.2 = 1 then u (next p.1) + 1
           else if p.2 = 2 then u p.1 + 1 else u (next p.1)

private theorem lines (u : J → Bit) :
    edges next (strands u) ∧ uncut (strands u) := by
  have e : ∀ x : Bit, x + 1 + x = 1 ∧ x + (x + 1) = 1 := by decide
  exact ⟨fun i => (e _).1,fun i => ⟨(e _).2,(e _).1⟩⟩

private theorem read (o : Bool) (u : J → Bit) (i : J) :
    chosen o (fan (strands u) i) = (if u i = u (next i) + 1 then o else !o) := by
  rfl

theorem first_iff (b : Bool) (s t : State) :
    first b s t ↔ s = t ∧ (s 0 ^^ s 1 ^^ s 2) = b := by
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    have u : (lower b).toPage.clean s x := ⟨⟨h.low,h.fit₁⟩,fun i => (hx i).fixed⟩
    have v : (lower b).toPage.clean t y := ⟨⟨h.high,h.fit₂⟩,fun i => (hy i).fixed⟩
    have eq := ends_inj hx (uncut_flip next hy)
      ((seam_iff x y).mpr ⟨h.join₁,h.join₂⟩)
    refine ⟨?_,oriented_parity b s x u⟩
    funext i
    rw [← (active_clean _ _ u).2 i,← (active_clean _ _ v).2 i,eq,chosen_flip y h.high]
  · rintro ⟨rfl,h⟩
    -- Choose the direction at ray 0 of crossing 0. The prescribed
    -- choices at crossings 0 and 2 force the two other directions.
    let u : J → Bit := tri 0 (bit (s 0)) (bit (!s 2))
    let x := strands u
    obtain ⟨hx,gx⟩ := lines u
    have hs (i : J) : chosen (over b i) (fan x i) = s i := by
      rw [read]
      fin_cases i
      · exact (show ∀ a : Bool, (if (0 : Bit) = bit a+1 then true else false) = a by
          decide) (s 0)
      · exact (show ∀ a c d b : Bool, (a ^^ c ^^ d) = b →
          (if bit a = bit (!d)+1 then b else !b) = c by decide) _ _ _ _ h
      · exact (show ∀ d : Bool, (if bit (!d) = 0+1 then false else true) = d by
          decide) (s 2)
    have link : ends x = ends (flip next (flip next x)) := by rw [flip_twice]
    obtain ⟨l,r⟩ := (seam_iff _ _).mp link
    refine ⟨x,flip next x,⟨hx,edges_flip _ hx,l,r,?_,?_⟩,gx,uncut_flip _ gx⟩
    · intro i
      rw [← hs]
      exact (gx i).smooth _
    · intro i
      rw [← hs,← chosen_flip x hx]
      exact (uncut_flip _ gx i).smooth _

/-- Number of inward labels equal to one in the given opposite pair. -/
def marked (s t : State) (i : J) := (s i).toNat + (!t i).toNat

def second (b : Bool) (s t : State) : Prop :=
  marked s t (B b) = 2 ∧ marked s t A + marked s t (C b) = 1

def third (b : Bool) (s t : State) : Prop :=
  marked s t (C b) = 2 ∧ marked s t A = 1 ∧ marked s t (B b) = 0

private theorem state_eq (s t : State) :
    s = t ↔ s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨a,c,d⟩
    funext i
    fin_cases i
    · exact a
    · exact c
    · exact d

private def rowOne (b : Bool) (s t : State) : Prop :=
  (s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2) ∧ (s 0 ^^ s 1 ^^ s 2) = b

private theorem rowOne_iff (b : Bool) (s t : State) :
    rowOne b s t ↔ first b s t := by rw [rowOne,← state_eq,first_iff]

set_option maxHeartbeats 800000 in
theorem table_iff (b : Bool) (s t : State) :
    table b s t = true ↔ first b s t ∨ second b s t ∨ third b s t := by
  rw [← rowOne_iff]
  obtain ⟨x,y,z,rfl⟩ := cases_state s
  obtain ⟨x',y',z',rfl⟩ := cases_state t
  unfold second third rowOne
  revert b x y z x' y' z'
  decide

/-- The six inward end labels are s and the complement of t.
Every allowed smoothing has exactly three marked ends. -/
theorem three_marks (b : Bool) (s t : State) (ok : table b s t = true) :
    marked s t 0 + marked s t 1 + marked s t 2 = 3 := by
  obtain ⟨x,y,z,rfl⟩ := cases_state s
  obtain ⟨x',y',z',rfl⟩ := cases_state t
  revert b x y z x' y' z'
  decide

/-- In row I, each opposite pair contains exactly one mark. -/
theorem one_per_pair {b : Bool} {s t : State} (h : first b s t) (i : J) :
    marked s t i = 1 := by
  obtain ⟨rfl,_⟩ := (first_iff b s t).mp h
  unfold marked
  cases s i <;> rfl

/-- Any two choices in distinct pairs determine a row I entry. -/
theorem two_determine {b : Bool} {s t u v : State}
    (h : first b s t) (g : first b u v) (j : J)
    (agree : ∀ i, i ≠ j → s i = u i) : s = u ∧ t = v := by
  obtain ⟨rfl,hs⟩ := (first_iff b s t).mp h
  obtain ⟨rfl,hu⟩ := (first_iff b u v).mp g
  have e := hs.trans hu.symm
  have base : ∀ a b c d e f : Bool,
      (a ^^ b ^^ c) = (d ^^ e ^^ f) →
      ((a=d ∧ b=e) ∨ (b=e ∧ c=f) ∨ (a=d ∧ c=f)) → a=d ∧ b=e ∧ c=f := by decide
  have same : s 0 = u 0 ∧ s 1 = u 1 ∧ s 2 = u 2 := by
    apply base _ _ _ _ _ _ e
    fin_cases j
    · exact .inr (.inl ⟨agree _ (by decide),agree _ (by decide)⟩)
    · exact .inr (.inr ⟨agree _ (by decide),agree _ (by decide)⟩)
    · exact .inl ⟨agree _ (by decide),agree _ (by decide)⟩
  have w := (state_eq s u).mpr same
  exact ⟨w,w⟩


/-- The height of a strand e_i running from dart 1 of i to dart 0 of
i+1. The values 2, 1, 0 indicate the top, middle and bottom sheets. -/
def level (b : Bool) : J → ℕ := tri (if b then 1 else 0) (if b then 0 else 1) 2

def incident (i : J) (x y : ℕ) (b : Bool) : Prop :=
  (level b (next.symm i) = x ∧ level b i = y) ∨
  (level b (next.symm i) = y ∧ level b i = x)

theorem height_order (b : Bool) :
    (∀ i, over b i = true ↔ level b (next.symm i) > level b i) ∧
    incident A 1 0 b ∧ incident (B b) 2 0 b ∧ incident (C b) 2 1 b := by
  unfold incident
  revert b
  decide

open Finset

private def three : (Bool × Bool × Bool) ≃ State where
  toFun := fun p => lab p.1 p.2.1 p.2.2
  invFun := fun s => (s 0,s 1,s 2)
  left_inv := fun _ => rfl
  right_inv := fun _ => (state_eq _ _).mpr ⟨rfl,rfl,rfl⟩

private def twice (f : Bool → ℕ) := f false + f true

private def allStates (f : State → ℕ) : ℕ :=
  twice fun a => twice fun c => twice fun d => f (lab a c d)

private theorem sum_states (f : State → ℕ) : ∑ s, f s = allStates f := by
  rw [← Equiv.sum_comp three f]
  simp only [Fintype.sum_prod_type,Polygon.sum_bool]
  rfl

/-- The number of pairs of lower and upper states in a row. -/
def count (P : State → State → Prop) : ℕ :=
  number (fun w : State × State => P w.1 w.2)

private def six (test : State → State → Bool) : ℕ :=
  allStates fun s => allStates fun t => if test s t then 1 else 0

private theorem count_eq (P : State → State → Prop) (test : State → State → Bool)
    (h : ∀ s t, test s t = true ↔ P s t) : count P = six test := by
  classical
  unfold count
  have hh : (fun w : State × State => P w.1 w.2) =
      (fun w : State × State => test w.1 w.2 = true) :=
    funext fun w => propext (h _ _).symm
  rw [hh,number,Fintype.card_subtype,← Nat.cast_id (Finset.card _),
    Finset.natCast_card_filter,Fintype.sum_prod_type]
  simp only [sum_states,six]

set_option maxHeartbeats 1200000 in
theorem row_sizes (b : Bool) :
    count (first b) = 4 ∧ count (second b) = 4 ∧ count (third b) = 2 ∧
      count (fun s t => table b s t = true) = 10 := by
  rw [count_eq _ (fun s t => decide ((s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2) ∧
     (s 0 ^^ s 1 ^^ s 2) = b)) (fun s t => decide_eq_true_iff.trans (rowOne_iff b s t)),
    count_eq (second b) (fun s t => decide (marked s t (B b) = 2 ∧
      marked s t A + marked s t (C b) = 1)) (fun _ _ => decide_eq_true_iff),
    count_eq (third b) (fun s t => decide (marked s t (C b) = 2 ∧
      marked s t A = 1 ∧ marked s t (B b) = 0)) (fun _ _ => decide_eq_true_iff),
    count_eq _ (table b) (fun _ _ => Iff.rfl)]
  cases b <;> decide


end Positive.Triple.Inspection
