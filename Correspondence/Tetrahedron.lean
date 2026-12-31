import Positive.TripleLink

/-!
# The tetrahedron in Figure 3

An independent comparison of the checkerboard count with the return map used
in the proof. The four vertices are the four circuits of the shading
H = B. At each of the six crossings read off which two of these
circuits meet there. For every smoothing, including the disallowed
ones, compare the components of the spanning graph to the circuits of
the actual 24-dart matching. No planar graph formula is assumed.
-/

set_option autoImplicit false
noncomputable section
open Positive Positive.Polygon Positive.Triple ReturnMap

namespace Tetrahedron
abbrev V := Fin 4
abbrev End := J × Bool

/-- The lower label is s, the upper inward label is the complement of t. -/
def inward (s t : State) (e : End) : Bool :=
  if e.2 then !t e.1 else s e.1

/-- In the shading both ends of B carry 1 and all others carry 0. -/
def shade (b : Bool) : State := fun i => decide (i = B b)
def upperShade (b : Bool) : State := fun i => !shade b i

/-- The two section positions arriving at this crossing in the shading. -/
def edge (b : Bool) (e : End) : Pair :=
  let v := travel b (shade b) (upperShade b) initial e.1
  if e.2 then v.2 else v.1

def meets (b : Bool) (e : End) (i : V) : Bool :=
  (edge b e).1 == i || (edge b e).2 == i

set_option maxHeartbeats 2500000 in
/-- The section returns pointwise. The six pairs are precisely the edges
of a tetrahedron. The two ends of a pair give disjoint edges. -/
theorem complete (b : Bool) :
    back b (shade b) (upperShade b) initial = initial ∧
    (∀ e, inward (shade b) (upperShade b) e = decide (e.1 = B b)) ∧
    (∀ e, (edge b e).1 ≠ (edge b e).2) ∧
    (∀ i j, i ≠ j → ∃ e, meets b e i = true ∧ meets b e j = true) ∧
    (∀ e f, (∀ i, meets b e i = meets b f i) → e = f) ∧
    (∀ e f, (∀ i, meets b e i = true → meets b f i = false) ↔
      e.1 = f.1 ∧ e.2 ≠ f.2) := by
  cases b <;> decide

/-- The selected edges are exactly H symmetric difference B. -/
def selected (b : Bool) (s t : State) (e : End) : Bool :=
  inward s t e != shade b e.1

def edgeCount (b : Bool) (s t : State) : ℕ :=
  ∑ e, (selected b s t e).toNat

/-- The spanning graph has four vertices even when no band is present. -/
def graph (b : Bool) (s t : State) (i j : V) : Prop :=
  ∃ e, selected b s t e = true ∧ (edge b e).1 = i ∧ (edge b e).2 = j

abbrev Pieces (b : Bool) (s t : State) := Quotient (Relation.EqvGen.setoid (graph b s t))
def k (b : Bool) (s t : State) : ℕ := Nat.card (Pieces b s t)

/-- Assign a bit to each vertex. The assignment must be constant along
the selected edges, with no restriction at the other edges. -/
def read (z : Quad Bit) (j : V) : Bit :=
  if j=0 then z.1.1 else if j=1 then z.1.2 else if j=2 then z.2.1 else z.2.2

def colours : Quad Bit ≃ Paint V where
  toFun := read
  invFun := fun w => ((w 0,w 1),(w 2,w 3))
  left_inv := fun _ => rfl
  right_inv := by
    intro w
    funext i
    fin_cases i <;> rfl

def agrees (b : Bool) (s t : State) (z : Quad Bit) (e : End) : Bool :=
  !selected b s t e || decide (read z (edge b e).1 = read z (edge b e).2)

def ok (b : Bool) (s t : State) (z : Quad Bit) : Bool :=
  let p := agrees b s t z
  p (0,false) && p (0,true) && p (1,false) && p (1,true) && p (2,false) && p (2,true)

private theorem check_all (p : End → Bool) :
    (p (0,false) && p (0,true) && p (1,false) && p (1,true) && p (2,false) && p (2,true)) =
      true ↔ ∀ e, p e = true := by
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨p₀,p₁⟩,p₂⟩,p₃⟩,p₄⟩,p₅⟩ ⟨i,j⟩
    fin_cases i <;> cases j <;> assumption
  · exact fun h => ⟨⟨⟨⟨⟨h _,h _⟩,h _⟩,h _⟩,h _⟩,h _⟩

private theorem check_iff (b : Bool) (s t : State) (z : Quad Bit) :
    ok b s t z = true ↔ ConstantAlong (graph b s t) (colours z) := by
  rw [ok,check_all]
  constructor
  · rintro h i j ⟨e,he,rfl,rfl⟩
    change read z (edge b e).1 = read z (edge b e).2
    simpa [agrees,he] using h e
  · intro h e
    by_cases he : selected b s t e = true
    · have eq : read z (edge b e).1 = read z (edge b e).2 := h ⟨e,he,rfl,rfl⟩
      simp [agrees,eq]
    · simp [agrees,he]

private def graphSewing (E : V → V → Prop) : Sewing (ConstantAlong E) where
  edge := E
  reverse := by
    intro u hu d
    constructor
    · intro hd i j e
      have a : u i + d i = u j + d j := hd e
      rw [hu e] at a
      exact add_left_cancel a
    · intro hd i j e
      show u i + d i = u j + d j
      rw [hu e,hd e]

/-- Every component, including an isolated vertex, contributes one bit. -/
theorem graph_count (b : Bool) (s t : State) :
    number (fun z => ok b s t z = true) = 2 ^ k b s t := by
  classical
  have hg : ConstantAlong (graph b s t) 0 := fun _ _ _ => rfl
  let _ := Fintype.ofFinite (Pieces b s t)
  rw [number_eq colours (check_iff b s t),k,Nat.card_eq_fintype_card]
  exact (graphSewing (graph b s t)).cardinal hg

private def both (f : Bit → ℕ) := f 0 + f 1
private def onFour (f : Quad Bit → ℕ) :=
  both fun a => both fun c => both fun u => both fun v => f ((a,c),(u,v))

private theorem sum_bits (f : Bit → ℕ) : ∑ x, f x = both f := by
  rw [show (Finset.univ : Finset Bit) = {0,1} by decide]
  simp [both]

private theorem counts (p : Quad Bit → Prop) [DecidablePred p] :
    number p = onFour (fun z => if p z then 1 else 0) := by
  rw [number,Fintype.card_subtype,← Nat.cast_id (Finset.card _),Finset.natCast_card_filter]
  simp only [Fintype.sum_prod_type,sum_bits,both,onFour]

private def bands (b : Bool) (s t : State) : ℕ :=
  let p := fun e => (selected b s t e).toNat
  (p (0,false)+p (0,true)) + (p (1,false)+p (1,true)) + (p (2,false)+p (2,true))

private theorem bands_eq (b : Bool) (s t : State) : edgeCount b s t = bands b s t := by
  have three (f : J → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 := by
    rw [show (Finset.univ : Finset J) = {0,1,2} by decide]
    simp [add_assoc]
  simp only [edgeCount,Fintype.sum_prod_type,three,Polygon.sum_bool,bands]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
/-- Enumerate the two height orders and all six inward bits. The check
is reduced in the Lean kernel, using no native code axiom. -/
private theorem finite_check (b : Bool) (s t : State) :
    onFour (fun z => if back b s t z = z then 1 else 0) * 16 =
    (onFour (fun z => if ok b s t z then 1 else 0))^2 * 2^bands b s t := by
  obtain ⟨a,c,d,rfl⟩ := cases_state s
  obtain ⟨x,y,z,rfl⟩ := cases_state t
  cases b <;> cases a <;> cases c <;> revert d x y z <;> decide

/-- Equation (2.3), rearranged to avoid subtraction in natural numbers.
The left count is the actual smoothed link. The right count is the
number of components of the four-vertex graph with selected bands. -/
theorem circles (b : Bool) (s t : State) :
    Nat.card (TripleLink.Circuits b s t) + 4 = 2 * k b s t + edgeCount b s t := by
  have e := finite_check b s t
  rw [← counts (fun z => back b s t z = z), ← counts (fun z => ok b s t z = true),
      ← number_equiv (fixedEquiv b s t), TripleLink.circuit_count, graph_count,
      ← bands_eq] at e
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  change (2 : ℕ) ^ (Nat.card (TripleLink.Circuits b s t) + 4) =
         2 ^ (2 * k b s t + edgeCount b s t)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm 2 (k _ _ _),Nat.pow_mul]
  exact e

/-- Three distinct edges in a tetrahedron form a triangle just when
there is a vertex met by none of the three. -/
def Triangle (b : Bool) (s t : State) : Prop :=
  edgeCount b s t = 3 ∧ ∃ i, ∀ e, selected b s t e = true → meets b e i = false

private theorem same_labels (s t : State) :
    s = t ↔ s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨x,y,z⟩
    funext i
    fin_cases i <;> assumption

set_option maxHeartbeats 3000000 in
/-- Compare the triangular case with the oriented first row. -/
theorem triangle_iff (b : Bool) (s t : State) :
    Triangle b s t ↔ s = t ∧ (s 0 ^^ s 1 ^^ s 2) = b := by
  rw [Triangle,bands_eq,same_labels]
  obtain ⟨a,c,d,rfl⟩ := cases_state s
  obtain ⟨x,y,z,rfl⟩ := cases_state t
  cases b <;> cases a <;> revert c d x y z <;> decide

set_option maxHeartbeats 2000000 in
/-- The three geometric rows, using the actual circuits and their
opposite pairs. -/
theorem rows (b : Bool) (s t : State) :
    TripleLink.allowed b s t ↔ Triangle b s t ∨
      (ones s t (B b) = 2 ∧ ones s t A + ones s t (C b) = 1) ∨
      (ones s t (C b) = 2 ∧ ones s t A = 1 ∧ ones s t (B b) = 0) := by
  rw [TripleLink.allowed_iff,triangle_iff,same_labels]
  obtain ⟨a,c,d,rfl⟩ := cases_state s
  obtain ⟨x,y,z,rfl⟩ := cases_state t
  cases b <;> revert a c d x y z <;> decide

set_option maxHeartbeats 4000000 in
private theorem erased_count (b : Bool) (s t : State) :
    ones s t 0 + ones s t 1 + ones s t 2 = 2 →
    onFour (fun z => if back b s t z = z then 1 else 0) =
       2 ^ (if exceptional b s t then 4 else 2 : ℕ) := by
  obtain ⟨a,c,d,rfl⟩ := cases_state s
  obtain ⟨x,y,z,rfl⟩ := cases_state t
  cases b <;> cases a <;> revert c d x y z <;> decide

/-- At the erased picture of Lemma 3.1 the two marks give four
circles exactly for E = B. In all other cases they give two. -/
theorem erased (b : Bool) (s t : State)
    (h : ones s t 0 + ones s t 1 + ones s t 2 = 2) :
    Nat.card (TripleLink.Circuits b s t) = if exceptional b s t then 4 else 2 := by
  have check := erased_count b s t h
  rw [← counts (fun z => back b s t z = z),← number_equiv (fixedEquiv b s t),
      TripleLink.circuit_count] at check
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) check

end Tetrahedron
