import Positive.CutEnds

/-!
# One stationary saddle and one moving saddle

A flag is a word on the ends with an optional mark. At an ordinary
vertex the word is complementary and there is no mark. Otherwise
the first free interval reads 00 and another reads 11. We keep two
copies of this intermediate vertex, marking which of the two ones
is to be moved next.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive.SaddlePath
variable {I : Type}

def Free (q : I → Bool) : Prop := ∃ i, q i = true

section Order
variable [Fintype I] (q : I → Bool)

private theorem hasNumber (h : Free q) :
    ∃ n : ℕ, ∃ i, q i = true ∧ ((Fintype.equivFin I) i).val = n := by
  obtain ⟨i,hi⟩ := h
  exact ⟨_,i,hi,rfl⟩

/-- Use the same numbering of cuts for all assignments. -/
def first (h : Free q) : I := (Nat.find_spec (hasNumber q h)).choose

theorem first_free (h : Free q) : q (first q h) = true :=
  (Nat.find_spec (hasNumber q h)).choose_spec.1

theorem first_le (h : Free q) (i : I) (hi : q i = true) :
    ((Fintype.equivFin I) (first q h)).val ≤ ((Fintype.equivFin I) i).val := by
  unfold first
  rw [(Nat.find_spec (hasNumber q h)).choose_spec.2]
  exact Nat.find_min' (hasNumber q h) ⟨i,hi,rfl⟩
end Order

def other (p : Port I) : Port I := (p.1,!p.2)
@[simp] theorem other_other (p : Port I) : other (other p) = p := by simp [other]
theorem other_ne (p : Port I) : other p ≠ p := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [other]

/-- Erase the 1 under consideration. This leaves just the stationary
00 and complementary labels on every other interval. -/
def Erased (e : I) (x : Word I) : Prop :=
  x (e,false) = false ∧ x (e,true) = false ∧
  ∀ i, i ≠ e → x (i,true) ≠ x (i,false)

abbrev Flag (I : Type) := Word I × Option (Port I)

/-- In a completed state this is the unique 1 on e. At an intermediate
vertex, use the marked end of the 11 instead. -/
def pivot (e : I) (z : Flag I) : Port I :=
  z.2.getD (e,!z.1 (e,false))

variable [DecidableEq I]

def promote (e : I) (x : Word I) (p : Port I) : Flag I :=
  (toggle p x, if p.1 = e then none else some p)

theorem pivot_promote {e : I} {x : Word I} (h : Erased e x) (p : Port I) :
    pivot e (promote e x p) = p := by
  rcases p with ⟨i,b⟩
  by_cases a : i = e
  · subst i
    cases b <;> simp [pivot,promote,toggle,h.1]
  · simp [pivot,promote,a]

private theorem unchanged {p : Port I} {i : I} (h : i ≠ p.1) (x : Word I) (b : Bool) :
    toggle p x (i,b) = x (i,b) :=
  toggle_off (fun a => h (congrArg Prod.fst a)) x

theorem fill {e : I} {x : Word I} {p : Port I} (h : Erased e x) (he : p.1 = e) :
    Complementary (toggle p x) := by
  rcases p with ⟨i,b⟩
  change i = e at he
  subst i
  intro j
  by_cases a : j = e
  · subst j
    cases b <;> simp [toggle,h.1,h.2.1]
  · rw [unchanged (p := (e,b)) a,unchanged (p := (e,b)) a]
    exact h.2.2 j a

theorem erase_initial {x : Word I} (h : Complementary x) (e : I) :
    x (pivot e (x,none)) = true ∧ Erased e (toggle (pivot e (x,none)) x) := by
  have d := h e
  refine ⟨?_,?_,?_,?_⟩
  · change x (e,!x (e,false)) = true
    cases a : x (e,false) <;> cases b : x (e,true) <;> simp_all
  · change toggle (e,!x (e,false)) x (e,false) = false
    cases a : x (e,false) <;> simp [toggle,a]
  · change toggle (e,!x (e,false)) x (e,true) = false
    cases a : x (e,false) <;> cases b : x (e,true) <;> simp_all [toggle]
  · intro j hj
    rw [unchanged (p := pivot e (x,none)) hj,unchanged (p := pivot e (x,none)) hj]
    exact h j

/-- Both ends of the second interval are 1, and either can be
erased. This includes a loop at a single triple. -/
theorem erase_other {e : I} {x : Word I} {p : Port I}
    (ne : p.1 ≠ e) (hp : x p = true) (h : Erased e (toggle p x)) :
    x (other p) = true ∧ Erased e (toggle (other p) x) := by
  have d := h.2.2 _ ne
  have two : x (p.1,false) = true ∧ x (p.1,true) = true := by
    rcases p with ⟨i,b⟩
    cases b <;> simp [toggle,hp] at d ⊢ <;> exact d
  have eq (i : I) (hi : i ≠ p.1) (b : Bool) :
      toggle (other p) x (i,b) = toggle p x (i,b) := by
    rw [unchanged (p := other p) hi,unchanged (p := p) hi]
  refine ⟨?_,(eq _ ne.symm _).trans h.1,(eq _ ne.symm _).trans h.2.1,?_⟩
  · unfold other
    cases p.2
    · exact two.2
    · exact two.1
  · intro i hi
    by_cases a : i = p.1
    · subst i
      unfold other
      cases p.2 <;> simp [toggle,two.1,two.2]
    · rw [eq _ a,eq _ a]
      exact h.2.2 i hi

variable [Fintype I]

/-- The local sphere rules are imposed separately on z.1. -/
def Shape (q : I → Bool) (z : Flag I) : Prop :=
  match z.2 with
  | none => Complementary z.1
  | some p => ∃ h : Free q, p.1 ≠ first q h ∧ q p.1 = true ∧
      z.1 p = true ∧ Erased (first q h) (toggle p z.1)

theorem marked_iff {q : I → Bool} {x : Word I} {p : Port I} :
    Shape q (x,some p) ↔ Shape q (x,some (other p)) := by
  have swap (p : Port I) (v : Shape q (x,some p)) : Shape q (x,some (other p)) := by
    obtain ⟨h,he,hf,hp,hx⟩ := v
    exact ⟨h,he,hf,erase_other he hp hx⟩
  exact ⟨swap _,fun h => other_other p ▸ swap _ h⟩

theorem marked_free {q : I → Bool} {x : Word I} {p : Port I}
    (h : Shape q (x,some p)) : Free q := h.choose

end Positive.SaddlePath
