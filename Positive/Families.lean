import Positive.Size
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Families of face orientations

Fix a state. Two choices of orientations differ by reversing components of
the cut-up resolution. A third solution can be reversed on the same components.
Thus the set of choices is closed under a + b + c. This simple condition
allows us to count without numbering components or choosing bases.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset

namespace Positive

variable {A B C : Type}

@[simp] theorem paint_twice (u : Paint A) : u + u = 0 := by
  funext i
  exact bit_twice _

@[simp] theorem paint_cancel (u v : Paint A) : u + v + v = u := by
  rw [add_assoc, paint_twice, add_zero]

/-- Reversal by the difference of two assignments preserves the family. -/
def Family [Add A] (p : A → Prop) : Prop :=
  ∀ ⦃u v w⦄, p u → p v → p w → p (u + v + w)

theorem Family.prod [Add A] [Add B] {p : A → Prop} {q : B → Prop}
    (hp : Family p) (hq : Family q) :
    Family (fun z : A × B => p z.1 ∧ q z.2) :=
  fun _ _ _ a b c => ⟨hp a.1 b.1 c.1, hq a.2 b.2 c.2⟩

theorem Family.and [Add A] {p q : A → Prop} (hp : Family p) (hq : Family q) :
    Family (fun a => p a ∧ q a) :=
  fun _ _ _ a b c => ⟨hp a.1 b.1 c.1, hq a.2 b.2 c.2⟩

variable [Fintype A] [Fintype B] [Fintype C]

/-- If choices are grouped by a record f, reversal by the difference of two
members of a group returns to the group of a fixed member. This encodes all
choices by a record and a member of the fixed group. -/
theorem number_by_record [AddCommGroup A]
    {p : A → Prop} (hp : Family p) (a : A) (ha : p a)
    (f : A → B) (q : B → Prop) (hq : ∀ x, p x → q (f x))
    (hr : ∀ x y, p x → p y → f x = f y → f (x+y+a) = f a) :
    number p ≤ number q * number (fun x => p x ∧ f x = f a) := by
  let g : B → A := fun b =>
    if h : ∃ x, p x ∧ f x = b then h.choose else a
  have hg (x : A) (hx : p x) : p (g (f x)) ∧ f (g (f x)) = f x := by
    have h : ∃ y, p y ∧ f y = f x := ⟨x,hx,rfl⟩
    simp only [g, dif_pos h]
    exact h.choose_spec
  rw [← number_prod]
  apply number_inj (fun x => ⟨(f x.val, x.val + g (f x.val) + a), ?_⟩)
  · intro x y h
    have h₁ : f x.val = f y.val := congrArg (fun k => k.val.1) h
    have h₂ : x.val + g (f x.val) + a = y.val + g (f y.val) + a :=
      congrArg (fun k => k.val.2) h
    rw [h₁] at h₂
    exact Subtype.ext (add_right_cancel (add_right_cancel h₂))
  · have h := hg x.val x.property
    exact ⟨hq _ x.property, hp x.property h.1 ha, hr _ _ x.property h.1 h.2.symm⟩

end Positive
