import Positive.Families
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Ends of arcs

On 2n cut ends a reversal supported on whole arcs meets any other such
reversal evenly. Any collection with this property has at most 2^n elements.
We give an elementary proof, by summing squares of signed counts.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace Positive
variable {I : Type} [Fintype I]

def meet (u v : Paint I) : Bit := ∑ i, u i * v i

theorem meet_symm (u v : Paint I) : meet u v = meet v u := by
  simp only [meet,mul_comm]

theorem meet_add (u v w : Paint I) : meet (u+v) w = meet u w + meet v w := by
  simp only [meet,Pi.add_apply,add_mul,sum_add_distrib]

theorem meet_add' (u v w : Paint I) : meet u (v+w) = meet u v + meet u w := by
  simp only [meet,Pi.add_apply,mul_add,sum_add_distrib]

def evenSign (a : Bit) : ℤ := if a = 0 then 1 else -1

@[simp] theorem evenSign_zero : evenSign 0 = 1 := rfl

theorem evenSign_add (x y : Bit) : evenSign (x+y) = evenSign x * evenSign y := by
  revert x y
  decide

variable [DecidableEq I]

theorem signed_zero (u : Paint I) (hu : u ≠ 0) :
    ∑ t : Paint I, evenSign (meet t u) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, u i = 1 := by
    by_contra! h
    exact hu (funext fun i => (bit_alt _).resolve_right (h i))
  let e : Paint I := fun j => if i = j then 1 else 0
  have h : meet e u = 1 := by
    simp [meet,e,ite_mul,hi]
  let f := Function.Involutive.toPerm (fun t : Paint I => t+e) (fun t => paint_cancel t e)
  have a : ∑ t : Paint I, evenSign (meet t u) = ∑ t : Paint I, -evenSign (meet t u) := by
    refine Fintype.sum_equiv f _ _ fun t => ?_
    change evenSign (meet t u) = -evenSign (meet (t+e) u)
    rw [meet_add,h,evenSign_add,show evenSign 1 = -1 by decide,mul_neg_one,neg_neg]
  rw [sum_neg_distrib] at a
  omega

theorem signed_eq (u v : Paint I) :
    ∑ t : Paint I, evenSign (meet t u) * evenSign (meet t v) =
      if u = v then (Fintype.card (Paint I) : ℤ) else 0 := by
  simp only [← evenSign_add, ← meet_add']
  split
  · subst v
    simp [meet]
  · rename_i h
    exact signed_zero _ fun hz => h (by
      have e := congrArg (· + v) hz
      simpa using e)

theorem even_ends (p : Paint I → Prop) {n : ℕ} (hI : Fintype.card I = n+n)
    (h : ∀ x, p x → ∀ y, p y → meet x y = 0) : number p ≤ 2 ^ n := by
  let S := univ.filter p
  let a : Paint I → ℤ := fun t => ∑ u ∈ S, evenSign (meet t u)
  have hc : (∑ t, a t * a t) = (S.card : ℤ) * Fintype.card (Paint I) := by
    simp only [a,sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Paint I))) (t := S), signed_eq]
    simp
  have hs (t : Paint I) (ht : t ∈ S) : a t = S.card := by
    calc
      a t = ∑ _u ∈ S, (1 : ℤ) := by
        apply sum_congr rfl
        intro u hu
        rw [h t (mem_filter.mp ht).2 u (mem_filter.mp hu).2, evenSign_zero]
      _ = _ := by simp
  have hl : (S.card : ℤ) * ((S.card : ℤ) * S.card) ≤
      (S.card : ℤ) * Fintype.card (Paint I) := by
    rw [← hc]
    calc
      _ = ∑ t ∈ S, a t * a t := by
        rw [sum_congr rfl (show ∀ t ∈ S, a t * a t = (S.card : ℤ) * S.card from
          fun t ht => by rw [hs _ ht])]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => mul_self_nonneg _
  rw [number,Fintype.card_subtype]
  change S.card ≤ _
  by_cases hz : S.card = 0
  · simp [hz]
  have hle : S.card * S.card ≤ Fintype.card (Paint I) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
    exact Int.ofNat_le.mp (by simp only [Int.natCast_mul]; exact hl)
  rw [show Fintype.card (Paint I) = 2^n * 2^n by
    simp [Paint,ZMod.card,hI,pow_add]] at hle
  exact Nat.mul_self_le_mul_self_iff.mp hle

end Positive
