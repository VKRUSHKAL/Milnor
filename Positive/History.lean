import Positive.Transport

/-!
# Following the original orientation through a connected movie

Zero is the original orientation. If an assignment with nonzero count
on a cut can be continued by zero from the very next level on, the whole
history ends at zero. Connectedness then forces the assignment to be
zero too. Consequently the all-zero count is one at every cut. This
works even when an intermediate level has several components or none.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive
namespace History
variable {n : ℕ} {S : Fin (n+1) → Type} [∀ i, Zero (S i)]
  (r : ∀ i : Fin n, S i.castSucc → S i.succ → Prop)

def Pinned : Prop :=
  ∀ T : ∀ i, S i, (∀ i : Fin n, r i (T i.castSucc) (T i.succ)) →
    T (Fin.last n) = 0 → ∀ j, T j = 0

/-- A prefix with the unused part set to zero. -/
def Reaches (i : Fin (n+1)) (x : S i) : Prop :=
  ∃ T : ∀ j, S j, T i = x ∧
    (∀ j : Fin n, j.val < i.val → r j (T j.castSucc) (T j.succ)) ∧
    (∀ j, i.val < j.val → T j = 0)

theorem initial (x : S 0) : Reaches r 0 x := by
  refine ⟨Function.update (fun _ => 0) 0 x,Function.update_self _ _ _,?_,?_⟩
  · intro j hj; exact (Nat.not_lt_zero _ hj).elim
  · intro j hj
    exact Function.update_of_ne (show j ≠ 0 by omega) _ _

theorem advance (i : Fin n) {x : S i.castSucc} {y : S i.succ}
    (h : Reaches r i.castSucc x) (e : r i x y) : Reaches r i.succ y := by
  obtain ⟨T,hx,pre,post⟩ := h
  refine ⟨Function.update T i.succ y,Function.update_self _ _ _,?_,?_⟩
  · intro j hj
    change j.val < i.val + 1 at hj
    rw [Function.update_of_ne (show j.castSucc ≠ i.succ from Fin.ne_of_val_ne (Nat.ne_of_lt hj))]
    by_cases he : j = i
    · subst j
      rw [Function.update_self,hx]
      exact e
    · rw [Function.update_of_ne (show j.succ ≠ i.succ from fun e => he (Fin.succ_injective _ e))]
      exact pre j (show j.val < i.val by omega)
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i.succ by omega)]
    exact post j (Nat.lt_trans (Nat.lt_succ_self _) hj)

variable (original : ∀ i, r i 0 0) (connected : Pinned r)
include original connected

theorem forced (i : Fin n) {x : S i.castSucc} (h : Reaches r i.castSucc x)
    (e : r i x 0) : x = 0 := by
  obtain ⟨T,hx,pre,post⟩ := h
  have k (j : Fin n) : r j (T j.castSucc) (T j.succ) := by
    by_cases he : j = i
    · subst j
      rw [hx,post i.succ (Nat.lt_succ_self _)]
      exact e
    rcases lt_or_gt_of_ne he with h|h
    · exact pre j h
    · rw [post j.castSucc h,post j.succ (Nat.lt_succ_of_lt h)]
      exact original j
  exact hx.symm.trans (connected T k (post _ i.isLt) _)

variable [∀ i, Fintype (S i)]

theorem next (i : Fin n) (f : S i.castSucc → ℕ) (hf : f 0 = 1)
    (hr : ∀ a, f a ≠ 0 → Reaches r i.castSucc a) :
    propagate (r i) f 0 = 1 ∧ ∀ b, propagate (r i) f b ≠ 0 → Reaches r i.succ b := by
  constructor
  · unfold propagate
    rw [sum_eq_single 0]
    · rw [mark_true (original i),hf,mul_one]
    · intro a _ ha
      by_cases h : f a = 0
      · rw [h,zero_mul]
      · have e : ¬r i a 0 := fun e => ha (forced r original connected i (hr a h) e)
        rw [mark_false e,mul_zero]
    · simp
  · intro b hb
    by_contra h
    apply hb
    apply sum_eq_zero
    intro a _
    by_cases ha : f a = 0
    · rw [ha,zero_mul]
    · have e : ¬r i a b := fun e => h (advance r i (hr a ha) e)
      rw [mark_false e,mul_zero]

theorem pass (P : ∀ i, (S i → ℕ) → Prop)
    (h0 : P 0 (fun _ => 1))
    (step : ∀ (i : Fin n) f, P i.castSucc f → P i.succ (propagate (r i) f)) :
    ∃ f, P (Fin.last n) f ∧ f 0 = 1 := by
  have a (i : Fin (n+1)) : ∃ f, P i f ∧ f 0 = 1 ∧ ∀ x, f x ≠ 0 → Reaches r i x := by
    induction i using Fin.induction with
    | zero => exact ⟨_,h0,rfl,fun x _ => initial r x⟩
    | succ j ih =>
      obtain ⟨f,hf,h,hr⟩ := ih
      exact ⟨_,step j f hf,next r original connected j f h hr⟩
  obtain ⟨f,hf,h,-⟩ := a (Fin.last n)
  exact ⟨f,hf,h⟩

omit original connected in
def weight (δ : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  ∑ j, if j.val < i.val then δ j else 0

omit original connected in
theorem weight_start (δ : Fin n → ℤ) : weight δ 0 = 0 := by simp [weight]

omit original connected in
theorem weight_end (δ : Fin n → ℤ) : weight δ (Fin.last n) = ∑ j, δ j := by
  exact sum_congr rfl (fun j _ => if_pos j.isLt)

omit original connected in
theorem weight_next (δ : Fin n → ℤ) (i : Fin n) :
    weight δ i.succ = weight δ i.castSucc + δ i := by
  have k (j : Fin n) :
      (if j.val < i.succ.val then δ j else 0) =
      (if j.val < i.castSucc.val then δ j else 0) + (if j = i then δ j else 0) := by
    change (if j.val < i.val + 1 then δ j else 0) =
      (if j.val < i.val then δ j else 0) + (if j = i then δ j else 0)
    split_ifs <;> omega
  unfold weight
  simp_rw [k]
  rw [sum_add_distrib]
  simp

theorem carry (δ : Fin n → ℤ) (P : ∀ i, ℤ → (S i → ℕ) → Prop) (m : ℤ)
    (h0 : P 0 m (fun _ => 1))
    (step : ∀ (i : Fin n) k f, P i.castSucc k f → P i.succ (k + δ i) (propagate (r i) f)) :
    ∃ f, P (Fin.last n) (m + ∑ i, δ i) f ∧ f 0 = 1 := by
  rw [← weight_end]
  apply pass r original connected (fun i => P i (m + weight δ i))
  · rwa [weight_start,add_zero]
  · intro i f hf
    rw [weight_next,← add_assoc]
    exact step i _ _ hf

end History
end Positive
