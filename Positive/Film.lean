import Positive.Frame
import Positive.History

/-!
# Numbered levels and the connected movie count

The labels used inside one move need have no meaning on other moves.
The numbering of components on each level is fixed. Any test for
connectedness which uses only incidences carried by the labelled steps
will suffice.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD Finset
namespace Positive

/-- Uniqueness of the reference state. The input consists only of
numbered diagram steps and a connectedness statement for their incidence
relations. Each step may have arbitrarily many Reidemeister moves. -/
theorem through_movie {N : ℕ} {n : Fin (N+1) → ℕ} (X : ∀ i, Frame (n i))
    (δ : Fin N → ℤ) (r : ∀ i : Fin N, Fin (n i.castSucc) → Fin (n i.succ) → Prop)
    (events : ∀ i : Fin N, (X i.castSucc).Motion (X i.succ) (δ i) (r i))
    (conn : ∀ T : ∀ i, Fin (n i) → Bool,
      (∀ (i : Fin N) a b, r i a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b)
    (ne : n (Fin.last N) ≠ 0)
    (start : (X 0).OK 1 (fun _ => 1)) :
    ∃ f, (X (Fin.last N)).OK (1 + ∑ i, δ i) f ∧ f 0 = 1 := by
  have motion (i : Fin N) := events i
  unfold Frame.Motion at motion
  choose R hR hs step using motion
  have pin : History.Pinned (S := fun i => Reversals (n i)) R := by
    intro T ht h i
    let U := fun i j => decide (T i j = 0)
    have same (i : Fin N) a b (e : r i a b) : U i.castSucc a = U i.succ b := by
      unfold U
      rw [hs i _ _ (ht i) a b e]
    funext a
    have he := conn U same i a (Fin.last N) ⟨0,Nat.pos_of_ne_zero ne⟩
    unfold U at he
    rw [h] at he
    exact of_decide_eq_true (he.trans (decide_eq_true rfl))
  exact History.carry (S := fun i => Reversals (n i)) R hR pin δ (fun i => (X i).OK) 1 start step

end Positive
