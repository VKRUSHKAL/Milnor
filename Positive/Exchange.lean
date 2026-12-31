import Positive.Marked

/-!
# An exchange and its inverse

At a fixed assignment of arrows, lower the distinguished 1, use
its local partner, and put a 1 at that new site. Lowering the new
1 recovers the very same erased word. A switch along a double circle
is represented using the cuts of the movie, just like any other
trip which closes up.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive.SaddlePath
variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : I → Bool} {A : Word I → Prop}

def Valid (q : I → Bool) (A : Word I → Prop) (z : Flag I) :=
  Shape q z ∧ A z.1

abbrev Addable (q : I → Bool) (A : Word I → Prop) (x : Word I) :=
  Offer true (fun p => q p.1) x A

def erase (e : I) (z : Flag I) : Word I := toggle (pivot e z) z.1

/-- The marked vertex seen from its erased picture. -/
theorem lower {z : Flag I} (hz : Valid q A z) (h : Free q) :
    Erased (first q h) (erase (first q h) z) ∧
    Addable q A (erase (first q h) z) (pivot (first q h) z) ∧
    promote (first q h) (erase (first q h) z) (pivot (first q h) z) = z := by
  let e := first q h
  obtain ⟨hs,ha⟩ := hz
  have data : Erased e (erase e z) ∧ q (pivot e z).1 = true ∧
      z.1 (pivot e z) = true ∧ (if (pivot e z).1 = e then none else some (pivot e z)) = z.2 := by
    rcases z with ⟨x,_|p⟩
    · have w := erase_initial (x := x) hs e
      exact ⟨w.2,first_free q h,w.1,if_pos rfl⟩
    · obtain ⟨g,ne,f,p1,hx⟩ := hs
      exact ⟨hx,f,p1,if_neg ne⟩
  obtain ⟨hx,hf,hp,he⟩ := data
  refine ⟨hx,⟨hf,?_,?_⟩,?_⟩
  · change toggle (pivot e z) z.1 (pivot e z) ≠ true
    simp [hp]
  · unfold erase
    rwa [toggle_twice]
  · apply Prod.ext
    · exact toggle_twice _ _
    · exact he

/-- Conversely each legal addition fills the 00 or marks one end
of the new 11. In both cases it is the pivot for the reverse move. -/
theorem raise {h : Free q} {x : Word I} {p : Port I}
    (hx : Erased (first q h) x) (hp : Addable q A x p) :
    Valid q A (promote (first q h) x p) ∧
    erase (first q h) (promote (first q h) x p) = x ∧
    pivot (first q h) (promote (first q h) x p) = p := by
  have e := pivot_promote hx p
  refine ⟨⟨?_,hp.2.2⟩,?_,e⟩
  · by_cases he : p.1 = first q h
    · rw [promote, if_pos he]
      exact fill hx he
    · rw [promote, if_neg he]
      refine ⟨h,he,hp.1,?_,?_⟩
      · change toggle p x p = true
        simp [hp.2.1]
      · exact (toggle_twice p x).symm ▸ hx
  · rw [erase,e]
    exact toggle_twice _ _

end Positive.SaddlePath
