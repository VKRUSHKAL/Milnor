import Positive.Partners

/-!
# The two ends of a cut

Write a smoothing at an internal page as s on the incoming side
of the next layer, and !s on the outgoing side of the preceding
one. These entries may temporarily be independent. This file gives
the bookkeeping for appending a page, including the change of
viewing normal at the outgoing end.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Positive.SaddlePath
abbrev Port (I : Type) := I × Bool
abbrev Word (I : Type) := Labels (Port I)

variable {I J K : Type}

/-- The two viewing directions on the very same smoothing. -/
def diag (s : Labels I) : Word I := fun p => if p.2 then !s p.1 else s p.1
def read (x : Word I) : Labels I := fun i => x (i,false)
def Complementary (x : Word I) : Prop := ∀ i, x (i,true) ≠ x (i,false)

@[simp] theorem read_diag (s : Labels I) : read (diag s) = s := rfl

theorem complete (s : Labels I) : Complementary (diag s) := by
  intro i
  cases hs : s i <;> simp [diag,hs]

theorem restore {x : Word I} (h : Complementary x) : diag (read x) = x := by
  funext ⟨i,b⟩
  cases b
  · rfl
  · have e := h i
    change (!x (i,false)) = x (i,true)
    cases u : x (i,false) <;> cases v : x (i,true) <;> simp_all

/-- Internal double curves indexed by I, followed by a new cut J. -/
def earlier (x : Word (I ⊕ J)) : Word I := fun p => x (.inl p.1,p.2)
def incoming (x : Word (I ⊕ J)) : Labels J := fun j => x (.inr j,false)
def outgoing (x : Word (I ⊕ J)) : Labels J := fun j => !x (.inr j,true)

@[simp] theorem earlier_diag (s : Labels I) (t : Labels J) :
    earlier (diag (Sum.elim s t)) = diag s := rfl
@[simp] theorem incoming_diag (s : Labels I) (t : Labels J) :
    incoming (diag (Sum.elim s t)) = t := rfl
@[simp] theorem outgoing_diag (s : Labels I) (t : Labels J) :
    outgoing (diag (Sum.elim s t)) = t := by
  funext j
  simp [outgoing,diag]

/-- Identification of each old or new occurrence with one specific
end of a cut, keeping the outgoing page K exposed. -/
def appendEnds (I J K : Type) :
    ((Port I ⊕ J) ⊕ (J ⊕ K)) ≃ (Port (I ⊕ J) ⊕ K) where
  toFun
    | .inl (.inl (i,b)) => .inl (.inl i,b)
    | .inl (.inr j) => .inl (.inr j,true)
    | .inr (.inl j) => .inl (.inr j,false)
    | .inr (.inr k) => .inr k
  invFun
    | .inl (.inl i,b) => .inl (.inl (i,b))
    | .inl (.inr j,true) => .inl (.inr j)
    | .inl (.inr j,false) => .inr (.inl j)
    | .inr k => .inr (.inr k)
  left_inv := by rintro ((⟨i,b⟩ | j) | (j | k)) <;> rfl
  right_inv := by rintro (⟨(i|j),(_|_)⟩ | k) <;> rfl

section
variable [DecidableEq I] [DecidableEq J] (x : Word (I ⊕ J))

theorem changeEarlier (i : I) (b : Bool) :
    earlier (toggle (.inl i,b) x) = toggle (i,b) (earlier x) ∧
    incoming (toggle (.inl i,b) x) = incoming x ∧
    outgoing (toggle (.inl i,b) x) = outgoing x := by
  refine ⟨?_,?_,?_⟩
  · funext ⟨j,c⟩
    simp [earlier,toggle,Function.update_apply,Prod.mk.injEq]
  · funext j
    simp [incoming,toggle]
  · funext j
    simp [outgoing,toggle]

theorem changeIncoming (j : J) :
    earlier (toggle (.inr j,false) x) = earlier x ∧
    incoming (toggle (.inr j,false) x) = toggle j (incoming x) ∧
    outgoing (toggle (.inr j,false) x) = outgoing x := by
  refine ⟨?_,?_,?_⟩
  · funext ⟨i,b⟩
    simp [earlier,toggle]
  · funext k
    simp [incoming,toggle,Function.update_apply]
  · funext k
    simp [outgoing,toggle]

theorem changeOutgoing (j : J) :
    earlier (toggle (.inr j,true) x) = earlier x ∧
    incoming (toggle (.inr j,true) x) = incoming x ∧
    outgoing (toggle (.inr j,true) x) = toggle j (outgoing x) := by
  refine ⟨?_,?_,?_⟩
  · funext ⟨i,b⟩
    simp [earlier,toggle]
  · funext k
    simp [incoming,toggle]
  · funext k
    by_cases h : k = j
    · subst k; simp [outgoing]
    · simp [outgoing,toggle,h]

end
end Positive.SaddlePath
