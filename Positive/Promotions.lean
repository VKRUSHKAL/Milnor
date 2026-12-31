import Positive.Families

/-!
# Inward labels on an elementary piece

The only parity calculation in the exchange argument is local, on one
event disk. A 0-to-1 change on its upper side is a 1-to-0 change in
page coordinates. Global assemblies will carry actual partners.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Positive
variable {I : Type} [DecidableEq I]

abbrev Labels (I : Type) := I → Bool

def toggle (i : I) (s : Labels I) : Labels I := Function.update s i (!(s i))

@[simp] theorem toggle_at (i : I) (s : Labels I) : toggle i s i = !(s i) := by
  simp [toggle]
theorem toggle_off {i j : I} (h : j ≠ i) (s : Labels I) : toggle i s j = s j := by
  simp [toggle, h]
@[simp] theorem toggle_twice (i : I) (s : Labels I) : toggle i (toggle i s) = s := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · rw [toggle_off h, toggle_off h]

theorem toggle_comm (i j : I) (s : Labels I) : toggle i (toggle j s) = toggle j (toggle i s) := by
  by_cases he : i = j
  · rw [he]
  funext k
  by_cases hi : k = i
  · subst k; rw [toggle_at, toggle_off he, toggle_off he, toggle_at]
  by_cases hj : k = j
  · subst k; rw [toggle_off hi, toggle_at, toggle_at, toggle_off hi]
  rw [toggle_off hi, toggle_off hj, toggle_off hj, toggle_off hi]

def change (b : Bool) (q : I → Bool) (i : I) (f : Labels I → Bit) (s : Labels I) : Bit :=
  if q i = true ∧ s i ≠ b then f (toggle i s) else 0

variable [Fintype I]

def changes (b : Bool) (q : I → Bool) (f : Labels I → Bit) (s : Labels I) : Bit :=
  ∑ i, change b q i f s

theorem changes_zero (b : Bool) (q : I → Bool) (f : Labels I → Bit) (s : Labels I)
    (hq : ∀ i, q i = false) : changes b q f s = 0 := by
  simp [changes, change, hq]

end Positive
