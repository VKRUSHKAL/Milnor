import Positive.Windows
import Mathlib.Tactic.FinCases

/-!
# Arrows at a crossing

Rays are numbered counterclockwise. We store the end label seen from
above the page, so the label of the oriented smoothing at a positive
crossing is true. At the lower boundary of a layer its label is s, at
the upper boundary it is !t. In Canon's planar smoothing convention
the state corresponding to our s is !s.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive

abbrev Turn := ZMod 4
abbrev Rays := Paint Turn

/-- With first ray over precisely when o, the pairing at stored label s
is 01,23 if o differs from s, and 03,12 otherwise. -/
def joins (o s : Bool) (a b c d : Bit) : Prop :=
  if o = s then a+d = 1 ∧ b+c = 1 else a+b = 1 ∧ c+d = 1

instance (o s : Bool) (a b c d : Bit) : Decidable (joins o s a b c d) := by
  unfold joins
  split <;> infer_instance

def smooths (o s : Bool) (x : Rays) : Prop := joins o s (x 0) (x 1) (x 2) (x 3)

def straight (x : Rays) : Prop := x 0 + x 2 = 1 ∧ x 1 + x 3 = 1

def loose (x : Rays) : Bool :=
  decide (x 0 + x 1 = 1 ∧ x 2 = x 0 ∧ x 3 = x 1)

def chosen (o : Bool) (x : Rays) : Bool := if x 0 = x 1 then o else !o

theorem loose_iff (o : Bool) (x : Rays) :
    loose x = true ↔ smooths o false x ∧ smooths o true x := by
  have h : ∀ (a b c d : Bit) (o : Bool),
      (a+b = 1 ∧ c=a ∧ d=b) ↔ joins o false a b c d ∧ joins o true a b c d := by decide
  simp only [loose,decide_eq_true_eq,smooths,h _ _ _ _ o]

theorem smooths_loose (o s : Bool) {x : Rays} (h : loose x = true) : smooths o s x := by
  cases s
  · exact ((loose_iff o x).mp h).1
  · exact ((loose_iff o x).mp h).2

theorem tight_iff (o s : Bool) (x : Rays) :
    smooths o s x ∧ loose x = false ↔ straight x ∧ chosen o x = s := by
  have h : ∀ (a b c d : Bit) (o s : Bool),
      (joins o s a b c d ∧ ¬(a+b = 1 ∧ c=a ∧ d=b)) ↔
      (a+c = 1 ∧ b+d = 1) ∧ (if a=b then o else !o) = s := by decide
  simp only [loose,decide_eq_false_iff_not,smooths,straight,chosen,h]

theorem straight.smooth {x : Rays} (h : straight x) (o : Bool) : smooths o (chosen o x) x :=
  ((tight_iff _ _ _).mpr ⟨h,rfl⟩).1

theorem straight.fixed {x : Rays} (h : straight x) : loose x = false :=
  ((tight_iff true _ _).mpr ⟨h,rfl⟩).2

theorem add_three {a b c d e f : Bit} (h : a+b = 1) (j : c+d = 1) (k : e+f = 1) :
    a+c+e + (b+d+f) = 1 := by
  rw [add_add_add_comm,add_add_add_comm a c b d,h,j,k,bit_twice,zero_add]

theorem smooths_family (o s : Bool) : Family (smooths o s) := by
  intro u v w h j k
  simp only [smooths,joins,Pi.add_apply] at *
  by_cases he : o = s
  · simp only [if_pos he] at h j k ⊢
    exact ⟨add_three h.1 j.1 k.1,add_three h.2 j.2 k.2⟩
  · simp only [if_neg he] at h j k ⊢
    exact ⟨add_three h.1 j.1 k.1,add_three h.2 j.2 k.2⟩

theorem two_differences {a b c d : Bit} (h : a+b = 1) (j : c+d = 1) : a+c = b+d := by
  revert a b c d
  decide

theorem bit_add_zero {a b : Bit} : a+b = 0 ↔ a = b := by
  revert a b; decide

theorem bit_neq {a b : Bit} : a+b = 1 ↔ a ≠ b := by
  revert a b; decide

theorem bit_not (a : Bool) : bit (!a) = bit a + 1 := by
  cases a <;> decide

theorem bit_eq_iff (a b : Bool) : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem sum_turn {M : Type} [AddCommMonoid M] (f : Turn → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [show (univ : Finset Turn) = {0,1,2,3} by decide]
  simp [show (0 : Turn) ≠ 1 by decide,show (0 : Turn) ≠ 2 by decide,
    show (0 : Turn) ≠ 3 by decide,show (1 : Turn) ≠ 2 by decide,
    show (1 : Turn) ≠ 3 by decide,show (2 : Turn) ≠ 3 by decide,add_assoc]

theorem smooths_even {o s : Bool} {x y z : Rays}
    (hx : smooths o s x) (hy : smooths o s y) (hz : smooths o s z) :
    meet (x+z) (y+z) = 0 := by
  rw [meet,sum_turn]
  simp only [smooths,joins,Pi.add_apply] at *
  by_cases he : o = s
  · simp only [if_pos he] at hx hy hz
    rw [two_differences hx.1 hz.1,two_differences hy.1 hz.1,
      two_differences hx.2 hz.2,two_differences hy.2 hz.2,bit_cancel,bit_twice]
  · simp only [if_neg he] at hx hy hz
    rw [two_differences hx.1 hz.1,two_differences hy.1 hz.1,
      two_differences hx.2 hz.2,two_differences hy.2 hz.2,bit_twice,zero_add,bit_twice]

variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

/-- Crossings in any part of a diagram, with possible extra constraints
on the arcs independent of the labels. -/
def piece (o : J → Bool) (r : Paint A → J → Rays) (h : AffineSigns r)
    (p : Paint A → Prop) (hp : Family p) : Page where
  C := J
  A := A
  fits s u := p u ∧ ∀ i, smooths (o i) (s i) (r u i)
  free u i := loose (r u i)
  family s := by
    intro u v w hu hv hw
    refine ⟨hp hu.1 hv.1 hw.1,fun i => ?_⟩
    rw [h]
    exact smooths_family _ _ (hu.2 i) (hv.2 i) (hw.2 i)

theorem piece_stable (o : J → Bool) (r : Paint A → J → Rays) (h : AffineSigns r)
    (p : Paint A → Prop) (hp : Family p) : (piece o r h p hp).Stable := by
  intro (u : Paint A) (i : J) hi (s : Labels J)
  change (p u ∧ ∀ j : J, smooths (o j) (toggle i s j) (r u j)) ↔
    p u ∧ ∀ j, smooths (o j) (s j) (r u j)
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  by_cases he : j = i
  · subst j
    exact iff_of_true (smooths_loose _ _ hi) (smooths_loose _ _ hi)
  rw [toggle_off he]

end Positive
