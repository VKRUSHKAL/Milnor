import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Counting face orientations

We work over a two-element set, using only its addition and parity. An
integer k is a lower bound on a ratio of two cardinalities if the ratio
is at least 2^k. Clearing denominators lets us use natural numbers even
when the Euler characteristic is negative.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Positive

abbrev Bit := ZMod 2
abbrev Paint (A : Type) := A → Bit

@[simp] theorem bit_twice (x : Bit) : x + x = 0 := by
  revert x
  decide

@[simp] theorem bit_cancel (x y : Bit) : x + y + y = x := by
  rw [add_assoc, bit_twice, add_zero]

theorem bit_alt (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide

@[simp] theorem bit_zero_ne_one : (0 : Bit) ≠ 1 := by decide
@[simp] theorem bit_one_ne_zero : (1 : Bit) ≠ 0 := by decide

def bit (b : Bool) : Bit := if b then 1 else 0
def flag (p : Prop) : Bit := if p then 1 else 0
@[simp] theorem flag_one {p : Prop} : flag p = 1 ↔ p := by simp [flag]
@[simp] theorem flag_zero {p : Prop} : flag p = 0 ↔ ¬p := by simp [flag]
theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [flag, h]
theorem flag_of {p : Prop} (hp : p) : flag p = 1 := flag_one.mpr hp
theorem flag_of_not {p : Prop} (hp : ¬p) : flag p = 0 := flag_zero.mpr hp

/-- Cardinality of a locus of choices. -/
def number {A : Type} [Fintype A] (p : A → Prop) : ℕ := Fintype.card {a // p a}

variable {A B : Type} [Fintype A] [Fintype B]

theorem number_pos {p : A → Prop} {x : A} (h : p x) : 0 < number p :=
  Fintype.card_pos_iff.mpr ⟨⟨x,h⟩⟩

theorem number_le {p q : A → Prop} (h : ∀ x, p x → q x) : number p ≤ number q :=
  Fintype.card_le_of_injective (fun x : {a // p a} => (⟨x.val,h x.val x.property⟩ : {a // q a}))
    (fun _ _ e => Subtype.ext (congrArg (fun z : {a // q a} => z.val) e))

theorem number_eq {p : A → Prop} {q : B → Prop} (e : A ≃ B) (h : ∀ x, p x ↔ q (e x)) :
    number p = number q := Fintype.card_congr (e.subtypeEquiv h)

theorem number_full (p : A → Prop) (h : ∀ x, p x) : number p = Fintype.card A :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv h)

theorem number_equiv {p : A → Prop} {q : B → Prop} (e : Subtype p ≃ Subtype q) :
    number p = number q := Fintype.card_congr e

theorem number_inj {p : A → Prop} {q : B → Prop} (f : Subtype p → Subtype q)
    (hf : Function.Injective f) : number p ≤ number q :=
  Fintype.card_le_of_injective f hf

theorem number_prod_equiv {C : Type} [Fintype C] {r : C → Prop} {p : A → Prop} {q : B → Prop}
    (e : Subtype r ≃ (Subtype p × Subtype q)) : number r = number p * number q :=
  (Fintype.card_congr e).trans (Fintype.card_prod _ _)

theorem number_prod (p : A → Prop) (q : B → Prop) :
    number (fun z : A × B => p z.1 ∧ q z.2) = number p * number q := by
  let e : {z : A × B // p z.1 ∧ q z.2} ≃ ({x // p x} × {y // q y}) :=
    ⟨fun z => (⟨_,z.property.1⟩,⟨_,z.property.2⟩),
     fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  exact number_prod_equiv e

/-- Write an inequality involving powers of two with no division. -/
def Cost (k : ℤ) (x y : ℕ) : Prop :=
  ∃ a b : ℕ, k = (a : ℤ) - b ∧ 2^a * x ≤ 2^b * y

namespace Cost
variable {k l : ℤ} {x y z t : ℕ}

theorem zero (h : x ≤ y) : Cost 0 x y := ⟨0,0,by decide,by simpa⟩
theorem one (h : 2*x ≤ y) : Cost 1 x y := ⟨1,0,by decide,by simpa⟩
theorem neg (h : x ≤ 2*y) : Cost (-1) x y := ⟨0,1,by decide,by simpa⟩

theorem mul (h : Cost k x y) (g : Cost l z t) : Cost (k + l) (x*z) (y*t) := by
  obtain ⟨a,b,e,p⟩ := h
  obtain ⟨c,d,f,q⟩ := g
  refine ⟨a+c,b+d,by omega,?_⟩
  rw [Nat.pow_add, Nat.pow_add, mul_mul_mul_comm, mul_mul_mul_comm (2^b)]
  exact Nat.mul_le_mul p q

theorem scale (h : Cost k x y) (m : ℕ) : Cost k (x*m) (y*m) :=
  (add_zero k) ▸ h.mul (Cost.zero (le_refl m))

theorem larger (h : Cost k x y) (h' : y ≤ z) : Cost k x z := by
  obtain ⟨a,b,e,p⟩ := h
  exact ⟨a,b,e,p.trans (Nat.mul_le_mul_left _ h')⟩

theorem cancel (m : ℕ) (hm : 0 < m) (h : Cost k (x*m) (y*m)) : Cost k x y := by
  obtain ⟨a,b,e,p⟩ := h
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at p
  exact ⟨a,b,e,Nat.le_of_mul_le_mul_right p hm⟩

/-- Glue two pieces along n choices of boundary orientation. -/
theorem glue {n a b c d : ℕ} (hn : 0 < n) (h : Cost k n (a*a))
    (g : Cost l (n*b) (c*c)) (bound : a*c ≤ d*n) : Cost (k+l) b (d*d) := by
  apply cancel (n*n) (Nat.mul_pos hn hn)
  have hh := (h.mul g).larger (z := (d*n)*(d*n)) (by
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul bound bound)
  rw [show n*(n*b) = b*(n*n) by ac_rfl, mul_mul_mul_comm d n d n] at hh
  exact hh

theorem finish {r : ℕ} (h : Cost k (2^r) (x*x)) (hx : x ≤ 2^r) : k ≤ r := by
  have h' := h.larger (Nat.mul_le_mul hx hx)
  obtain ⟨a,b,e,hp⟩ := h'
  rw [← Nat.mul_assoc] at hp
  have hle := Nat.le_of_mul_le_mul_right hp (Nat.pow_pos (show 0 < 2 by decide))
  rw [← Nat.pow_add] at hle
  have ha : a ≤ b + r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  omega

end Cost

end Positive
