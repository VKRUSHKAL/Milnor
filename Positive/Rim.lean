import Positive.Rule

/-!
# Beginning or ending a double interval

For a curl or a bigon one side has no crossings inside the disk.
We give one calculation for both directions. The parameter b is the
target of a promotion at the side containing the crossings.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive
namespace Polygon

variable {J : Type} [Fintype J] [DecidableEq J] {σ : Equiv.Perm J} {o : J → Bool}

abbrev closed (σ : Equiv.Perm J) (o : J → Bool) (s : Labels J) (w : Ink J × Ink J) : Prop :=
  (edges σ w.1 ∧ uncut w.1) ∧ (active σ o).fits s w.2 ∧ ends w.1 = ends w.2

structure Rim (σ : Equiv.Perm J) (o : J → Bool) (b : Bool) (δ : ℤ) where
  allowed : Labels J → Prop
  guard : Ink J → Prop
  sewing : Sewing guard
  family : Family guard
  parity : ∀ s x y, closed σ o s (x,y) → guard y →
    changes b ((active σ o).free y) (fun t => flag (allowed t)) s = 0
  patch : Patch
  balance : patch.chi - Fintype.card J = δ
  counts : ∀ s, allowed s → patch.Counts (number (closed σ o s))
    (number (fun w => closed σ o s w ∧ guard w.2))
  clean : ∀ s y, (active σ o).toPage.clean s y → allowed s ∧ guard y

variable {δ : ℤ}

def Rim.enter (R : Rim σ o false δ) : Rule (bare σ) (active σ o) (Fintype.card J) δ where
  ports := card_ports J
  stable₁ := bare_stable σ
  stable₂ := active_stable σ o
  allowed _ t := R.allowed t
  extra u := R.guard u.2
  sewing := R.sewing.pull Sum.inr
  family := fun _ _ _ a b c => R.family a b c
  parity := fun _ t u v h =>
    (change_none true _ _ _).trans (R.parity t u v h.1 h.2).symm
  patch := R.patch
  balance := R.balance
  counts := fun _ t a => R.counts t a
  clean := fun _ t _ y _ hy _ => R.clean t y hy

def Rim.leave (R : Rim σ o true δ) : Rule (active σ o) (bare σ) (Fintype.card J) δ where
  ports := card_ports J
  stable₁ := active_stable σ o
  stable₂ := bare_stable σ
  allowed s _ := R.allowed s
  extra u := R.guard u.1
  sewing := R.sewing.pull Sum.inl
  family := fun _ _ _ a b c => R.family a b c
  parity := fun s _ u v h =>
    (R.parity s v u ⟨h.1.2.1,h.1.1,h.1.2.2.symm⟩ h.2).trans (change_none false _ _ _).symm
  patch := R.patch
  balance := R.balance
  counts := by
    intro s t a
    have he : number (((active σ o).border s).pair ((bare σ).border t)) =
        number (closed σ o s) := number_eq (Equiv.prodComm _ _) (fun w =>
      ⟨fun e => ⟨e.2.1,e.1,e.2.2.symm⟩,fun e => ⟨e.2.1,e.1,e.2.2.symm⟩⟩)
    have hf : number (restricted (active σ o) (bare σ) (fun w => R.guard w.1) s t) =
        number (fun w => closed σ o s w ∧ R.guard w.2) := number_eq (Equiv.prodComm _ _) (fun w =>
      ⟨fun e => ⟨⟨e.1.2.1,e.1.1,e.1.2.2.symm⟩,e.2⟩,
       fun e => ⟨⟨e.1.2.1,e.1.1,e.1.2.2.symm⟩,e.2⟩⟩)
    rw [he,hf]
    exact R.counts s a
  clean := fun s _ y _ hy _ _ => R.clean s y hy

theorem two_bits : Fintype.card (Bit × Bit) = 4 := by
  rw [Fintype.card_prod,ZMod.card]
  
def four (a b c d : Bit) : Rays := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

@[simp] theorem four0 (a b c d : Bit) : four a b c d 0 = a := rfl
@[simp] theorem four1 (a b c d : Bit) : four a b c d 1 = b := rfl
@[simp] theorem four2 (a b c d : Bit) : four a b c d 2 = c := rfl
@[simp] theorem four3 (a b c d : Bit) : four a b c d 3 = d := rfl

end Polygon
end Positive
