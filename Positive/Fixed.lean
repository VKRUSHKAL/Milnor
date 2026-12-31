import Positive.ResolvedEuler

/-!
# The reference orientations

The natural number here counts extensions following the original
uncut strands. It will give the unique reference orientation.
It does not select the final state.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive

/-- The reference, integer-valued indicator. -/
def mark (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem mark_true {p : Prop} (hp : p) : mark p = 1 := if_pos hp
theorem mark_false {p : Prop} (hp : ¬p) : mark p = 0 := if_neg hp
theorem mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases h : p <;> simp [mark,h]
namespace Resolution
variable {X Y : Page} {R : Resolution X} {k δ : ℤ}

/-- Pairs for which orientations pass through all the *original* strands. -/
def reference (R : Resolution X) (s : X.State) (u : X.Signs)
    (x : R.Inside × R.L) : Prop :=
  R.through x.1 ∧ R.accepts x.2 s (x.1,u)

def count (R : Resolution X) (s : X.State) (u : X.Signs) : ℕ :=
  ∑ x, mark (R.reference s u x)

theorem count_eq (R : Resolution X) (s : X.State) (u : X.Signs) :
    R.count s u = number (R.reference s u) := by
  rw [count,number,Fintype.card_subtype,Finset.card_filter]
  rfl

theorem disk_count (S : ∀ s, Sewing (X.fits s)) {s : X.State} {u : X.Signs} (hu : X.fits s u) :
    (disk X S).count s u = 1 := by
  change (∑ _ : Paint Empty × Unit, mark (True ∧ X.fits s u)) = _
  simp [mark,hu]

theorem count_attach (R : Resolution X) (P : Layer X Y δ) (t : Y.State) (v : Y.Signs) :
    (R.attach P).count t v =
      ∑ u, ∑ s, R.count s u * mark (X.clear u ∧ P.rel s t (u,v)) := by
  let e : (R.attach P).Inside × (R.attach P).L ≃
      (X.Signs × X.State) × (R.Inside × R.L) :=
    ((Equiv.sumArrowEquivProdArrow R.A X.A Bit).prodCongr (Equiv.refl (R.L × X.State))).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodComm _ _))
  let f := fun p : X.Signs × X.State => fun a : R.Inside × R.L =>
    mark (R.reference p.2 p.1 a) * mark (X.clear p.1 ∧ P.rel p.2 t (p.1,v))
  have h : (R.attach P).count t v = ∑ w : (X.Signs × X.State) × (R.Inside × R.L), f w.1 w.2 := by
    apply Fintype.sum_equiv e
    rintro ⟨a,z,s⟩
    unfold f
    rw [← mark_and]
    apply congrArg mark
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  rw [h,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [f,count,sum_mul]

end Resolution
end Positive
