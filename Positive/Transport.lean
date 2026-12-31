import Positive.Choose

/-!
# Orientations of the original surface

When arrows run straight through the original crossings, a choice of
bits on the original link components gives the smoothing and all the
arc orientations at a cut. At this stage we count over ℕ. Connectedness
gives exactly one initial orientation. It contributes one to the parity count.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive

/-- Clean assignments are precisely the orientations on the uncut strands. -/
structure Chart (X : Page) (L : Type) where
  label : L → X.State
  sign : L → X.Signs
  inj : Function.Injective sign
  sound : ∀ a, X.clean (label a) (sign a)
  cover : ∀ ⦃s u⦄, X.clean s u → ∃ a, sign a = u ∧ label a = s

variable {X Y : Page} {L M : Type} {k δ : ℤ}

def Chart.Counts (C : Chart X L) (k : ℤ) (v : L → ℕ) : Prop :=
  ∃ R : Resolution X, R.Built k ∧ ∀ a, R.count (C.label a) (C.sign a) = v a

theorem Chart.start (C : Chart X L) [IsEmpty X.C] (S : ∀ s, Sewing (X.fits s))
    (hc : ∀ s, number (X.fits s) = 2) : C.Counts 1 (fun _ => 1) :=
  ⟨Resolution.disk X S,.start X S hc,fun a => Resolution.disk_count S (C.sound a).1⟩

variable [Fintype L]

/-- Only orientations at a clean cut can be part of an assignment
following the original surface everywhere. -/
theorem Layer.clean_pass (P : Layer X Y δ) (C : Chart X L) (R : Resolution X)
    (t : Y.State) (v : Y.Signs) :
    (R.attach P).count t v = ∑ a, R.count (C.label a) (C.sign a) *
      mark (P.rel (C.label a) t (C.sign a,v)) := by
  rw [Resolution.count_attach]
  symm
  apply Fintype.sum_of_injective C.sign C.inj
  · intro u hu
    apply sum_eq_zero
    intro s _
    have hn : ¬(X.clear u ∧ P.rel s t (u,v)) := by
      rintro ⟨a,b⟩
      obtain ⟨l,hl,-⟩ := C.cover ⟨(P.fits b).1,a⟩
      exact hu ⟨l,hl⟩
    rw [mark_false hn,mul_zero]
  · intro a
    symm
    rw [sum_eq_single (C.label a)]
    · rw [mark_and,mark_true (C.sound a).2,one_mul]
    · intro s _ hs
      have hn : ¬(X.clear (C.sign a) ∧ P.rel s t (C.sign a,v)) := by
        rintro ⟨b,c⟩
        obtain ⟨l,hl,rfl⟩ := C.cover ⟨(P.fits c).1,b⟩
        exact hs (congrArg _ (C.inj hl))
      rw [mark_false hn,mul_zero]
    · simp

def propagate (r : L → M → Prop) (f : L → ℕ) : M → ℕ :=
  fun b => ∑ a, f a * mark (r a b)

def Transfer (C : Chart X L) (D : Chart Y M) (δ : ℤ) (r : L → M → Prop) : Prop :=
  ∀ ⦃k f⦄, C.Counts k f → D.Counts (k+δ) (propagate r f)

theorem Layer.transfer (P : Layer X Y δ) (C : Chart X L) (D : Chart Y M)
    (r : L → M → Prop) (ok : ∀ a b,
      P.rel (C.label a) (D.label b) (C.sign a,D.sign b) ↔ r a b) :
    Transfer C D δ r := by
  rintro k f ⟨R,hR,e⟩
  refine ⟨R.attach P,.step hR P,fun b => ?_⟩
  rw [P.clean_pass C]
  simp only [e,ok,propagate]

end Positive
