import Positive.Layers

/-!
# States of the entire cut surface

A state retains the smoothing choices on *every* intermediate level.
A face assignment likewise retains the reversal bit on every arc at
each cut. The incidence tests within a layer impose equality whenever
two of those arcs belong to the same unsmoothed face.

The starting disk has neither interior labels nor interior arcs.
Attaching a layer makes the last page of the old surface an interior
cut. Each such crossing will have two separately accessible ends.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Positive

structure Resolution (X : Page) where
  L : Type
  A : Type
  [fl : Fintype L]
  [fa : Fintype A]
  [da : DecidableEq A]
  accepts : L → X.State → Paint A × X.Signs → Prop
  events : List Attachment
  sewing : ∀ z s, Sewing (asOne (accepts z s))
  through : Paint A → Prop

attribute [instance] Resolution.fl Resolution.fa Resolution.da

namespace Resolution
variable {X Y : Page} {δ k : ℤ}

abbrev Inside (R : Resolution X) := Paint R.A
abbrev Assignment (R : Resolution X) := R.Inside × X.Signs

abbrev Vertex (R : Resolution X) := R.A ⊕ X.A

def disk (X : Page) (S : ∀ s, Sewing (X.fits s)) : Resolution X where
  L := Unit
  A := Empty
  accepts _ s p := X.fits s p.2
  events := []
  sewing _ s := (S s).pull Sum.inr
  through _ := True

def attach (R : Resolution X) (P : Layer X Y δ) : Resolution Y where
  L := R.L × X.State
  A := R.A ⊕ X.A
  accepts z t a :=
    R.accepts z.1 z.2 (a.1 ∘ Sum.inl,a.1 ∘ Sum.inr) ∧
    P.rel z.2 t (a.1 ∘ Sum.inr,a.2)
  events := P.attachment :: R.events
  sewing z t := ((R.sewing z.1 z.2).pull Sum.inl).both
    ((P.sewing z.2 t).pull (Sum.map Sum.inr id))
  through a := R.through (a ∘ Sum.inl) ∧ X.clear (a ∘ Sum.inr)

/-- Generation from the starting disk by appending pieces of the movie.
The integer records the Euler characteristic after resolution. -/
inductive Built : {X : Page} → Resolution X → ℤ → Prop
  | start (X : Page) [IsEmpty X.C] (S : ∀ s, Sewing (X.fits s))
      (h : ∀ s, number (X.fits s) = 2) :
      Built (disk X S) 1
  | step {X Y : Page} {R : Resolution X} {k δ : ℤ} (h : Built R k) (P : Layer X Y δ) :
      Built (R.attach P) (k+δ)

variable (R : Resolution X)

/-- Start with a disk. Each elementary level contributes the Euler
characteristic of its planar filling less the number of exterior
intervals. The list depends on the movie alone, so this number is
common to every smoothing state. -/
def chi : ℤ := 1 + (R.events.map Attachment.change).sum

theorem Built.characteristic {T : Resolution X} (h : T.Built k) : T.chi = k := by
  induction h with
  | start => simp [chi,disk]
  | step _ P ih =>
    simp only [chi,attach,List.map_cons,List.sum_cons,P.contribution]
    unfold chi at ih
    omega

end Resolution
end Positive
