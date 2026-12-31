import Positive.Partners
import Positive.Seams
import Positive.Patches

/-!
# Gluing resolved layers

A page records a transverse section of the surface. A label chooses one
of the two smoothings at a crossing. An orientation of a face is recorded
by its reversal bit on the corresponding arc.

For a fixed state a connected piece meeting the boundary has two
choices of reversal if consistent. With r boundary circles the Euler
inequality χ ≤ 2c − r has the counting form
2^χ times the number of circle orientations ≤ the square of the
number of assignments. This is the field euler below.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Positive

structure Page where
  C : Type
  A : Type
  [fc : Fintype C]
  [fa : Fintype A]
  [dc : DecidableEq C]
  [da : DecidableEq A]
  fits : Labels C → Paint A → Prop
  free : Paint A → C → Bool
  family : ∀ s, Family (fits s)

attribute [instance] Page.fc Page.fa Page.dc Page.da

namespace Page
abbrev State (X : Page) := Labels X.C
abbrev Signs (X : Page) := Paint X.A
def clear (X : Page) (u : X.Signs) : Prop := ∀ i, X.free u i = false
def clean (X : Page) (s : X.State) (u : X.Signs) : Prop := X.fits s u ∧ X.clear u
end Page

/-- The incidence relation for a single layer, with a specified integer
contribution (the change of Euler characteristic after resolution).
Each erased local configuration carries a matching of the free
ends whose promotion makes the layer legal. -/
structure Layer (X Y : Page) (δ : ℤ) where
  rel : X.State → Y.State → X.Signs × Y.Signs → Prop
  attachment : Attachment
  contribution : attachment.change = δ
  sewing : ∀ s t, Sewing (asOne (rel s t))
  fits : ∀ ⦃s t z⦄, rel s t z → X.fits s z.1 ∧ Y.fits t z.2
  family : ∀ s t, Family (rel s t)
  exchange : ∀ (s : X.State) (t : Y.State) (u : X.Signs) (v : Y.Signs),
    SaddlePath.Partners (Sum.elim
      (SaddlePath.Offer true (X.free u) s (fun a => rel a t (u,v)))
      (SaddlePath.Offer false (Y.free v) t (fun b => rel s b (u,v))))
  euler : ∀ ⦃s t z⦄, rel s t z →
    Cost δ (number (X.fits s) * number (Y.fits t)) (number (rel s t) * number (rel s t))

end Positive
