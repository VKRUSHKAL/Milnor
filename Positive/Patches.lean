import Positive.Size

/-!
# Planar pieces at singular levels

Cut a small disk out of a regular projection to isolate a single
event. After smoothing, the two local tangles joined along their
common ports give circles on the small sphere. These circles are
filled by separate disks, except at one sign of a branch, where the
two circles are joined by an annulus.

The outside of the event is a product on intervals and circles.
If the sphere meets the intermediate cut in 2n ports, there are n
intervals. The outside product has Euler characteristic n. Gluing it
to the filling identifies 2n intervals, giving a net subtraction of n.
-/

set_option autoImplicit false
noncomputable section
namespace Positive

inductive Patch
  | disks (count : ℕ)
  | annulus

namespace Patch

def rims : Patch → ℕ
  | .disks n => n
  | .annulus => 2

def pieces : Patch → ℕ
  | .disks n => n
  | .annulus => 1

def chi (P : Patch) : ℤ := 2 * (P.pieces : ℤ) - P.rims

@[simp] theorem chi_disks (m : ℕ) : (disks m).chi = m := by
  simp only [chi,pieces,rims]
  omega

@[simp] theorem chi_annulus : annulus.chi = 0 := by decide

/-- The two counts are exact. Each rim has two choices of direction.
After the planar rule there are two choices per piece. -/
structure Counts (P : Patch) (a b : ℕ) : Prop where
  circles : a = 2 ^ P.rims
  grouped : b = 2 ^ P.pieces

theorem disks_count {a m : ℕ} (h : a = 2 ^ m) : (disks m).Counts a a := ⟨h,h⟩

theorem Counts.cost {P : Patch} {a b : ℕ} (h : P.Counts a b) : Cost P.chi a (b*b) := by
  rw [h.circles,h.grouped]
  refine ⟨P.pieces+P.pieces,P.rims,by unfold chi; omega,?_⟩
  rw [Nat.pow_add,Nat.mul_comm]

end Patch

structure Attachment where
  filling : Patch
  intervals : ℕ

def Attachment.change (E : Attachment) : ℤ := E.filling.chi - E.intervals

end Positive
