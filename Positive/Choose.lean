import Positive.Recover

/-!
# The boundary estimate

A resolution meeting the boundary on every component satisfies χ ≤ c ≤ r
for c components and r boundary circles. Everything here is before
capping. The Euler estimate concerns just that one resolution.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Positive.Resolution
variable {X : Page} {R : Resolution X} {k : ℤ}

/-- With c connected components before capping and r boundary circles,
the resolved Euler characteristic satisfies χ + r ≤ 2c. -/
theorem Built.euler_components (h : R.Built k) {z : R.L} {s : X.State}
    {w : R.Assignment} (hw : R.accepts z s w) {r : ℕ}
    (hr : number (X.fits s) = 2^r) : R.chi + r ≤ 2 * (R.components z s : ℤ) := by
  rw [h.characteristic]
  have e := h.euler hw
  rw [hr,card_components hw] at e
  obtain ⟨a,b,he,hp⟩ := e
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at hp
  have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

/-- No component is closed, hence at most r components.
Combining this with χ + r ≤ 2c gives χ ≤ c. -/
theorem Reaches.estimate {z : R.L} {s : X.State}
    (hc : R.Reaches z s) (h : R.Built k) {w : R.Assignment}
    (hw : R.accepts z s w) {r : ℕ} (hr : number (X.fits s) = 2^r) :
    R.chi ≤ (R.components z s : ℤ) ∧ R.components z s ≤ r := by
  have le := hc.bound h
  rw [hr,card_components hw] at le
  have few := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  have chi := h.euler_components hw hr
  omega

end Positive.Resolution
