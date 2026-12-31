import Correspondence.Specification

/-!
# A smooth surface with boundary, allowing tangency to the sphere

In this version only the surface and its own boundary are straightened.
There is no condition on the image of the four-ball in these coordinates.
All definitions use Mathlib alone.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Metric Set

namespace Specification

/-- Ordinary ambient coordinates on an embedded surface with boundary.
The edge of the half-plane is precisely the part on the unit sphere.
At an interior point the coordinate neighborhood can miss the edge. -/
def SurfaceChart (F : Set E4) (φ : OpenPartialHomeomorph E4 E4) : Prop :=
  ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
  (∀ q ∈ φ.source, q ∈ F ↔ 0 ≤ φ q 0 ∧ φ q 2 = 0 ∧ φ q 3 = 0) ∧
  (∀ q ∈ φ.source, q ∈ F → (‖q‖ = 1 ↔ φ q 0 = 0))

/-- A smooth embedded surface in the ball with boundary on the sphere.
There is no transversality requirement. -/
def Proper (F : Set E4) : Prop :=
  (∀ p ∈ F, ‖p‖ ≤ 1) ∧ ∀ p ∈ F, ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ SurfaceChart F φ

/-- The same genus inequality under the boundary convention allowing tangency. -/
def ProperGenusBound : Prop :=
  ∀ (F : Set E4) (g : ℕ) (γ : ℝ → E3),
    Proper F → Genus F g → Positive γ → Boundary F γ →
    (crossings (plane γ)).Finite ∧ Finite (Circles (plane γ)) ∧
    ((crossings (plane γ)).ncard : ℤ) - (Nat.card (Circles (plane γ)) : ℤ) + 1 ≤ 2 * (g : ℤ)

end Specification
