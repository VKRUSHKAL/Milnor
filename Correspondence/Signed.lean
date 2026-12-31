import Correspondence.Proper

/-!
# The signed statement in coordinates

The imports of this file are confined to Mathlib and the two definition
files Specification and Proper. In particular there are no movie objects,
planar codes, lemmas about knot diagrams or genus inequalities in its inputs.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace Specification

/-- The oriented area of the two projected velocity vectors, in order. -/
def area (γ : ℝ → E3) (s t : ℝ) : ℝ :=
  let a := deriv (plane γ) s
  let b := deriv (plane γ) t
  a 0 * b 1 - a 1 * b 0

/-- The projection is a regular immersion with only transverse double values.
The curve in space is embedded modulo its period. No sign is prescribed. -/
def RegularProjection (γ : ℝ → E3) : Prop :=
  ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
  (∀ s t, γ s = γ t → same s t) ∧
  (∀ t, deriv (plane γ) t ≠ 0) ∧
  (∀ s t u, plane γ s = plane γ t → plane γ t = plane γ u →
    same s t ∨ same t u ∨ same s u) ∧
  (∀ s t, plane γ s = plane γ t → ¬ same s t → area γ s t ≠ 0)

/-- Count points of the plane, with the higher branch first. For a regular
projection the determinant is nonzero at every crossing. -/
def crossingSet (γ : ℝ → E3) (ε : ℤ) : Set E2 :=
  {p | ∃ s t, plane γ s = p ∧ plane γ t = p ∧ ¬ same s t ∧ γ t 2 < γ s 2 ∧
    (if 0 < area γ s t then (1 : ℤ) else -1) = ε}

def writhe (γ : ℝ → E3) : ℤ :=
  ((crossingSet γ 1).ncard : ℤ) - ((crossingSet γ (-1)).ncard : ℤ)

/-- The two counts are finite. The crossingless circle is included in Circles.
The subtraction takes place in the integers. -/
def Conclusion (γ : ℝ → E3) (g : ℕ) : Prop :=
  (crossings (plane γ)).Finite ∧ Finite (Circles (plane γ)) ∧
    writhe γ - (Nat.card (Circles (plane γ)) : ℤ) + 1 ≤ 2 * (g : ℤ)

/-- Equation (1.1) with any regular diagram fixed before the filling. -/
def SignedBound : Prop :=
  ∀ (γ : ℝ → E3), RegularProjection γ →
    ∀ (F : Set E4) (g : ℕ), Embedded F → Genus F g → Boundary F γ → Conclusion γ g

/-- Also allow the filling to be tangent to the sphere at the boundary. -/
def ProperSignedBound : Prop :=
  ∀ (γ : ℝ → E3), RegularProjection γ →
    ∀ (F : Set E4) (g : ℕ), Proper F → Genus F g → Boundary F γ → Conclusion γ g

end Specification
