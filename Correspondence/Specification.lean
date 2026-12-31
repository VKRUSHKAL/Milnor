import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Constructions

/-!
# The statement for topologists

This file uses only Mathlib. It contains definitions, including the proposition
`GenusBound` at the end. The proof and the comparison with the other formulations
are separate. Coordinates start at zero.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Metric Set

namespace Specification

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := sphere (0 : E4) 1

/-! ## A smooth surface in the closed four-ball, transverse to the sphere -/

/-- Locally two regular equations, with the ball equation independent at the edge. -/
def Embedded (F : Set E4) : Prop :=
  ∀ p ∈ F, ∃ (U : Set E4) (f : E4 → E2), IsOpen U ∧ p ∈ U ∧
    ContDiffOn ℝ ∞ f U ∧ (∀ q ∈ U, q ∈ F ↔ ‖q‖ ≤ 1 ∧ f q = 0) ∧
    Function.Surjective (fderiv ℝ f p) ∧
    (‖p‖ = 1 → Function.Surjective (fderiv ℝ (fun q => (1 - ‖q‖ ^ 2, f q)) p))

/-! ## The topological type, using a double of a planar region -/

def center (g : ℕ) (i : Fin g) : ℝ := -1 + (2 * (i : ℝ) + 1) / g
def radius (g : ℕ) : ℝ := 1 / (3 * (g : ℝ))

/-- Closed unit disk with the interiors of g disjoint round subdisks removed. -/
def region (g : ℕ) : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 ≤ 1 ∧
    ∀ i : Fin g, radius g ^ 2 ≤ (z.re - center g i) ^ 2 + z.im ^ 2}

def rim (g : ℕ) (z : ℂ) : Prop :=
  z.re ^ 2 + z.im ^ 2 = 1 ∨
    ∃ i : Fin g, (z.re - center g i) ^ 2 + z.im ^ 2 = radius g ^ 2

/-- The two copies are identified exactly on all their boundary circles. -/
def glue (g : ℕ) : Setoid (Bool × region g) where
  r x y := x.2 = y.2 ∧ (x.1 = y.1 ∨ rim g x.2)
  iseqv := by
    constructor
    · exact fun _ => ⟨rfl,Or.inl rfl⟩
    · rintro ⟨a,u⟩ ⟨b,v⟩ ⟨h,s⟩
      change u = v at h
      subst v
      exact ⟨rfl,s.imp Eq.symm id⟩
    · rintro ⟨a,u⟩ ⟨b,v⟩ ⟨c,w⟩ ⟨h,s⟩ ⟨k,t⟩
      change u = v at h
      change v = w at k
      subst v
      subst w
      refine ⟨rfl,?_⟩
      rcases s with s|s
      · exact t.imp (fun h => s.trans h) id
      · exact Or.inr s

abbrev Double (g : ℕ) := Quotient (glue g)

/-- Delete one open disk from the double. This imposes no condition on
the position of F in four-space. -/
def Genus (F : Set E4) (g : ℕ) : Prop :=
  ∃ disk : E2 → Double g, Topology.IsOpenEmbedding disk ∧
    Nonempty (F ≃ₜ ↥(disk '' ball 0 1)ᶜ)

/-! ## An ordinary positive diagram of the boundary -/

def same (s t : ℝ) : Prop := ∃ m : ℤ, s - t = m * (2 * Real.pi)

def plane (γ : ℝ → E3) (t : ℝ) : E2 := !₂[γ t 0, γ t 1]

/-- An embedded circle whose projected derivative never vanishes, with no
triple points. At a crossing the upper tangent followed by the lower must
have positive determinant. This also gives transversality of the crossing. -/
def Positive (γ : ℝ → E3) : Prop :=
  ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
  (∀ s t, γ s = γ t → same s t) ∧
  (∀ t, deriv (plane γ) t ≠ 0) ∧
  (∀ s t u, plane γ s = plane γ t → plane γ t = plane γ u →
    same s t ∨ same t u ∨ same s u) ∧
  (∀ s t, plane γ s = plane γ t → γ t 2 < γ s 2 →
    let a := deriv (plane γ) s
    let b := deriv (plane γ) t
    0 < a 0 * b 1 - a 1 * b 0)

/-- Inverse stereographic projection in the given coordinates. -/
def stereo (x : E3) : E4 :=
  (‖x‖ ^ 2 + 1)⁻¹ • !₂[2*x 0, 2*x 1, 2*x 2, ‖x‖ ^ 2 - 1]

/-- A smooth ambient isotopy of the unit sphere takes the boundary onto
the given space curve. Only the boundary is moved in this test. -/
def Boundary (F : Set E4) (γ : ℝ → E3) : Prop :=
  ∃ H : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × S3 => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    H 0 = Diffeomorph.refl (𝓡 3) S3 ∞ ∧
    ∀ x : S3, x.val ∈ F ↔ ∃ t, (H 1 x).val = stereo (γ t)

/-! ## The two counts on the projected curve -/

def crossings (d : ℝ → E2) : Set E2 :=
  {x | ∃ s t, d s = x ∧ d t = x ∧ ¬ same s t}

abbrev Visit (d : ℝ → E2) := {t // d t ∈ crossings d}

/-- Identify periodic lifts. Travel forward to the next crossing and
depart along the other branch, in its forward direction. -/
def follows {d : ℝ → E2} (s t : Visit d) : Prop :=
  same s.val t.val ∨
    ∃ u, s.val < u ∧ (∀ v ∈ Ioo s.val u, d v ∉ crossings d) ∧
      d u = d t.val ∧ ¬ same u t.val

/-- Components of the oriented smoothing. A curve with no crossing
contributes its one circle through the second summand. -/
abbrev Circles (d : ℝ → E2) :=
  Quotient (Relation.EqvGen.setoid (@follows d)) ⊕ {_u : Unit // crossings d = ∅}

/-- The assertion to check. The two counts are finite, and all subtraction
in the lower bound is in the integers. -/
def GenusBound : Prop :=
  ∀ (F : Set E4) (g : ℕ) (γ : ℝ → E3),
    Embedded F → Genus F g → Positive γ → Boundary F γ →
    (crossings (plane γ)).Finite ∧ Finite (Circles (plane γ)) ∧
    ((crossings (plane γ)).ncard : ℤ) - (Nat.card (Circles (plane γ)) : ℤ) + 1 ≤ 2 * (g : ℤ)

end Specification
