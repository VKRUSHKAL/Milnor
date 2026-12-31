import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Knot.SeifertExistence
import Correspondence.SignedInputs

/-!
A check on the hypotheses, independent of the genus proof.
Produce a filling and a positive diagram for which the numerical
lower bound is strictly positive. No assertion
about the genus of this witness is used in deriving the bound.
-/

set_option autoImplicit false
open scoped Manifold
open Diagram

theorem joint_hypotheses_are_satisfiable :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ)
      (D : Diagram.PD) (o : D.Orientation),
      Knot.IsSliceSurface K S g ∧ D.IsDiagramOfSphere o K ∧ D.IsPositive o ∧
      D.numCrossings = 3 ∧ D.numCircles (fun _ => false) = 2 := by
  have h : Int.gcd (3 : ℤ) (2 : ℤ) = 1 := by decide
  obtain ⟨D,o,hD,_,_,hpos,hc,hr⟩ :=
    Knot.exists_isDiagramOfSphere_torusKnot_isPositive (p := 3) (q := 2) (by decide) (by decide) h
  obtain ⟨S,g,hF⟩ := Knot.exists_isSliceSurface (Knot.torusKnot 3 2 h)
  exact ⟨_,S,g,D,o,hF,hD,hpos,hc,hr⟩

#print axioms joint_hypotheses_are_satisfiable

open Specification

/-- In the alternative language of the statement alone the lower-bound
expression really takes a strictly positive value. The genus is not
prescribed, and no genus inequality is used here. -/
theorem coordinate_witness :
    ∃ (F : Set E4) (g : ℕ) (γ : ℝ → E3),
      Embedded F ∧ Genus F g ∧ RegularProjection γ ∧ Boundary F γ ∧
      Specification.writhe γ = 3 ∧ Nat.card (Circles (plane γ)) = 2 := by
  obtain ⟨K,F,g,D,o,f,d,pos,c,r⟩ := joint_hypotheses_are_satisfiable
  have hw : D.writhe o = 3 := by
    unfold PD.IsPositive at pos
    simp [PD.writhe,pos,PD.Crossing,c]
  have hs : SignCheck.signState o = (fun _ => false) :=
    (SignCheck.oriented_iff o pos _).mp ((SignCheck.signed_iff o _).mpr rfl)
  rw [← hs] at r
  obtain ⟨embed,type,γ,regular,b,w,r'⟩ := SignedInputs.inputs_iff.mpr ⟨K,f,D,o,d,hw,r⟩
  exact ⟨F,g,γ,embed,type,regular,b,w,r'⟩

#print axioms coordinate_witness
