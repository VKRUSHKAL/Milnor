import MarkedEnds
import Correspondence.Statements

/-!
# Applying the marked-end proof

The signs-first state in the comparison agrees with the state obtained
from the incoming boundary of the movie. No crossing sign is restricted
in the first three theorems.
-/

set_option autoImplicit false
open Diagram Specification
open scoped Manifold

namespace MarkedEnds

theorem seifert_eq_signState {P : PD} (o : P.Orientation) :
    seifert o = SignCheck.signState o :=
  (SignCheck.signed_iff o _).mp ((seifert_iff o _).mpr rfl)

/-- This is just a change of notation, independent of the genus estimate. -/
theorem exact_iff :
    (∀ {D : PD} {o : D.Orientation} {K : Knot.Link (𝓡 3) S3 1} {F : Set E4} {g : ℕ},
       Knot.IsSliceSurface K F g → D.IsDiagramOfSphere o K →
       D.writhe o - (D.numCircles (seifert o) : ℤ) + 1 ≤ 2 * (g : ℤ)) ↔
    SignedBound := by
  rw [← SignedInputs.code_iff_signed]
  simp only [SignedInputs.CodeBound, seifert_eq_signState]

/-- The single geometric proof now applies to the curve-based statement. -/
theorem signed_bound : SignedBound := exact_iff.mp (@genus_bound)

theorem proper_signed_bound : ProperSignedBound :=
  SignedInputs.signed_iff_proper.mp signed_bound

/-- Positive specialization of the signed bound. Only the numerical lower
bound is asserted here. -/
theorem positive_bound {D : PD} {o : D.Orientation} {K : Knot.Link (𝓡 3) S3 1}
    {F : Set E4} {g : ℕ}
    (surface : Knot.IsSliceSurface K F g) (diagram : D.IsDiagramOfSphere o K)
    (positive : D.IsPositive o) :
    D.numCrossings + 1 ≤ 2 * g + D.numCircles (fun _ => false) := by
  have h := genus_bound surface diagram
  rw [Positive.writhe_positive positive, seifert, Positive.label_positive positive] at h
  change (D.numCrossings : ℤ) - (D.numCircles (fun _ => false) : ℤ) + 1 ≤ 2 * (g : ℤ) at h
  omega

theorem proper_positive_bound : ProperGenusBound := by
  apply BoundaryPush.equivalent.mpr
  intro F g γ smooth type pos b
  obtain ⟨K,f,P,o,d,s,hc,hr⟩ := Independent.inputs_iff.mp ⟨smooth,type,γ,pos,b,rfl,rfl⟩
  have result := positive_bound f d s
  obtain ⟨f₁,f₂⟩ := CurveCheck.finite pos
  exact ⟨f₁,f₂,by omega⟩

#print axioms exact_iff
#print axioms signed_bound
#print axioms proper_signed_bound
#print axioms positive_bound
#print axioms proper_positive_bound

end MarkedEnds
