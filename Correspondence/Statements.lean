import Correspondence.SignedInputs
import Correspondence.ProperInputs

/-!
# Logical equivalence of the signed statements

No proof of the inequality is imported. The equivalences use only the
comparison of the inputs, finiteness and the boundary perturbation.
-/
set_option autoImplicit false
open Specification Diagram
open scoped Manifold
namespace SignedInputs

def CodeBound : Prop :=
  ∀ {P : PD} {o : P.Orientation} {K : Knot.Link (𝓡 3) S3 1} {F : Set E4} {g : ℕ},
    Knot.IsSliceSurface K F g → P.IsDiagramOfSphere o K →
    P.writhe o - (P.numCircles (SignCheck.signState o) : ℤ) + 1 ≤ 2 * (g : ℤ)

theorem code_iff_signed : CodeBound ↔ SignedBound := by
  constructor
  · intro H γ reg F g smooth type b
    obtain ⟨K,f,P,o,d,hw,hr⟩ := inputs_iff.mp ⟨smooth,type,γ,reg,b,rfl,rfl⟩
    obtain ⟨c,r⟩ := finite reg
    refine ⟨c,r,?_⟩
    rw [← hw,← hr]
    exact H f d
  · intro H P o K F g f d
    obtain ⟨smooth,type,γ,reg,b,hw,hr⟩ := inputs_iff.mpr ⟨K,f,P,o,d,rfl,rfl⟩
    rw [← hw,← hr]
    exact (H γ reg F g smooth type b).2.2

theorem signed_iff_proper : SignedBound ↔ ProperSignedBound := by
  constructor
  · intro H γ reg F g smooth type b
    obtain ⟨S,hS,tS,bS⟩ := BoundaryPush.attainable.mp ⟨F,smooth,type,b⟩
    exact H γ reg S g hS tS bS
  · intro H γ reg F g smooth type b
    exact H γ reg F g (BoundaryPush.proper_of_embedded smooth) type b

#print axioms code_iff_signed
#print axioms signed_iff_proper

end SignedInputs
