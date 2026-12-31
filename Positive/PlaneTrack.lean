import Positive.Placement
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PresentsTriangle

/-!
# Plane isotopy and Reidemeister moves on frames

The marking arguments here are adapted from Quantum topology in Lean,
Canon/Lemmas/Diagram/PlaneCodeChain.lean, copyright 2026 Anthropic PBC,
Apache-2.0. We work directly with a bijection to the numbered components,
using only the geometric move witnesses. See the distribution notice.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD

namespace Positive
namespace Frame
variable {n : ℕ} {X Y : Frame n} {D D' : PlaneDiagram n}

theorem place (D : PlaneDiagram n) : ∃ X : Frame n, X.Placed D := by
  obtain ⟨P,o,comp,par,hm⟩ := PD.exists_presents D
  obtain ⟨e,he⟩ := hm.exists_componentEquiv
  exact ⟨⟨P,o,e⟩,comp,par,hm,he⟩

theorem Placed.iso (hX : X.Placed D) (hY : Y.Placed D') (h : D.NumberedIsotopic D') :
    IsoTracking X.tagged Y.tagged := by
  obtain ⟨_,_,a,ea⟩ := hX
  obtain ⟨_,_,b,eb⟩ := hY
  obtain ⟨_,a'⟩ := a.of_numberedIsotopic h
  obtain ⟨l,e,r,u,v,w,f⟩ := a'.exists_relabelling_sameParam b
  refine ⟨l,e,r,u,v,fun c i => Prod.ext (w c i) ?_⟩
  exact (eb _).trans ((f c i).1.symm.trans (ea _).symm)

theorem Placed.move (hX : X.Placed D) (hY : Y.Placed D') {τ} (h : D.IsForwardMove τ D') :
    IsTrackedMove τ X.tagged Y.tagged := by
  obtain ⟨_,_,m,em⟩ := hX
  obtain ⟨_,_,p,ep⟩ := hY
  rcases τ with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩
  · obtain ⟨_,_,_,_,_,_,_,k,a,b⟩ := h
    obtain ⟨d,u,v,w,f,r,er,dire,s⟩ := k.exists_curl_of_isMarking m p a b
    refine ⟨d,u,v,w,f,r,er,fun c i => Prod.ext (dire c i) ?_⟩
    exact (ep _).trans ((s c i).1.symm.trans (em _).symm)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,k,a,b⟩ := h
    obtain ⟨x,y,d₁,d₂,d₃,d₄,d₅,d₆,d₇,f,r,er,dire,s⟩ :=
      k.exists_bigon_of_isMarking m p a b
    refine ⟨x,y,d₁,d₂,d₃,d₄,d₅,d₆,d₇,f,r,er,fun c i => Prod.ext (dire c i) ?_⟩
    exact (ep _).trans ((s c i).1.symm.trans (em _).symm)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,a,b,c⟩ := h
    obtain ⟨x,y,z,d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉,d₁₀,d₁₁,l,e,r,u,v,dire,s⟩ :=
      k.exists_triangle_of_isMarking m p a b c
    refine ⟨x,y,z,d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,d₉,d₁₀,d₁₁,l,e,r,u,v,
      fun j i => Prod.ext (dire j i) ?_⟩
    exact (ep _).trans ((s j i).trans (em _).symm)

theorem Placed.step (hX : X.Placed D) (hY : Y.Placed D')
    (h : D.NumberedIsotopic D' ∨ ∃ τ, D.IsOrientedMove τ D') :
    IsTrackedStep X.tagged Y.tagged := by
  have r : Set.range X.number = Set.range Y.number :=
    X.number.surjective.range_eq.trans Y.number.surjective.range_eq.symm
  refine ⟨hX.presents.isPlanar,hY.presents.isPlanar,r,?_⟩
  rcases h with a|⟨τ,a|a⟩
  · exact Or.inl (hX.iso hY a)
  · exact Or.inr ⟨τ,Or.inl (hX.move hY a)⟩
  · exact Or.inr ⟨τ,Or.inr (hY.move hX a)⟩

theorem Placed.chain (hX : X.Placed D) (hY : Y.Placed D')
    (h : D.NumberedEquivalentWithin Set.univ D') :
    TrackedChain X.tagged Y.tagged := by
  induction h generalizing X Y with
  | rel A B e =>
    exact (hX.step hY (e.imp_right fun ⟨τ,_,h⟩ => ⟨τ,h⟩)).trackedChain
  | refl A =>
    exact (hX.step hY (.inl (PlaneDiagram.NumberedIsotopic.refl _))).trackedChain
  | symm _ _ _ ih => exact (ih hY hX).symm
  | trans _ A _ _ _ ih ih' =>
    obtain ⟨Z,hZ⟩ := place A
    exact (ih hX hZ).trans (ih' hZ hY)

end Frame
end Positive
