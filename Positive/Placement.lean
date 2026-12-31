import Positive.Events
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.PresentsAddLoop
import Canon.Lemmas.Diagram.ComponentEquiv

/-!
# Reading the numbered diagram of a plane curve

The component of every dart must be numbered by the curve containing
that dart. For curves without crossings a bijective numbering suffices.
The additional loop at an extremum gets the number of that curve.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD

namespace Positive
namespace Frame
variable {n : ℕ} {X : Frame n} {D : PlaneDiagram n}

def Placed (X : Frame n) (D : PlaneDiagram n) : Prop :=
  ∃ (comp : X.code.Dart → Fin n) (par : X.code.Dart → ℝ),
    X.code.IsMarking X.orient D comp par ∧ ∀ d, X.number (X.code.componentOf d) = comp d

theorem Placed.presents (h : X.Placed D) : X.code.Presents X.orient D := by
  obtain ⟨comp,par,hm,-⟩ := h
  exact ⟨comp,par,hm⟩

theorem Placed.add {D' : PlaneDiagram (n+1)} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {j : Fin (n+1)} (hX : X.Placed D) (h : D.IsBirthIn D' j x r) :
    (Birth.withCircle X j).Placed D' := by
  obtain ⟨comp,par,hm,hn⟩ := hX
  obtain ⟨h₁,h₂,inside,outside,emb⟩ := h
  have disjoint (i s t) : D' j s ≠ D i t := fun eq =>
    outside i t (Metric.ball_subset_closedBall (eq ▸ inside s))
  refine ⟨fun d => j.succAbove (comp d),par,
    hm.addLoop_succAbove (o' := (Birth.withCircle X j).orient) rfl j h₁ h₂ disjoint emb,?_⟩
  intro d
  exact (Birth.same X j (X.code.componentOf d)).trans (congrArg j.succAbove (hn d))

end Frame
end Positive
