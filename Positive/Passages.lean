import Positive.ArcMap

/-!
# Tracking directions at corresponding crossings

The two diagrams have the same oriented passages through corresponding
crossings up to cyclic rotation. Here no matching of the arcs between
crossings is presumed. This is exactly what happens at a triple point.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
variable {D Q : PD} {o : D.Orientation} {q : Q.Orientation}

def relabel (e : D.Crossing ≃ Q.Crossing) (r : D.Crossing → Turn) : D.Dart ≃ Q.Dart where
  toFun d := (e d.1,d.2+r d.1)
  invFun d := (e.symm d.1,d.2-r (e.symm d.1))
  left_inv d := by simp
  right_inv d := by simp

theorem relabel_shift (e : D.Crossing ≃ Q.Crossing) (r : D.Crossing → Turn)
    (d : D.Dart) (i : Turn) :
    ((relabel e r d).1,(relabel e r d).2+i) = relabel e r (d.1,d.2+i) := by
  simp [relabel,add_right_comm]

structure Passages (o : D.Orientation) (q : Q.Orientation) where
  cross : D.Crossing ≃ Q.Crossing
  spin : D.Crossing → Turn
  comp : D.Component ≃ Q.Component
  dir : ∀ d, q.out (relabel cross spin d) = o.out d
  over : ∀ d, Q.isOver (relabel cross spin d) = D.isOver d
  track : ∀ d, comp (D.componentOf d) = Q.componentOf (relabel cross spin d)

namespace Passages
variable (P : Passages o q)

abbrev dart := relabel P.cross P.spin

theorem original (d : D.Dart) (b : Color Q) :
    arrow q (color b) (P.dart d) = arrow o (color (b ∘ P.comp)) d := by
  simp only [arrow,dart,color,P.dir,owner_edge,Function.comp_apply,P.track]

theorem view_original (d : D.Dart) (b : Color Q) :
    rays q (color b) (P.dart d) = rays o (color (b ∘ P.comp)) d := by
  funext i
  rw [rays,rays,relabel_shift,P.original]

theorem label (c : D.Crossing) (b : Color Q) :
    oriented q b (P.cross c) = oriented o (b ∘ P.comp) c := by
  have h := oriented_rays q b (P.dart (c,0))
  rw [P.view_original,P.over,rays_base] at h
  exact h.symm

include P in
theorem writhe : Q.writhe q = D.writhe o := by
  symm
  apply Fintype.sum_equiv P.cross
  intro i
  rw [sign_oriented,sign_oriented,P.label]
  rfl

end Passages
end Positive
