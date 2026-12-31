import Positive.EraseRead

/-!
# Transport of arcs under relabelling

For a triple, the correspondence of darts is the relabelling composed
with the exchange on the three strands. The component correspondence
also pairs up the components that have no darts.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive

variable {D Q : PD}

structure ArcMap (D Q : PD) where
  dart : D.Dart ≃ Q.Dart
  comp : D.Component ≃ Q.Component
  edge : ∀ d, Q.edge (dart d) = dart (D.edge d)
  tracked : ∀ d, comp (D.componentOf d) = Q.componentOf (dart d)

namespace ArcMap
variable (P : ArcMap D Q)

def reverse : ArcMap Q D where
  dart := P.dart.symm
  comp := P.comp.symm
  edge := by
    intro d
    apply P.dart.injective
    rw [← P.edge,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  tracked := by
    intro d
    apply P.comp.injective
    rw [P.tracked,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem loops (l : Fin D.loops) : ∃ j, P.comp (D.loopComponent l) = Q.loopComponent j := by
  rcases Q.exists_eq_componentOf_or_loopComponent (P.comp (D.loopComponent l)) with
    ⟨d,hd⟩|e
  · obtain ⟨e,rfl⟩ := P.dart.surjective d
    rw [← P.tracked] at hd
    exact (D.componentOf_ne_loopComponent e l (P.comp.injective hd.symm)).elim
  · exact e

def send : D.Edge → Q.Edge := onEdges (fun d => Q.edgeOf (P.dart d))
  (fun d => by rw [← P.edge,edge_same]) (fun l => ringArc Q (P.loops l).choose)

@[simp] theorem send_edge (d : D.Dart) : P.send (D.edgeOf d) = Q.edgeOf (P.dart d) := rfl

@[simp] theorem send_ring (l : Fin D.loops) :
    P.send (ringArc D l) = ringArc Q (P.loops l).choose := rfl

theorem send_owner (x : D.Edge) : owner Q (P.send x) = P.comp (owner D x) := by
  rcases edge_cases D x with ⟨d,rfl⟩|⟨l,rfl⟩
  · exact (P.tracked d).symm
  · exact (P.loops l).choose_spec.symm

theorem left : Function.LeftInverse P.reverse.send P.send := by
  intro x
  rcases edge_cases D x with ⟨d,rfl⟩|⟨l,rfl⟩
  · rw [send_edge,send_edge]
    exact congrArg D.edgeOf (P.dart.symm_apply_apply _)
  · have h := P.reverse.send_owner (P.send (ringArc D l))
    rw [P.send_owner] at h
    change owner D (P.reverse.send (P.send (ringArc D l))) = P.comp.symm (P.comp (D.loopComponent l)) at h
    rw [Equiv.symm_apply_apply,send_ring,send_ring,owner_loop] at h
    rw [send_ring,send_ring,D.loopComponent_injective h]

theorem right : Function.RightInverse P.reverse.send P.send := by
  intro e
  rcases edge_cases Q e with ⟨d,rfl⟩|⟨l,rfl⟩
  · rw [send_edge,send_edge]
    exact congrArg Q.edgeOf (P.dart.apply_symm_apply _)
  · have h := P.send_owner (P.reverse.send (ringArc Q l))
    rw [P.reverse.send_owner] at h
    change owner Q (P.send (P.reverse.send (ringArc Q l))) = P.comp (P.comp.symm (Q.loopComponent l)) at h
    rw [Equiv.apply_symm_apply,send_ring,send_ring,owner_loop] at h
    rw [send_ring,send_ring,Q.loopComponent_injective h]

def edgeEquiv : D.Edge ≃ Q.Edge := ⟨P.send,P.reverse.send,P.left,P.right⟩

def read : Stripes Q ≃ Stripes D := Equiv.arrowCongr P.edgeEquiv.symm (Equiv.refl Bit)

theorem read_apply (v : Stripes Q) (d : D.Edge) : P.read v d = v (P.send d) := rfl

theorem read_color (b : Color Q) : P.read (color b) = color (b ∘ P.comp) := by
  funext e
  rw [read_apply,color,P.send_owner]
  rfl

theorem read_affine : AffineSigns P.read := fun _ _ _ => rfl

end ArcMap
end Positive
