import Positive.Exterior

/-!
# Restriction to a polygon and reconstruction

The seams are the exposed darts opposite to the internal edges. Filling
in the missing internal edge values is unique when the two lists of
directions agree on the seams. In particular no assumption is made about
the number of distinct exterior edges at the seams.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Diagram

namespace Positive
namespace Region
open Polygon

variable {D : PD} {J : Type} {σ : Equiv.Perm J} (R : Region D σ)

def hidden (e : D.Edge) : Prop := ∃ j, D.edgeOf (R.base j) = e

theorem hidden_base (j : J) : R.hidden (D.edgeOf (R.base j)) := ⟨j,rfl⟩

theorem hidden_dart (d : D.Dart) (h : R.hidden (D.edgeOf d)) :
    (∃ j, d = R.base j) ∨ ∃ j, d = D.rot (R.base j) := by
  obtain ⟨j,hj⟩ := h
  rcases (edge_iff D _ _).mp hj with a|b
  · exact Or.inl ⟨j,a⟩
  · exact Or.inr ⟨σ.symm j,b.trans (R.other_end _)⟩

theorem not_external_hidden (c : R.Rest) (i : Turn) : ¬R.hidden (D.edgeOf (c.val,i)) := by
  intro h
  rcases R.hidden_dart _ h with ⟨j,hj⟩ | ⟨j,hj⟩ <;>
    exact c.property ⟨j,congrArg Prod.fst hj.symm⟩

theorem not_port_hidden (j : J) (i : Turn) (hi : i = 2 ∨ i = 3) :
    ¬ R.hidden (D.edgeOf ((R.base j).1,(R.base j).2 + i)) := by
  intro h
  rcases R.hidden_dart _ h with ⟨k,e⟩|⟨k,e⟩
  · have ef := congrArg Prod.fst e
    have hk : j = k := R.diff ef
    subst k
    have h0 : i = 0 := add_left_cancel ((congrArg Prod.snd e).trans (add_zero _).symm)
    exact (show ∀ i : Turn, i = 2 ∨ i = 3 → i = 0 → False by decide) i hi h0
  · have ef := congrArg Prod.fst e
    have hk : j = k := R.diff ef
    subst k
    have h1 : i = 1 := add_left_cancel (show (R.base j).2+i = (R.base j).2+1 from congrArg Prod.snd e)
    exact (show ∀ i : Turn, i = 2 ∨ i = 3 → i = 1 → False by decide) i hi h1

theorem inner_inj : Function.Injective (fun j => D.edgeOf (R.base j)) := by
  intro j k h
  rcases (edge_iff D _ _).mp h with e|e
  · exact R.diff (congrArg Prod.fst e.symm)
  · rw [R.other_end] at e
    have ef := congrArg Prod.fst e
    have hk : k = σ.symm j := R.diff ef
    subst k
    have hn : ∀ t : Turn, t ≠ t+1 := by decide
    exact (hn _ (congrArg Prod.snd e)).elim

def mask (u : Stripes D) : Stripes D := fun e => if R.hidden e then 0 else u e

theorem mask_affine : AffineSigns R.mask := by
  intro a b c
  funext e
  by_cases h : R.hidden e <;> simp [mask,h]

theorem mask_blank (u : Stripes D) : R.blank (R.mask u) :=
  fun j => if_pos (R.hidden_base j)

theorem mask_view (o : D.Orientation) (u : Stripes D) (c : R.Rest) :
    view o (R.mask u) c.val = view o u c.val := by
  funext i
  simp only [view,arrow,mask,if_neg (R.not_external_hidden c i)]

theorem ends_eq {u v : Stripes D} (o : D.Orientation)
    (h : ∀ e, ¬R.hidden e → u e = v e) :
    ends (R.ink o u) = ends (R.ink o v) := by
  funext ⟨j,b⟩
  change rays o u (R.base j) (if b then 3 else 2) = rays o v (R.base j) (if b then 3 else 2)
  rw [rays,rays,arrow,arrow,h _ (R.not_port_hidden _ _ (by cases b <;> simp))]

theorem mask_ends (o : D.Orientation) (u : Stripes D) :
    ends (R.ink o (R.mask u)) = ends (R.ink o u) :=
  R.ends_eq o fun _ h => if_neg h

theorem mask_ink_inj (o : D.Orientation) {u v : Stripes D}
    (he : R.mask u = R.mask v) (hi : R.ink o u = R.ink o v) : u = v := by
  funext e
  by_cases h : R.hidden e
  · obtain ⟨j,rfl⟩ := h
    have a := congrFun hi (j,0)
    simp only [ink,rays_zero,arrow] at a
    exact add_left_cancel a
  · simpa only [mask,if_neg h] using congrFun he e

theorem splice (o : D.Orientation) (u : Stripes D) (x : Ink J) (hu : R.blank u)
    (hx : edges σ x) (he : ends (R.ink o u) = ends x) :
    ∃! v, (R.mask v,R.ink o v) = (u,x) := by
  let v : Stripes D := fun e => if h : R.hidden e then
      x (h.choose,0) + bit (o.out (R.base h.choose)) else u e
  have base (j) : v (D.edgeOf (R.base j)) = x (j,0) + bit (o.out (R.base j)) := by
    have hj := R.hidden_base j
    rw [show v (D.edgeOf (R.base j)) = _ from dif_pos hj, R.inner_inj hj.choose_spec]
  have hv : R.mask v = u := by
    funext e
    by_cases h : R.hidden e
    · obtain ⟨j,rfl⟩ := h
      exact (R.mask_blank v j).trans (hu j).symm
    · simp [mask,h,v]
  have hp : ends (R.ink o v) = ends x := by rw [← R.mask_ends,hv,he]
  have h0 (j : J) : R.ink o v (j,0) = x (j,0) := by
    simp only [ink,rays_zero,arrow,base,add_comm (x (j,0)),← add_assoc,bit_twice,zero_add]
  have hi : R.ink o v = x := by
    funext ⟨j,i⟩
    have e : ∀ t : Turn, t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by decide
    rcases e i with rfl|rfl|rfl|rfl
    · exact h0 j
    · have a := (R.ink_edges o v j).trans (hx j).symm
      rw [h0] at a
      exact add_right_cancel a
    · exact congrFun hp (j,false)
    · exact congrFun hp (j,true)
  exact ⟨v,Prod.ext hv hi,fun w hw => R.mask_ink_inj o
    ((congrArg Prod.fst hw).trans hv.symm) ((congrArg Prod.snd hw).trans hi.symm)⟩

end Region
end Positive
