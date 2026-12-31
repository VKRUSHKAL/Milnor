import Positive.TripleRule
import Canon.Diagram.Reidemeister

/-!
# Reading the triangle permutation in local coordinates

A local flip has to be the exchange of the specified six pairs of
darts in the diagram code. This identifies the twelve arrow positions
used in the triple calculation, including their cyclic orders.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive
namespace Triple
open Polygon

abbrev Slot := J × Turn

def localPerm : Equiv.Perm Slot :=
  Equiv.swap (0,1) (1,2) * Equiv.swap (0,3) (1,0) *
  Equiv.swap (1,1) (2,2) * Equiv.swap (1,3) (2,0) *
  Equiv.swap (2,1) (0,2) * Equiv.swap (2,3) (0,0)

theorem local_test : ∀ p : Slot, localPerm (swapRay next p) = (p.1,p.2+2) := by
  decide

variable {D : PD} (R : Region D next)

def perm : Equiv.Perm D.Dart :=
  D.trianglePerm (R.base 0) (R.base 1) (R.base 2)

def loc (p : Slot) : D.Dart := ((R.base p.1).1,(R.base p.1).2+p.2)

theorem loc_inj : Function.Injective (loc R) := by
  rintro ⟨j,i⟩ ⟨k,r⟩ h
  have e := congrArg Prod.fst h
  have hj : j = k := R.diff e
  subst k
  have a := congrArg Prod.snd h
  exact Prod.ext rfl (add_left_cancel (show (R.base j).2+i = (R.base j).2+r from a))

theorem loc_swap (a b p : Slot) :
    Equiv.swap (loc R a) (loc R b) (loc R p) = loc R (Equiv.swap a b p) := by
  by_cases h : p = a
  · rw [h,Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases h' : p = b
  · rw [h',Equiv.swap_apply_right,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne (show loc R p ≠ loc R a from fun e => h (loc_inj R e))
      (show loc R p ≠ loc R b from fun e => h' (loc_inj R e)),
      Equiv.swap_apply_of_ne_of_ne h h']

theorem perm_eq :
    perm R =
      Equiv.swap (loc R (0,1)) (loc R (1,2)) * Equiv.swap (loc R (0,3)) (loc R (1,0)) *
      Equiv.swap (loc R (1,1)) (loc R (2,2)) * Equiv.swap (loc R (1,3)) (loc R (2,0)) *
      Equiv.swap (loc R (2,1)) (loc R (0,2)) * Equiv.swap (loc R (2,3)) (loc R (0,0)) := by
  simp [perm,PD.trianglePerm,PD.rot,PD.opp,loc,add_assoc,show (1:Turn)+2=3 by decide]

theorem perm_local (p : Slot) : perm R (loc R (swapRay next p)) = loc R (p.1,p.2+2) := by
  rw [perm_eq]
  simp only [Equiv.Perm.mul_apply,loc_swap]
  have h := congrArg (loc R) (local_test p)
  unfold localPerm at h
  simp only [Equiv.Perm.mul_apply] at h
  exact h

theorem perm_out (c : R.Rest) (i : Turn) : perm R (c.val,i) = (c.val,i) := by
  have ne (p : Slot) : (c.val,i) ≠ loc R p := fun h =>
    c.property ⟨p.1,(congrArg Prod.fst h).symm⟩
  have eq (p q : Slot) : Equiv.swap (loc R p) (loc R q) (c.val,i) = (c.val,i) :=
    Equiv.swap_apply_of_ne_of_ne (ne p) (ne q)
  rw [perm_eq]
  simp only [Equiv.Perm.mul_apply,eq]

/-- Any value constant between the two passages along each strand
is unchanged by the exchange. -/
theorem perm_keep {T : Type} (f : D.Dart → T)
    (h : ∀ j, f (D.rot (R.base j)) = f (D.opp (R.base (next j))))
    (g : ∀ j, f (D.opp (D.rot (R.base j))) = f (R.base (next j))) (d : D.Dart) :
    f (perm R d) = f d := by
  have fix {a b : D.Dart} (e : f a = f b) (t : D.Dart) : f (Equiv.swap a b t) = f t := by
    by_cases ht : t = a
    · rw [ht,Equiv.swap_apply_left,e]
    by_cases hk : t = b
    · rw [hk,Equiv.swap_apply_right,e]
    rw [Equiv.swap_apply_of_ne_of_ne ht hk]
  simp only [perm,PD.trianglePerm,Equiv.Perm.mul_apply]
  exact (fix (h 0) _).trans ((fix (g 0) _).trans ((fix (h 1) _).trans
    ((fix (g 1) _).trans ((fix (h 2) _).trans (fix (g 2) _)))))

theorem perm_outgoing (o : D.Orientation) (d : D.Dart) :
    o.out (perm R d) = o.out d := by
  refine perm_keep R _ ?_ ?_ d
  · intro j
    rw [o.out_opp,← R.edge j,o.out_edge,Bool.not_not]
  · intro j
    rw [o.out_opp,← R.edge j,o.out_edge]

theorem perm_owner (d : D.Dart) :
    D.componentOf (perm R d) = D.componentOf d := by
  refine perm_keep R _ ?_ ?_ d
  · intro j
    rw [D.componentOf_opp,← R.edge j,D.componentOf_edge]
  · intro j
    rw [D.componentOf_opp,← R.edge j,D.componentOf_edge]

end Triple
end Positive
