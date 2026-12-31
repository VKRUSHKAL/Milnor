import Positive.Ends

/-!
# Cutting a fixed resolution along the edge of a disk

A border records the signs on cut ends. With the smoothing fixed, changing
signs reverses entire arcs. Hence differences of two assignments at a
border have pairwise even intersections.

Take three portions A, B, C, the outside and the two local pictures.
Match them around the three sides of a triangle. We compare independent
choices on those sides with choices that agree at all three vertices.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive

def AffineSigns {A B : Type} [Add A] [Add B] (f : A → B) : Prop :=
  ∀ a b c, f (a+b+c) = f a + f b + f c

structure Border (I : Type) [Fintype I] (A : Type) [Add A] where
  ok : A → Prop
  ends : A → Paint I
  family : Family ok
  affine : AffineSigns ends
  even : ∀ ⦃a b c⦄, ok a → ok b → ok c →
    meet (ends a + ends c) (ends b + ends c) = 0

namespace Border
variable {I A B C : Type} [Fintype I]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (X : Border I A) (Y : Border I B) (Z : Border I C)

def pair (p : A × B) : Prop := X.ok p.1 ∧ Y.ok p.2 ∧ X.ends p.1 = Y.ends p.2

theorem pair_family : Family (X.pair Y) := by
  intro x y z hx hy hz
  refine ⟨X.family hx.1 hy.1 hz.1,Y.family hx.2.1 hy.2.1 hz.2.1,?_⟩
  change X.ends (x.1+y.1+z.1) = Y.ends (x.2+y.2+z.2)
  rw [X.affine,Y.affine,hx.2.2,hy.2.2,hz.2.2]

/-- An outside assignment and a pair of inside assignments. -/
def joint (r : B × C → Prop) (p : A × B × C) : Prop :=
  X.ok p.1 ∧ r p.2 ∧ X.ends p.1 = Y.ends p.2.1

theorem joint_family {r : B × C → Prop} (hr : Family r) :
    Family (X.joint Y r) := by
  intro x y z hx hy hz
  refine ⟨X.family hx.1 hy.1 hz.1,hr hx.2.1 hy.2.1 hz.2.1,?_⟩
  change X.ends (x.1+y.1+z.1) = Y.ends (x.2.1+y.2.1+z.2.1)
  rw [X.affine,Y.affine,hx.2.2,hy.2.2,hz.2.2]

abbrev Triangle (A B C : Type) := (A × B) × (A × C) × (B × C)

def independent (p : Triangle A B C) : Prop :=
  X.pair Y p.1 ∧ X.pair Z p.2.1 ∧ Y.pair Z p.2.2

theorem independent_family : Family (X.independent Y Z) :=
  (X.pair_family Y).prod ((X.pair_family Z).prod (Y.pair_family Z))

def diag (d : A × B × C) : Triangle A B C :=
  ((d.1,d.2.1),(d.1,d.2.2),d.2)

theorem diag_ok {d : A × B × C} (hd : X.joint Y (Y.pair Z) d) :
    X.independent Y Z (diag d) :=
  ⟨⟨hd.1,hd.2.1.1,hd.2.2⟩, ⟨hd.1,hd.2.1.2.1,hd.2.2.trans hd.2.1.2.2⟩,hd.2.1⟩

/-- The sum of the three boundary assignments. -/
def record (p : Triangle A B C) : Paint I :=
  X.ends p.1.1 + X.ends p.2.1.1 + Y.ends p.2.2.1

omit [AddCommGroup C] in
theorem diag_record (d : A × B × C) : X.record Y (diag d) = Y.ends d.2.1 := by
  simp [record,diag]

theorem record_affine : AffineSigns (X.record (C := C) Y) := by
  intro a b c
  simp only [record,Prod.fst_add,Prod.snd_add]
  rw [X.affine,X.affine,Y.affine]
  ac_rfl

theorem even_record {d : A × B × C} (hd : X.joint Y (Y.pair Z) d)
    {p q : Triangle A B C} (hp : X.independent Y Z p) (hq : X.independent Y Z q) :
    meet (X.record Y p + Y.ends d.2.1) (X.record Y q + Y.ends d.2.1) = 0 := by
  let a := fun p : Triangle A B C => X.ends p.1.1 + X.ends d.1
  let b := fun p : Triangle A B C => X.ends p.2.1.1 + X.ends d.1
  let c := fun p : Triangle A B C => Y.ends p.2.2.1 + Y.ends d.2.1
  have parts (p : Triangle A B C) :
      X.record Y p + Y.ends d.2.1 = a p + b p + c p := by
    dsimp [a,b,c,record]
    rw [show ∀ u v w : Paint I, u + w + (v + w) = u + v from fun u v w => by
      rw [add_add_add_comm, paint_twice,add_zero]]
    ac_rfl
  have ac (p q : Triangle A B C) (hp : X.independent Y Z p) (hq : X.independent Y Z q) :
      meet (a p) (c q) = 0 := by
    dsimp [a,c]
    rw [hp.1.2.2,hd.2.2]
    exact Y.even hp.1.2.1 hq.2.2.1 hd.2.1.1
  have bc (p q : Triangle A B C) (hp : X.independent Y Z p) (hq : X.independent Y Z q) :
      meet (b p) (c q) = 0 := by
    dsimp [b,c]
    rw [hp.2.1.2.2,hd.2.2,hq.2.2.2.2,hd.2.1.2.2]
    exact Z.even hp.2.1.2.1 hq.2.2.2.1 hd.2.1.2.1
  rw [parts,parts]
  simp only [meet_add,meet_add']
  rw [show meet (a p) (a q) = 0 from X.even hp.1.1 hq.1.1 hd.1,
      show meet (a p) (b q) = 0 from X.even hp.1.1 hq.2.1.1 hd.1,
      show meet (b p) (a q) = 0 from X.even hp.2.1.1 hq.1.1 hd.1,
      show meet (b p) (b q) = 0 from X.even hp.2.1.1 hq.2.1.1 hd.1,
      show meet (c p) (c q) = 0 from Y.even hp.2.2.1 hq.2.2.1 hd.2.1.1,
      ac p q hp hq,bc p q hp hq,meet_symm (c p) (a q), meet_symm (c p) (b q),
      ac q p hq hp, bc q p hq hp]
  simp

end Border
end Positive
