import Positive.Tracked
import Positive.Endpoint

/-!
# Numbering components on a cut

A frame is an oriented code with a numbering of its original components.
Two frames joined by tracked moves give the same test for the existence
of the prescribed count. For a surface step we need only an implication:
if two lists of reversals match, then incident curves have equal bits.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD Finset
namespace Positive

structure Frame (n : ℕ) where
  code : PD
  orient : code.Orientation
  number : code.Component ≃ Fin n

abbrev Reversals (n : ℕ) := Paint (Fin n)

namespace Frame
variable {m n : ℕ} (X : Frame m) (Y : Frame n)

def tagged : LabelledCode (Fin m) := ⟨X.code,X.orient,X.number,X.number.injective⟩

def numbering : Reversals m ≃ Color X.code where
  toFun x := x ∘ X.number
  invFun y := y ∘ X.number.symm
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

/-- The boundary values are given on the numbered components. -/
def OK (k : ℤ) (f : Reversals m → ℕ) : Prop :=
  Valid X.orient k (fun x => f (X.numbering.symm x))

theorem start (h0 : X.code.numCrossings = 0) (h1 : X.code.loops = 1) :
    X.OK 1 (fun _ => 1) := by
  have hw : X.code.writhe X.orient = 0 := by
    have : IsEmpty X.code.Crossing := ⟨fun i => by have := i.isLt; omega⟩
    exact sum_eq_zero (fun i _ => isEmptyElim i)
  unfold OK Valid
  rw [hw,add_zero]
  exact start_disk _ h0 h1

theorem end_count {k : ℤ} {f : Reversals m → ℕ} (hf : X.OK k f) (h : f 0 = 1) :
    ∃ g : Color X.code → ℕ, Valid X.orient k g ∧ g 0 = 1 :=
  ⟨_,hf,h⟩

theorem track {X X' : Frame m} (h : TrackedChain X.tagged X'.tagged)
    {k f} (hX : X.OK k f) : X'.OK k f := by
  obtain ⟨e,he,go⟩ := Tracked.chain h
  have eq : (fun y => f (X'.numbering.symm y)) =
      fun y => f (X.numbering.symm (y ∘ e)) := by
    funext y
    apply congrArg f
    funext i
    change y (X'.number.symm i) = y (e (X.number.symm i))
    apply congrArg y
    apply X'.number.injective
    rw [Equiv.apply_symm_apply]
    exact ((he _).trans (X.number.apply_symm_apply i)).symm
  unfold OK
  rw [eq]
  exact go.go hX

/-- On clean assignments the count passes by summing over a relation s.
Every incidence of the movie is respected by s, and the original
orientations are related. -/
def Motion (δ : ℤ) (r : Fin m → Fin n → Prop) : Prop :=
  ∃ s : Reversals m → Reversals n → Prop, s 0 0 ∧
    (∀ x y, s x y → ∀ i j, r i j → x i = y j) ∧
    ∀ k f, X.OK k f → Y.OK (k + δ) (propagate s f)

theorem on_codes {δ : ℤ} {s : Color X.code → Color Y.code → Prop}
    (r : Fin m → Fin n → Prop)
    (h : Transfer (chart X.orient) (chart Y.orient) δ s)
    (hw : Y.code.writhe Y.orient = X.code.writhe X.orient)
    (hzero : s 0 0)
    (link : ∀ x y, s (X.numbering x) (Y.numbering y) → ∀ i j, r i j → x i = y j) :
    X.Motion Y δ r := by
  let t := fun x y => s (X.numbering x) (Y.numbering y)
  refine ⟨t,hzero,link,?_⟩
  intro k f hf
  have eq : (fun y => propagate t f (Y.numbering.symm y)) =
      propagate s (fun x => f (X.numbering.symm x)) := by
    funext y
    apply Fintype.sum_equiv X.numbering
    intro x
    simp only [t,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  unfold OK Valid
  rw [eq,hw,add_right_comm]
  exact h hf

theorem chain {X X' : Frame m} (h : TrackedChain X.tagged X'.tagged) :
    X.Motion X' 0 Eq := by
  refine ⟨fun a b => a = id b,rfl,?_,?_⟩
  · rintro _ y rfl _ _ rfl
    rfl
  · intro k f hf
    rw [propagate_single,add_zero]
    exact track h hf

theorem surround {X X' : Frame m} {Y Y' : Frame n} {δ : ℤ} {r : Fin m → Fin n → Prop}
    (a : TrackedChain X.tagged X'.tagged) (b : X'.Motion Y' δ r)
    (d : TrackedChain Y'.tagged Y.tagged) : X.Motion Y δ r := by
  obtain ⟨s,h,g,p⟩ := b
  exact ⟨s,h,g,fun k f hf => track d (p k f (track a hf))⟩

end Frame
end Positive
