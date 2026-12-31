import Positive.Diagram
import Positive.Polygon

/-!
# The part of a diagram outside a local polygon

All arcs survive except for the polygon edges. We keep the latter as
dummy coordinates set to zero. At the cut, an exterior assignment
records the directions on the actual darts, viewed from the polygon.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Diagram Finset

namespace Positive
variable {D : PD}

theorem meet_views (o : D.Orientation) (u v w : Stripes D) :
    ∑ c, meet (view o u c + view o w c) (view o v c + view o w c) = 0 := by
  let f := fun d => (arrow o u d + arrow o w d) * (arrow o v d + arrow o w d)
  have he (d : D.Dart) : f (D.edge d) = f d := by
    simp only [f,arrow_edge,add_add_add_comm (arrow _ _ d) 1 _ 1,bit_twice,add_zero]
  change (∑ c : D.Crossing, ∑ i : Turn, f (c,i)) = 0
  rw [← Fintype.sum_prod_type f]
  apply sum_involution (fun d _ => D.edge d)
  · intro d _; rw [he,bit_twice]
  · exact fun d _ _ => D.edge_ne d
  · exact fun _ _ => mem_univ _
  · exact fun d _ => D.edge_edge d

theorem meet_rays (o : D.Orientation) (u v w : Stripes D) (d : D.Dart) :
    meet (rays o u d + rays o w d) (rays o v d + rays o w d) =
    meet (view o u d.1 + view o w d.1) (view o v d.1 + view o w d.1) :=
  Fintype.sum_equiv (Equiv.addLeft d.2) _ _ (fun _ => rfl)

variable {J : Type}

/-- The data certifying a polygon of internal edges in an actual diagram. -/
structure Region (D : PD) (σ : Equiv.Perm J) where
  base : J → D.Dart
  diff : Function.Injective (fun j => (base j).1)
  edge : ∀ j, D.edge (D.rot (base j)) = base (σ j)

namespace Region
open Polygon
variable {σ : Equiv.Perm J} (R : Region D σ)

abbrev Rest := {c : D.Crossing // c ∉ Set.range (fun j => (R.base j).1)}

def enumeration : R.Rest ⊕ J ≃ D.Crossing :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun j => (R.base j).1)) (by
    constructor
    · rintro (a|a) (b|b) e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (a.property ⟨b,e.symm⟩).elim
      · exact (b.property ⟨a,e⟩).elim
      · exact congrArg Sum.inr (R.diff e)
    · intro c
      by_cases he : c ∈ Set.range (fun j => (R.base j).1)
      · obtain ⟨j,rfl⟩ := he
        exact ⟨.inr j,rfl⟩
      · exact ⟨.inl ⟨c,he⟩,rfl⟩)

@[simp] theorem enum_left (c : R.Rest) : R.enumeration (.inl c) = c.val := rfl
@[simp] theorem enum_right (j : J) : R.enumeration (.inr j) = (R.base j).1 := rfl

theorem other_end (j : J) : D.edge (R.base j) = D.rot (R.base (σ.symm j)) := by
  have e := R.edge (σ.symm j)
  rw [Equiv.apply_symm_apply] at e
  rw [← e,D.edge_edge]

def over (j : J) : Bool := D.isOver (R.base j)

def ink (o : D.Orientation) (u : Stripes D) : Ink J :=
  fun p => rays o u (R.base p.1) p.2

theorem ink_affine (o : D.Orientation) : AffineSigns (R.ink o) :=
  fun u v w => funext fun p => congrFun (rays_affine o (R.base p.1) u v w) p.2

@[simp] theorem ink_fan (o : D.Orientation) (u : Stripes D) (j : J) :
    fan (R.ink o u) j = rays o u (R.base j) := rfl

theorem ink_edges (o : D.Orientation) (u : Stripes D) : edges σ (R.ink o u) := by
  intro j
  simp only [ink,rays_zero,rays_one,← R.edge,arrow_edge,← add_assoc,bit_twice,zero_add]

theorem ink_uncut (o : D.Orientation) (a : Color D) : uncut (R.ink o (color a)) :=
  fun _ => straight_color _ _ _

def blank (u : Stripes D) : Prop := ∀ j, u (D.edgeOf (R.base j)) = 0

theorem blank_family : Family R.blank := by
  intro u v w hu hv hw j
  simp only [Pi.add_apply,hu j,hv j,hw j,zero_add]

variable [Fintype J]

/-- Every compatible exterior reversal is a union of arcs and circles.
The paired contributions at outside vertices vanish. -/
theorem exterior_even (o : D.Orientation) (s : Labels R.Rest) (u v w : Stripes D)
    (hu : ∀ c : R.Rest, smooths (D.isOver (c.val,0)) (s c) (view o u c.val))
    (hv : ∀ c : R.Rest, smooths (D.isOver (c.val,0)) (s c) (view o v c.val))
    (hw : ∀ c : R.Rest, smooths (D.isOver (c.val,0)) (s c) (view o w c.val)) :
    meet (ends (R.ink o u)+ends (R.ink o w)) (ends (R.ink o v)+ends (R.ink o w)) = 0 := by
  rw [meet_ends σ (R.ink_edges _ _) (R.ink_edges _ _) (R.ink_edges _ _)]
  simp_rw [ink_fan,meet_rays]
  have h := meet_views o u v w
  rw [← Equiv.sum_comp R.enumeration,Fintype.sum_sum_type] at h
  simp only [enum_left,enum_right] at h
  rw [sum_eq_zero (s := (univ : Finset R.Rest))
    (fun c _ => smooths_even (hu c) (hv c) (hw c)),zero_add] at h
  exact h

abbrev exterior (o : D.Orientation) : Panel (Port J) where
  C := R.Rest
  A := D.Edge
  fits s u := R.blank u ∧ ∀ c : R.Rest, smooths (D.isOver (c.val,0)) (s c) (view o u c.val)
  free u c := loose (view o u c.val)
  family s := by
    intro u v w hu hv hw
    refine ⟨R.blank_family hu.1 hv.1 hw.1,fun c => ?_⟩
    rw [view_affine]
    exact smooths_family _ _ (hu.2 c) (hv.2 c) (hw.2 c)
  ends u := ends (R.ink o u)
  affine := by
    intro a b c
    exact congrArg ends (R.ink_affine o a b c)
  even s := fun u v w a b c => R.exterior_even o s u v w a.2 b.2 c.2

theorem exterior_stable (o : D.Orientation) : (R.exterior o).toPage.Stable := by
  intro u i hi s
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  by_cases he : j = i
  · subst j
    exact iff_of_true (smooths_loose _ _ hi) (smooths_loose _ _ hi)
  simp only [toggle_off he]

end Region
end Positive
