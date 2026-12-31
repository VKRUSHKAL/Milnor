import Positive.Arcs

/-!
# The page of a planar diagram

The clean assignments are the choices of reversals on the original
link components. The distinguished assignment has no reversals and
uses the oriented smoothing. We compute its level labels directly from
the definition of local writhe.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Diagram
namespace Positive

variable {D : PD}

abbrev page (o : D.Orientation) : Page where
  C := D.Crossing
  A := D.Edge
  fits s u := ∀ c, smooths (D.isOver (c,0)) (s c) (view o u c)
  free u i := loose (view o u i)
  family s := by
    intro u v w hu hv hw c
    rw [view_affine]
    exact smooths_family _ _ (hu c) (hv c) (hw c)

theorem page_stable (o : D.Orientation) : (page o).Stable := by
  intro u i hi s
  apply forall_congr'
  intro j
  by_cases he : j = i
  · subst j
    exact iff_of_true (smooths_loose _ _ hi) (smooths_loose _ _ hi)
  simp only [toggle_off he]

theorem arrow_opp (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    arrow o u d + arrow o u (D.opp d) = 1 ↔ u (D.edgeOf (D.opp d)) = u (D.edgeOf d) := by
  rw [arrow,arrow,o.out_opp,bit_not,add_add_add_comm,← add_assoc (bit _),
    bit_twice,zero_add,add_eq_left,bit_add_zero,eq_comm]

theorem straight_color (o : D.Orientation) (a : Color D) (d : D.Dart) :
    straight (rays o (color a) d) := by
  have h := (color_iff (color a)).mp ⟨a,rfl⟩
  rw [straight,rays_zero,rays_one,rays_two,rays_three]
  exact ⟨(arrow_opp _ _ _).mpr (h d),(arrow_opp _ _ _).mpr (h (D.rot d))⟩

theorem straight_view (o : D.Orientation) (a : Color D) (c : D.Crossing) :
    straight (view o (color a) c) := by
  rw [← rays_base]
  exact straight_color _ _ _

def oriented (o : D.Orientation) (a : Color D) : D.State :=
  fun c => chosen (D.isOver (c,0)) (view o (color a) c)

theorem oriented_rays (o : D.Orientation) (a : Color D) (d : D.Dart) :
    chosen (D.isOver d) (rays o (color a) d) = oriented o a d.1 := by
  apply ((tight_iff _ _ _).mp _).2
  rw [smooths_rays,loose_rays]
  exact ⟨(straight_view _ _ _).smooth _,(straight_view _ _ _).fixed⟩

theorem clean_color (o : D.Orientation) (a : Color D) :
    (page o).clean (oriented o a) (color a) :=
  ⟨fun c => (straight_view o a c).smooth _, fun c => (straight_view o a c).fixed⟩

theorem clean_cover (o : D.Orientation) {s : D.State} {u : Stripes D} (h : (page o).clean s u) :
    ∃ a : Color D, color a = u ∧ oriented o a = s := by
  have ha : ∃ a, color a = u := by
    apply (color_iff u).mpr
    intro d
    have ht : smooths (D.isOver d) (s d.1) (rays o u d) ∧ loose (rays o u d) = false := by
      rw [smooths_rays,loose_rays]
      exact ⟨h.1 _,h.2 _⟩
    have e := ((tight_iff _ _ _).mp ht).1.1
    rw [rays_zero,rays_two] at e
    exact (arrow_opp o u d).mp e
  obtain ⟨a,rfl⟩ := ha
  exact ⟨a,rfl,funext fun c => ((tight_iff _ _ _).mp ⟨h.1 c,h.2 c⟩).2⟩

abbrev chart (o : D.Orientation) : Chart (page o) (Color D) :=
  ⟨oriented o,color,color_inj D,clean_color o,fun _ _ h => clean_cover o h⟩

theorem sign_oriented (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = if oriented o 0 c then 1 else -1 := by
  have eq : D.isOver (c,0) = !D.oddOver c := by
    have h := D.isOver_rot c 0
    simp only [zero_add] at h
    simp [PD.oddOver,h]
  have key : ∀ x y b : Bool, (if ((x == y) != b) then (1:ℤ) else -1) =
      if (if bit x = bit y then !b else !!b) then 1 else -1 := by decide
  simp only [PD.sign,oriented,chosen,view,arrow,color,Pi.zero_apply,add_zero,eq]
  exact key _ _ _

theorem label_positive {o : D.Orientation} (h : D.IsPositive o) :
    oriented o 0 = fun _ => true := by
  funext c
  have e := (sign_oriented o c).symm.trans (h c)
  split at e
  · assumption
  · contradiction

theorem writhe_positive {o : D.Orientation} (h : D.IsPositive o) :
    D.writhe o = D.numCrossings := by
  unfold PD.IsPositive at h
  simp [PD.writhe,h,PD.Crossing]

theorem sign_rays (o : D.Orientation) (d : D.Dart) :
    D.sign o d.1 = if chosen (D.isOver d) (rays o 0 d) then 1 else -1 := by
  rw [sign_oriented,← oriented_rays]
  rfl

end Positive
