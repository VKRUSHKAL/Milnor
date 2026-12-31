import Positive.Cut
import Positive.Install

/-!
# Cutting the actual diagram at a polygon

If the signs at a cut are clean, the outside determines the entire
unsmoothed orientation inside the polygon. This holds even when a closed
component is created by erasing the local crossings.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive

namespace Disk

variable {I : Type} [Fintype I] {X Y : Page} {O P Q : Panel I} {n : ℕ} {δ : ℤ}

def Complete (D : Disk P Q n δ) : Prop :=
  ∀ ⦃s t x y⦄, P.toPage.clean s x → Q.toPage.clean t y → P.ends x = Q.ends y →
    D.rel s t (x,y)

theorem whole_clean {D : Disk P Q n δ} (h : D.Complete) (F : Window X O P)
    (G : Window Y O Q) {s : X.State} {t : Y.State} {u : X.Signs} {v : Y.Signs}
    (ha : X.clean s u) (hb : Y.clean t v) :
    D.whole F G s t (u,v) ↔ F.out s = G.out t ∧ F.ext u = G.ext v := by
  constructor
  · exact fun e => ⟨e.1.1,e.1.2.1⟩
  · rintro ⟨a,b⟩
    obtain ⟨c,d,e⟩ := (F.fit_iff s u).mp ha.1
    obtain ⟨_,f,g⟩ := (G.fit_iff t v).mp hb.1
    exact ⟨⟨a,b,c⟩,e,h
      ⟨d,fun i => (F.inside u i).symm.trans (ha.2 _)⟩
      ⟨f,fun i => (G.inside v i).symm.trans (hb.2 _)⟩
      (e.symm.trans ((congrArg O.ends b).trans g))⟩

end Disk

namespace Region
open Polygon

variable {D : PD} {J : Type} {σ : Equiv.Perm J} (R : Region D σ) (o : D.Orientation)

theorem mask_eq {u v : Stripes D} (hu : uncut (R.ink o u)) (hv : uncut (R.ink o v)) :
    R.mask u = R.mask v ↔ u = v := by
  refine ⟨fun h => R.mask_ink_inj o h (ends_inj hu hv ?_),congrArg _⟩
  rw [← R.mask_ends o u,h,R.mask_ends]

variable [Fintype J] [DecidableEq J]

def window : Window (page o) (R.exterior o) (active σ R.over) where
  cross := R.enumeration
  split u := (R.mask u,R.ink o u)
  affine := fun _ _ _ => Prod.ext (R.mask_affine _ _ _) (R.ink_affine _ _ _ _)
  outside u i := congrArg loose (R.mask_view o u i).symm
  inside u i := (loose_rays o u (R.base i)).symm
  fit := by
    intro s u
    constructor
    · intro h
      refine ⟨⟨R.mask_blank u,fun c => ?_⟩,
        ⟨R.ink_edges _ _,fun j => ?_⟩,R.mask_ends _ _⟩
      · exact (R.mask_view o u c).symm ▸ h c.val
      · exact (smooths_rays o u (R.base j) _).mpr (h _)
    · rintro ⟨⟨_,hc⟩,⟨_,hj⟩,_⟩ c
      obtain ⟨i,rfl⟩ := R.enumeration.surjective c
      rcases i with a|b
      · have he := hc a
        rw [R.mask_view] at he
        exact he
      · exact (smooths_rays o u (R.base b) _).mp (hj b)
  lift := fun _ w h => R.splice o w.1 w.2 h.1.1 h.2.1.1 h.2.2

theorem window_ext (u : Stripes D) : (R.window o).ext u = R.mask u := rfl
theorem window_inn (u : Stripes D) : (R.window o).inn u = R.ink o u := rfl
theorem window_out (s : D.State) (i : R.Rest) : (R.window o).out s i = s i.val := rfl
theorem window_loc (s : D.State) (j : J) : (R.window o).loc s j = s (R.base j).1 := rfl

theorem oriented_out (a : Color D) (c : R.Rest) :
    (R.window o).out (oriented o a) c =
      chosen (D.isOver (c.val,0)) (view o (R.mask (color a)) c.val) := by
  rw [R.mask_view]
  rfl

end Region
end Positive
