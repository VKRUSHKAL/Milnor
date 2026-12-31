import Positive.TripleLink

/-!
# The resolved triple, in both directions of the movie
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive
namespace Triple
open Polygon

def forward (b : Bool) : Rule (lower b) (upper b) 3 0 where
  ports := card_ports J
  stable₁ := active_stable _ _
  stable₂ := flipped_stable _ _
  allowed := TripleLink.allowed b
  extra _ := True
  sewing := Sewing.fixed True
  family := fun _ _ _ _ _ _ => trivial
  parity _ _ _ _ h := by
    simp only [TripleLink.allowed_iff]
    exact parity_of_score ((pair_iff _ _ _ _ _).mp h.1) (score_zero _ _ _ _ _ ((pair_iff _ _ _ _ _).mp h.1))
  patch := .disks 3
  balance := by decide
  counts := by
    intro s t h
    rw [number_unrestricted,pair_number]
    exact Patch.disks_count (TripleLink.disk_count b s t h)
  clean := by
    intro s t x y hx hy he
    refine ⟨(TripleLink.allowed_iff b s t).mpr (clean_table b hx (y := flip next y) hy ?_),trivial⟩
    rw [flip_twice]; exact he

def backward (b : Bool) : Rule (upper b) (lower b) 3 0 where
  ports := card_ports J
  stable₁ := flipped_stable _ _
  stable₂ := active_stable _ _
  allowed := TripleLink.allowed b
  extra _ := True
  sewing := Sewing.fixed True
  family := fun _ _ _ _ _ _ => trivial
  parity _ _ _ _ h := by
    simp only [TripleLink.allowed_iff]
    exact parity_of_score ((pair_iff_back _ _ _ _ _).mp h.1)
      (score_zero _ _ _ _ _ ((pair_iff_back _ _ _ _ _).mp h.1))
  patch := .disks 3
  balance := by decide
  counts := by
    intro s t h
    rw [number_unrestricted,pair_number_back]
    exact Patch.disks_count (TripleLink.disk_count b s t h)
  clean := by
    intro s t x y hx hy he
    refine ⟨(TripleLink.allowed_iff b s t).mpr (clean_table b (x := flip next x) hx hy ?_),trivial⟩
    change ends x = ends y at he
    funext p
    rw [ends_flip,ends_flip,he]

end Triple
end Positive
