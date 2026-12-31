import Positive.SaddleRead
import Positive.Rule

/-!
# The saddle disk

The signs on the four ends are reversals relative to the given oriented
surface. The two smoothings pair adjacent ends in opposite ways. On
gluing they form one circle, filled by the saddle disk.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset
namespace Positive
namespace Saddle

def connects (o b : Bool) (x : Rays) : Prop :=
  if o = b then x 0 = x 1 ∧ x 2 = x 3 else x 0 = x 3 ∧ x 2 = x 1

theorem connects_family (o b : Bool) : Family (connects o b) := by
  intro u v w hu hv hw
  by_cases e : o = b <;>
    simp only [connects,e,if_true,if_false,Pi.add_apply] at hu hv hw ⊢ <;>
    rw [hu.1,hv.1,hw.1,hu.2,hv.2,hw.2] <;> exact ⟨rfl,rfl⟩

theorem connects_even {o b : Bool} {u v w : Rays}
    (hu : connects o b u) (hv : connects o b v) (hw : connects o b w) :
    meet (u+w) (v+w) = 0 := by
  rw [meet,sum_turn]
  by_cases e : o = b <;>
    simp only [connects,e,if_true,if_false,Pi.add_apply] at hu hv hw ⊢ <;>
    rw [hu.1,hv.1,hw.1,hu.2,hv.2,hw.2] <;> simp

theorem constant (o b : Bool) (z : Bit) : connects o b (fun _ => z) := by
  unfold connects
  split <;> exact ⟨rfl,rfl⟩

theorem uniform {o : Bool} {x : Rays} (h : connects o false x)
    (g : connects o true x) (i : Turn) : x i = x 0 := by
  have k : ∀ i : Turn, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  cases o <;> simp [connects] at h g <;>
    rcases k i with rfl|rfl|rfl|rfl <;> grind

abbrev inner (o b : Bool) : Panel Turn where
  C := Empty
  A := Turn
  fits _ := connects o b
  free _ i := isEmptyElim i
  family _ := connects_family o b
  ends := id
  affine := fun _ _ _ => rfl
  even _ := fun _ _ _ => connects_even

def diskRule (o : Bool) : Rule (inner o false) (inner o true) 2 (-1) where
  ports := ZMod.card 4
  stable₁ := fun _ i => isEmptyElim i
  stable₂ := fun _ i => isEmptyElim i
  allowed _ _ := True
  extra _ := True
  sewing := Sewing.fixed True
  family := fun _ _ _ _ _ _ => trivial
  parity _ _ _ _ _ := (Polygon.change_none _ _ _ _).trans (Polygon.change_none _ _ _ _).symm
  patch := .disks 1
  balance := by decide
  counts := by
    intro s t _
    rw [number_unrestricted]
    apply Patch.disks_count
    rw [pow_one]
    refine Eq.trans ?_ (ZMod.card 2)
    let p := ((inner o false).border s).pair ((inner o true).border t)
    have all (w : Subtype p) (i : Turn) : w.val.1 i = w.val.1 0 := by
      have e : w.val.1 = w.val.2 := w.property.2.2
      exact uniform w.property.1 (e.symm ▸ w.property.2.1) i
    apply le_antisymm
    · refine inject_size (fun w : Subtype p => w.val.1 0) ?_
      intro w z eq
      have a : w.val.1 = z.val.1 :=
        funext fun i => (all w i).trans (eq.trans (all z i).symm)
      have e : w.val.1 = w.val.2 := w.property.2.2
      exact Subtype.ext (Prod.ext a (e.symm.trans (a.trans z.property.2.2)))
    · exact by_disks (fun a => ((fun _ => a),(fun _ => a)))
        (fun _ _ e => congrArg (fun q => q.1 (0:Turn)) e)
        (fun z => ⟨constant o false z,constant o true z,rfl⟩)
  clean := fun _ _ _ _ _ _ _ => ⟨trivial,trivial⟩

variable {Q : PD} (c : Q.Crossing) (b : Bool)

def ports (c : Q.Crossing) (v : Stripes Q) : Rays := fun i => atDart v (c,i)

theorem fits_ports (v : Stripes Q) :
    connects (Q.isOver (a c)) b (ports c v) ↔
    atDart v (a c) = atDart v (first c b) ∧ atDart v (d c) = atDart v (second c b) := by
  have h2 : Q.isOver (c,2) = Q.isOver (c,0) := by
    have e := Q.isOver_rot c (0+1)
    rw [Q.isOver_rot c 0,Bool.not_not] at e
    exact e
  simp only [connects,ports,a,d,first,second,mate,PD.smooth,h2]
  split <;> rfl

theorem read_ports (u : Stripes (Q.resolve c b)) :
    connects (Q.isOver (a c)) b (ports c (read c b u)) :=
  (fits_ports c b _).mpr ⟨(match_read c b u).one,(match_read c b u).two⟩

end Saddle
end Positive
