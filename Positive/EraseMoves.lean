import Positive.EraseWindow
import Positive.Curl
import Positive.Bigon

/-!
# Isomorphisms, curls and bigons on planar diagrams

These applications include the computation of local writhe. In
particular the direction of the annulus rule is forced by the actual
orientation convention of the planar code.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset

namespace Positive
namespace Erasure
open Polygon
variable {D Q : PD} {o : D.Orientation} {q : Q.Orientation} (E : Erasure o q)

def outsideOnly (Q : PD) : Region Q (Equiv.refl Empty) where
  base i := isEmptyElim i
  diff := fun i => isEmptyElim i
  edge i := isEmptyElim i

def emptyRule (Q : PD) (b : Bool) : Rim (Equiv.refl Empty) (outsideOnly Q).over b 0 where
  allowed _ := True
  guard _ := True
  sewing := Sewing.fixed True
  family := fun _ _ _ _ _ _ => trivial
  parity _ _ _ _ _ := change_none _ _ _ _
  patch := .disks 0
  balance := by simp
  counts s _ := by
    let p := closed (Equiv.refl Empty) (outsideOnly Q).over s
    have hp : p (0,0) :=
      ⟨⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,
       ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,rfl⟩
    have h : (fun w => p w ∧ True) = p := funext fun _ => and_true _
    change Patch.Counts (.disks 0) (number p) (number (fun w => p w ∧ True))
    rw [h]
    apply Patch.disks_count
    have all (w) : p w := (Subsingleton.elim (0,0) w) ▸ hp
    rw [number_full p all]
    simp [Paint,Ink]
  clean _ _ _ := ⟨trivial,trivial⟩

theorem iso (h : E.removed = []) : Both o q E.comp := by
  apply E.both (outsideOnly Q) _ (emptyRule Q false) (emptyRule Q true)
  · simp
  · simp
  · intro c
    simp [h,Set.mem_range]

def curlRegion (d : Q.Dart) (he : Q.edge d = Q.rot d) : Region Q Curl.next where
  base _ := d
  diff := fun _ _ _ => Subsingleton.elim _ _
  edge _ := (congrArg Q.edge he.symm).trans (Q.edge_edge d)

theorem curl (d : Q.Dart) (he : Q.edge d = Q.rot d) (h : E.removed = [d.1]) :
    Both o q E.comp := by
  let R := curlRegion d he
  have cover : E.Covers R := by
    intro c
    simp [h,R,curlRegion]
  apply E.both R cover (Curl.rim (Q.isOver d) false) (Curl.rim (Q.isOver d) true)
  · rw [Fintype.sum_unique,Curl.enter_delta]
    change _ = Q.sign q d.1
    rw [sign_rays q d,chosen]
    have hn : rays q 0 d 0 ≠ rays q 0 d 1 := by
      rw [rays_zero,rays_one,← he,arrow_edge]
      exact (show ∀ x : Bit, x ≠ x+1 by decide) _
    rw [if_neg hn]
  · rw [Curl.enter_delta,Curl.leave_delta]

def bigonRegion (a b : Q.Dart) (hd : a.1 ≠ b.1) (he : Q.edge (Q.rot a) = b)
    (hf : Q.edge (Q.rot b) = a) : Region Q Bigon.next where
  base i := if i then b else a
  diff := by
    intro i j h
    cases i <;> cases j <;> simp_all
  edge := by
    intro i
    cases i
    · exact he
    · exact hf

theorem bigon (a b : Q.Dart) (hd : a.1 ≠ b.1) (he : Q.edge (Q.rot a) = b)
    (hf : Q.edge (Q.rot b) = a) (ha : Q.isOver a = true) (hb : Q.isOver b = false)
    (h : E.removed = [a.1,b.1]) : Both o q E.comp := by
  let R := bigonRegion a b hd he hf
  have cover : E.Covers R := by
    intro c
    simp [h,R,bigonRegion]
  have eo : R.over = Bigon.over := by
    funext i
    cases i
    · exact ha
    · exact hb
  have r (s : Bool) : Rim Bigon.next R.over s 0 := eo.symm ▸ Bigon.rim s
  apply E.both R cover (r false) (r true)
  · rw [Polygon.sum_bool]
    change (0 : ℤ) = Q.sign q a.1 + Q.sign q b.1
    have ht : (active Bigon.next Bigon.over).toPage.clean
        ((R.window q).loc (oriented q 0)) (R.ink q (color 0)) := by
      have k := clean_color q 0
      have hs := ((R.window q).fit_iff _ _).mp k.1
      have hl : (active Bigon.next R.over).toPage.clean
          ((R.window q).loc (oriented q 0)) (R.ink q (color 0)) :=
        ⟨hs.2.1,fun i => ((R.window q).inside (color 0) i).symm.trans (k.2 _)⟩
      exact eo ▸ hl
    have hn := Bigon.odd_pair ht
    change oriented q 0 a.1 ≠ oriented q 0 b.1 at hn
    rw [sign_oriented,sign_oriented]
    exact (show ∀ u v : Bool, u ≠ v →
      (0 : ℤ) = (if u then 1 else -1) + (if v then 1 else -1) by decide) _ _ hn
  · simp

end Erasure
end Positive
