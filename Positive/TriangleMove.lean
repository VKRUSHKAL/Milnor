import Positive.Passages
import Positive.TrianglePerm
import Positive.Carries

/-!
# Realizing the triple window of a Reidemeister move

The permutation of the arcs is used for the exterior, whereas the
cyclic relabelling of the crossings is used for the oriented state.
Both agree on the uncut components. The new triangle starts at the
opposite dart of each of the three old crossings.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive
namespace Triple
open Polygon

variable {D Q : PD} {o : D.Orientation} {q : Q.Orientation}
  (R : Region D next) (P : Passages o q)

def Realized : Prop := ∀ d, Q.edge (P.dart d) = P.dart
  (D.flipEdge (R.base 0) (R.base 1) (R.base 2) d)

variable (h : Realized R P)

def arcs (h : Realized R P) : ArcMap D Q where
  dart := (perm R).trans P.dart
  comp := P.comp
  edge := by
    intro d
    simp only [Equiv.trans_apply]
    rw [h]
    change P.dart (perm R (D.edge ((perm R).symm (perm R d)))) = _
    rw [Equiv.symm_apply_apply]
  tracked := by
    intro d
    simp only [Equiv.trans_apply,← P.track,perm_owner]

theorem read_at (u : Stripes Q) (d : D.Dart) :
    arrow q u (P.dart (perm R d)) = arrow o ((arcs R P h).read u) d := by
  rw [arrow,arrow,P.dir,perm_outgoing,ArcMap.read_apply,ArcMap.send_edge]
  rfl

theorem read_out (u : Stripes Q) (c : R.Rest) :
    rays q u (P.dart (c.val,0)) = view o ((arcs R P h).read u) c.val := by
  funext i
  rw [rays,relabel_shift,zero_add,← perm_out R c i,read_at R P h]
  rfl

theorem read_in (u : Stripes Q) (j : J) :
    rays q u (P.dart (D.opp (R.base j))) = fan (flip next (R.ink o ((arcs R P h).read u))) j := by
  funext i
  have hh : ((D.opp (R.base j)).1,(D.opp (R.base j)).2+i) = loc R (j,i+2) := by
    simp only [loc,PD.opp,add_assoc,add_comm (2:Turn) i]
  rw [rays,relabel_shift,hh,← perm_local R (j,i),read_at R P h]
  rfl

theorem over_in (j : J) :
    Q.isOver (P.dart (D.opp (R.base j))) = R.over j := by
  rw [P.over]
  have e (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
    rw [← D.rot_rot]
    simp [PD.rot,D.isOver_rot]
  exact e _

theorem fit_out (u : Stripes Q) (s : Bool) (c : R.Rest) :
    smooths (Q.isOver (P.cross c.val,0)) s (view q u (P.cross c.val)) ↔
    smooths (D.isOver (c.val,0)) s (view o ((arcs R P h).read u) c.val) := by
  have e := smooths_rays q u (P.dart (c.val,0)) s
  rw [P.over,read_out R P h] at e
  exact e.symm

theorem fit_in (u : Stripes Q) (s : Bool) (j : J) :
    smooths (Q.isOver (P.cross (R.base j).1,0)) s (view q u (P.cross (R.base j).1)) ↔
    smooths (R.over j) s (fan (flip next (R.ink o ((arcs R P h).read u))) j) := by
  have e := smooths_rays q u (P.dart (D.opp (R.base j))) s
  rw [over_in,read_in R P h] at e
  exact e.symm

def window (h : Realized R P) :
    Window (page q) (R.exterior o) (flipped next R.over) where
  cross := R.enumeration.trans P.cross
  split u := (R.mask ((arcs R P h).read u),R.ink o ((arcs R P h).read u))
  affine := by
    intro a b c
    dsimp only
    rw [ArcMap.read_affine,R.mask_affine,R.ink_affine]
    rfl
  outside := by
    intro u c
    change loose (view q u (P.cross c.val)) = loose (view o (R.mask ((arcs R P h).read u)) c.val)
    rw [R.mask_view,← read_out R P h,loose_rays]; rfl
  inside := by
    intro u j
    change loose (view q u (P.cross (R.base j).1)) =
      loose (fan (flip next (R.ink o ((arcs R P h).read u))) j)
    rw [← read_in R P h,loose_rays]; rfl
  fit := by
    intro s u
    let v := (arcs R P h).read u
    constructor
    · intro hs
      refine ⟨⟨R.mask_blank _,fun c => ?_⟩,
        ⟨edges_flip next (R.ink_edges _ _),fun j => ?_⟩,R.mask_ends _ _⟩
      · change smooths (D.isOver (c.val,0)) (s (P.cross c.val)) (view o (R.mask v) c.val)
        rw [R.mask_view]
        exact (fit_out R P h u _ c).mp (hs _)
      · exact (fit_in R P h u _ j).mp (hs _)
    · rintro ⟨⟨_,hc⟩,⟨_,hj⟩,_⟩ c
      obtain ⟨i,rfl⟩ := (R.enumeration.trans P.cross).surjective c
      rcases i with a|b
      · have e := hc a
        rw [R.mask_view] at e
        exact (fit_out R P h u _ a).mpr e
      · exact (fit_in R P h u _ b).mpr (hj b)
  lift := by
    intro s w hw
    have hv : edges next w.2 := by
      have e := edges_flip next (x := flip next w.2) hw.2.1.1
      rwa [flip_twice] at e
    obtain ⟨v,e,z⟩ := R.splice o w.1 w.2 hw.1.1 hv hw.2.2
    let a := (arcs R P h).read
    refine ⟨a.symm v,?_,fun u hu => a.injective ((z _ hu).trans (a.apply_symm_apply v).symm)⟩
    change (R.mask (a (a.symm v)), R.ink o (a (a.symm v))) = w
    rw [Equiv.apply_symm_apply]; exact e

def segments (h : Realized R P) : (window R P h).Segments R.hidden where
  outer := (arcs R P h).send
  inner := (arcs R P h).send ∘ R.portEdge
  read _ _ := rfl
  change x d := by
    funext i
    exact (add_assoc _ _ _).symm

include h in
theorem both (b : Bool) (ho : R.over = over b) : Both o q P.comp := by
  have L : Rule (active next R.over) (flipped next R.over) 3 0 := by rw [ho]; exact forward b
  have M : Rule (flipped next R.over) (active next R.over) 3 0 := by rw [ho]; exact backward b
  apply Both.of_windows (R.window o) (window R P h) (R.segments o) (segments R P h)
    L M _ (R.exterior_stable o)
  · rw [P.writhe,sub_self]
  · simp
  · intro a c
    change R.mask (color a) = R.mask ((arcs R P h).read (color c)) ↔ _
    rw [ArcMap.read_color,R.mask_eq o (R.ink_uncut _ _) (R.ink_uncut _ _),(color_inj D).eq_iff]
    rfl
  · intro c
    funext j
    exact (P.label j.val c).symm

end Triple
end Positive
