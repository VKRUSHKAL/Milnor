import Positive.EraseRead
import Positive.Carries
import Positive.Rim

/-!
# The window with no crossings inside

An actual erasure is the other side of a branch or bigon. The
exterior is identical, and inside the polygon the strands are read
straight through each erased crossing. The difference of writhe
is the sum of the signs of precisely the erased crossings.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset
namespace Positive
namespace Erasure
open Polygon
variable {D Q : PD} {o : D.Orientation} {q : Q.Orientation} {J : Type}
    {σ : Equiv.Perm J} (E : Erasure o q) (R : Region Q σ)

def Covers : Prop := ∀ c, c ∈ E.removed ↔ c ∈ Set.range (fun j => (R.base j).1)

variable (h : E.Covers R)
include h

def restEquiv (h : E.Covers R) : D.Crossing ≃ R.Rest :=
  Equiv.ofBijective (fun i => ⟨E.keep i,fun e => E.not_removed _ ((h _).mpr e)⟩) (by
    constructor
    · exact fun _ _ e => E.erase.2.1 (congrArg Subtype.val e)
    · intro c
      obtain ⟨i,hi⟩ := E.kept (fun e => c.property ((h _).mp e))
      exact ⟨i,Subtype.ext hi⟩)

theorem rest_keep (i : D.Crossing) : (E.restEquiv R h i).val = E.keep i := rfl

theorem rest_back (c : R.Rest) : E.keep ((E.restEquiv R h).symm c) = c.val :=
  congrArg Subtype.val ((E.restEquiv R h).apply_symm_apply c)

theorem passes (v : Stripes Q) :
    uncut (R.ink q v) ↔ tied Q E.removed (atDart v) := by
  constructor
  · intro hx d hd
    obtain ⟨j,hj⟩ := (h _).mp hd
    have a := (arc_through v q (R.base j)).mp (hx j) d.2
    dsimp only at hj
    rw [hj, Prod.mk.eta] at a
    exact a
  · intro ht j
    exact (arc_through v q (R.base j)).mpr (fun _ => ht _ ((h _).mpr ⟨j,rfl⟩))

theorem uncut_read (u : Stripes D) : uncut (R.ink q (E.read u)) :=
  (E.passes R h _).mpr (E.match_read u).through

variable [Fintype J]

def window [DecidableEq J] (h : E.Covers R) : Window (page o) (R.exterior q) (bare σ) where
  cross := (Equiv.sumEmpty _ _).trans (E.restEquiv R h).symm
  split u := (R.mask (E.read u),R.ink q (E.read u))
  affine := by
    intro a b c
    dsimp only
    rw [E.read_affine,R.mask_affine,R.ink_affine]
    rfl
  outside := by
    intro u i
    change loose (view o u ((E.restEquiv R h).symm i)) =
      loose (view q (R.mask (E.read u)) i.val)
    rw [R.mask_view,← E.read_loose,E.rest_back R h]
  inside := fun _ i => isEmptyElim i
  fit := by
    intro s u
    constructor
    · intro hs
      refine ⟨⟨R.mask_blank _,fun c => ?_⟩,
        ⟨R.ink_edges _ _,E.uncut_read R h _⟩,R.mask_ends _ _⟩
      change smooths (Q.isOver (c.val,0)) (s ((E.restEquiv R h).symm c))
        (view q (R.mask (E.read u)) c.val)
      rw [R.mask_view,← E.rest_back R h c,E.read_fit]
      exact hs _
    · rintro ⟨⟨_,hs⟩,_⟩ i
      have a := hs (E.restEquiv R h i)
      change smooths (Q.isOver ((E.restEquiv R h i).val,0))
        (s ((E.restEquiv R h).symm (E.restEquiv R h i)))
        (view q (R.mask (E.read u)) (E.restEquiv R h i).val) at a
      rw [R.mask_view,rest_keep,Equiv.symm_apply_apply,E.read_fit] at a
      exact a
  lift := by
    intro _ w hw
    obtain ⟨v,hv,uniq⟩ := R.splice q w.1 w.2 hw.1.1 hw.2.1.1 hw.2.2
    have hv' : R.ink q v = w.2 := congrArg Prod.snd hv
    have ht := (E.passes R h v).mp (hv'.symm ▸ hw.2.1.2)
    obtain ⟨u,hu,lu⟩ := E.lift v ht
    exact ⟨u,by dsimp only; rw [hu]; exact hv,fun t e => lu t (uniq _ e)⟩

theorem writhe :
    Q.writhe q = D.writhe o + ∑ j, Q.sign q (R.base j).1 := by
  rw [PD.writhe,← Equiv.sum_comp R.enumeration,Fintype.sum_sum_type]
  apply congrArg (· + _)
  symm
  exact Fintype.sum_equiv (E.restEquiv R h) _ _ (fun c => (E.sign c).symm)

variable [DecidableEq J]

def segments (h : E.Covers R) : (E.window R h).Segments R.hidden where
  outer := E.strands.arc
  inner := E.strands.arc ∘ R.portEdge
  read x i := by
    change (if R.hidden i then 0 else E.read x i) = _
    rw [E.strands.read]
  change x d := by
    funext p
    change bit _ + E.read (x+d) (R.portEdge p) =
      (bit _ + E.read x (R.portEdge p)) + d (E.strands.arc (R.portEdge p))
    rw [E.strands.read,E.strands.read,Pi.add_apply,add_assoc]

theorem both {δ ε : ℤ} (U : Rim σ R.over false δ) (V : Rim σ R.over true ε)
    (wd : δ = ∑ j, Q.sign q (R.base j).1) (we : ε = -δ) : Both o q E.comp := by
  apply Both.of_windows (E.window R h) (R.window q) (E.segments R h) (R.segments q)
    U.enter V.leave _ (R.exterior_stable q)
  · rw [E.writhe R h,wd]; omega
  · exact we
  · intro a b
    change R.mask (E.read (color a)) = R.mask (color b) ↔ _
    rw [R.mask_eq q (E.uncut_read R h _) (R.ink_uncut q b),E.read_color,(color_inj Q).eq_iff,
      comp_reverse E.comp,eq_comm]
  · intro b
    funext c
    change oriented o (b ∘ E.comp) ((E.restEquiv R h).symm c) = oriented q b c.val
    have k := E.read_label (b ∘ E.comp) ((E.restEquiv R h).symm c)
    rw [E.rest_back R h,show (b ∘ E.comp) ∘ E.comp.symm = b by funext j; simp] at k
    exact k.symm

end Erasure
end Positive
