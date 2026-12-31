import Positive.SaddleDisk
import Positive.Stitching

/-!
# Inserting the saddle in a link diagram

Coordinates outside the little disk are the old crossings other than c
and all the original edges. Relative signs are sufficient on the four
cut ends. The given orientations on the surviving darts agree.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset
namespace Positive
namespace Saddle
variable {Q : PD} (c : Q.Crossing)
  (o : (Q.resolve c false).Orientation)

abbrev Rest := Fin (Q.numCrossings-1)

def away (u : Stripes Q) (j : Rest (Q := Q)) : Rays :=
  fun i => bit (o.out (j,i)) + ports (PD.skip c j) u i

theorem away_affine : AffineSigns (away c o) := by
  intro u v w
  funext j i
  simp only [away,ports,atDart,Pi.add_apply]
  rw [add_add_add_comm (bit _) _ (bit _),bit_twice,zero_add]
  ac_rfl

theorem diff (u w : Stripes Q) (j : Rest (Q := Q)) :
    away c o u j + away c o w j = ports (PD.skip c j) u + ports (PD.skip c j) w := by
  funext i
  simp only [away,Pi.add_apply]
  rw [add_add_add_comm,bit_twice,zero_add]

theorem is_even (s : Labels (Rest (Q := Q))) (u v w : Stripes Q)
    (hu : ∀ j, smooths (Q.isOver (PD.skip c j,0)) (s j) (away c o u j))
    (hv : ∀ j, smooths (Q.isOver (PD.skip c j,0)) (s j) (away c o v j))
    (hw : ∀ j, smooths (Q.isOver (PD.skip c j,0)) (s j) (away c o w j)) :
    meet (ports c u + ports c w) (ports c v + ports c w) = 0 := by
  let f := fun d => (atDart u d + atDart w d) * (atDart v d + atDart w d)
  have sum : (∑ j : Q.Crossing, meet (ports j u + ports j w) (ports j v + ports j w)) = 0 := by
    change (∑ j : Q.Crossing, ∑ i : Turn, f (j,i)) = 0
    rw [← Fintype.sum_prod_type f]
    apply sum_involution (fun d _ => Q.edge d)
    · intro d _
      simp only [f,atDart,edge_same,bit_twice]
    · exact fun d _ _ => Q.edge_ne d
    · exact fun _ _ => mem_univ _
    · exact fun d _ => Q.edge_edge d
  rw [sum_eq_single c] at sum
  · exact sum
  · intro k _ hk
    let j := PD.unskip c k hk
    have h := smooths_even (hu j) (hv j) (hw j)
    rw [diff,diff,show PD.skip c j = k from PD.skip_unskip c k hk] at h
    exact h
  · simp

abbrev outer : Panel Turn where
  C := Rest (Q := Q)
  A := Q.Edge
  fits s u := ∀ j, smooths (Q.isOver (PD.skip c j,0)) (s j) (away c o u j)
  free u j := loose (away c o u j)
  family s := by
    intro u v w hu hv hw j
    rw [away_affine]
    exact smooths_family _ _ (hu j) (hv j) (hw j)
  ends := ports c
  affine := fun _ _ _ => rfl
  even s := fun u v w => is_even c o s u v w

theorem outer_stable : (outer c o).toPage.Stable := by
  intro u i hi s
  apply forall_congr'
  intro j
  by_cases h : j = i
  · subst j
    exact iff_of_true (smooths_loose _ _ hi) (smooths_loose _ _ hi)
  simp only [toggle_off h]

variable {o} {b : Bool} {p : (Q.resolve c b).Orientation}

theorem read_view (hp : p.out = o.out) (u : Stripes (Q.resolve c b))
    (j : Rest (Q := Q)) : away c o (read c b u) j = view p u j := by
  funext i
  change _ = bit (p.out (j,i)) + atDart u (j,i)
  rw [hp]
  exact congrArg (bit (o.out (j,i)) + ·) ((match_read c b u).dart (j,i))

def window (hp : p.out = o.out) : Window (page p) (outer c o) (inner (Q.isOver (a c)) b) where
  cross := Equiv.sumEmpty _ _
  split u := (read c b u,ports c (read c b u))
  affine := by
    intro x y z
    dsimp only
    rw [read_affine]
    rfl
  outside u i := congrArg loose (read_view c hp u i).symm
  inside _ i := isEmptyElim i
  fit := by
    intro s u
    constructor
    · intro h
      refine ⟨fun i => ?_,read_ports c b u,rfl⟩
      rw [read_view c hp]
      exact h i
    · intro h i
      have k := h.1 i
      change smooths (Q.isOver (PD.skip c i,0)) (s i) (away c o (read c b u) i) at k
      rw [read_view c hp u i] at k
      exact k
  lift := by
    rintro _ ⟨v,r⟩ h
    have e : ports c v = r := h.2.2
    have g : connects (Q.isOver (a c)) b r := h.2.1
    rw [← e,fits_ports] at g
    obtain ⟨u,hu,un⟩ := lift c b v g.1 g.2
    exact ⟨u,Prod.ext hu ((congrArg (ports c) hu).trans e),fun t ht => un t (congrArg Prod.fst ht)⟩

def segments (hp : p.out = o.out) :
    (window c hp).Segments (fun _ => False) where
  outer := (strands c b).arc
  inner i := (strands c b).arc (Q.edgeOf (c,i))
  read x i := by
    rw [if_neg not_false]
    exact (strands c b).read x i
  change x d := by
    funext i
    change read c b (x+d) (Q.edgeOf (c,i)) = read c b x (Q.edgeOf (c,i)) + _
    rw [(strands c b).read,(strands c b).read]
    rfl

variable {q : (Q.resolve c true).Orientation}

def related (x : Color (Q.resolve c false)) (y : Color (Q.resolve c true)) : Prop :=
  read c false (color x) = read c true (color y)

theorem writhe (ho : q.out = o.out) :
    (Q.resolve c true).writhe q = (Q.resolve c false).writhe o := by
  unfold PD.writhe
  apply sum_congr rfl
  intro i _
  unfold PD.sign
  rw [ho]
  rfl

theorem transfer (ho : q.out = o.out) :
    Transfer (chart o) (chart q) (-1) (related c) := by
  let r := diskRule (Q.isOver (a c))
  let F := window c (o := o) (p := o) (b := false) rfl
  let G := window c (o := o) (p := q) (b := true) ho
  apply (r.layer (segments c (b := false) (o := o) (p := o) rfl)
    (segments c (b := true) (o := o) (p := q) ho) (outer_stable c o)).transfer
  intro x y
  change r.disk.whole F G _ _ _ ↔ _
  rw [Disk.whole_clean r.complete F G (clean_color o x) (clean_color q y)]
  change oriented o x = oriented q y ∧ related c x y ↔ _
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  funext j
  unfold oriented
  apply congrArg (chosen (Q.isOver (PD.skip c j,0)))
  exact (read_view c (b := false) (o := o) (p := o) rfl (color x) j).symm.trans
    ((congrArg (fun v => away c o v j) e).trans
      (read_view c (b := true) (o := o) (p := q) ho (color y) j))

end Saddle
end Positive
