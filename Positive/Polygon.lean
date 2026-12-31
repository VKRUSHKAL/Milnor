import Positive.Corners

/-!
# Local polygons

A curl, bigon or triangle is cut out with two exposed ends at each
vertex. At vertex j number the two internal darts 0 and 1 in positive
cyclic order. Dart 1 points toward dart 0 at the next vertex. The
remaining darts are the ports of the disk.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset

namespace Positive
namespace Polygon

abbrev Port (J : Type) := J × Bool
abbrev Ink (J : Type) := Paint (J × Turn)

variable {J : Type} (σ : Equiv.Perm J)

def fan (x : Ink J) (j : J) : Rays := fun i => x (j,i)
def ends (x : Ink J) : Paint (Port J) := fun p => x (p.1,if p.2 then 3 else 2)
def edges (x : Ink J) : Prop := ∀ j, x (j,1) + x (σ j,0) = 1
def uncut (x : Ink J) : Prop := ∀ j, straight (fan x j)

theorem edges_family : Family (edges σ) :=
  fun _ _ _ ha hb hc j => add_three (ha j) (hb j) (hc j)

theorem uncut_family : Family (uncut (J := J)) :=
  fun _ _ _ ha hb hc j => ⟨add_three (ha j).1 (hb j).1 (hc j).1,add_three (ha j).2 (hb j).2 (hc j).2⟩

theorem ends_inj {x y : Ink J} (hx : uncut x) (hy : uncut y)
    (h : ends x = ends y) : x = y := by
  funext ⟨j,i⟩
  have a : x (j,2) = y (j,2) := congrFun h (j,false)
  have b : x (j,3) = y (j,3) := congrFun h (j,true)
  have e : ∀ t : Turn, t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by decide
  rcases e i with rfl|rfl|rfl|rfl
  · have k : x (j,0) + x (j,2) = y (j,0) + y (j,2) := (hx j).1.trans (hy j).1.symm
    rw [a] at k
    exact add_right_cancel k
  · have k : x (j,1) + x (j,3) = y (j,1) + y (j,3) := (hx j).2.trans (hy j).2.symm
    rw [b] at k
    exact add_right_cancel k
  · exact a
  · exact b

/-- The strands exchange their two crossings at a triple. The new
initial dart at vertex j is opposite to the old initial dart. -/
def swapPort (p : Port J) : Port J :=
  if p.2 then (σ p.1,false) else (σ.symm p.1,true)

theorem swapPort_twice : Function.Involutive (swapPort σ) := by
  rintro ⟨j,_|_⟩ <;> simp [swapPort]

def swapRay (p : J × Turn) : J × Turn :=
  if p.2 = 0 then (σ.symm p.1,1)
  else if p.2 = 1 then (σ p.1,0)
  else if p.2 = 2 then (σ.symm p.1,3)
  else (σ p.1,2)

def flip (x : Ink J) : Ink J := x ∘ swapRay σ

@[simp] theorem flip0 (x : Ink J) (j : J) : flip σ x (j,0) = x (σ.symm j,1) := rfl
@[simp] theorem flip1 (x : Ink J) (j : J) : flip σ x (j,1) = x (σ j,0) := rfl
@[simp] theorem flip2 (x : Ink J) (j : J) : flip σ x (j,2) = x (σ.symm j,3) := rfl
@[simp] theorem flip3 (x : Ink J) (j : J) : flip σ x (j,3) = x (σ j,2) := rfl

@[simp] theorem flip_twice (x : Ink J) : flip σ (flip σ x) = x := by
  funext ⟨j,i⟩
  have e : ∀ t : Turn, t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by decide
  rcases e i with rfl|rfl|rfl|rfl <;> simp

theorem ends_flip (x : Ink J) (p : Port J) : ends (flip σ x) p = ends x (swapPort σ p) := by
  rcases p with ⟨j,_|_⟩ <;> rfl

theorem edges_flip {x : Ink J} (h : edges σ x) : edges σ (flip σ x) := by
  intro j
  rw [flip1,flip0,Equiv.symm_apply_apply,add_comm]
  exact h j

theorem uncut_flip {x : Ink J} (h : uncut x) : uncut (flip σ x) := by
  intro j
  exact ⟨(h (σ.symm j)).2,(h (σ j)).1⟩

variable [Fintype J]

theorem card_ports (J : Type) [Fintype J] :
    Fintype.card (Port J) = Fintype.card J + Fintype.card J := by
  simp [Port,Fintype.card_prod,mul_two]

theorem sum_bool {M : Type} [AddCommMonoid M] (f : Bool → M) :
    ∑ b, f b = f false + f true := by
  rw [show (univ : Finset Bool) = {false,true} by decide]
  simp

/-- The sum from internal darts vanishes because each edge is visited twice. -/
theorem meet_ends {x y z : Ink J} (hx : edges σ x) (hy : edges σ y) (hz : edges σ z) :
    meet (ends x + ends z) (ends y + ends z) =
    ∑ j, meet (fan x j + fan z j) (fan y j + fan z j) := by
  let d := fun j i => (x (j,i) + z (j,i)) * (y (j,i) + z (j,i))
  have e (j : J) : d j 1 = d (σ j) 0 := by
    unfold d
    rw [two_differences (hx j) (hz j),two_differences (hy j) (hz j)]
  have he : ∑ j, d j 1 = ∑ j, d j 0 :=
    (sum_congr rfl (fun j _ => e j)).trans (Equiv.sum_comp σ (fun j => d j 0))
  unfold meet
  rw [Fintype.sum_prod_type]
  simp_rw [sum_bool,sum_turn]
  change (∑ j, (d j 2 + d j 3)) = ∑ j, (d j 0 + d j 1 + d j 2 + d j 3)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,he,bit_twice,zero_add]

theorem uncut_even {x y z : Ink J} (hx : edges σ x ∧ uncut x) (hy : edges σ y ∧ uncut y)
    (hz : edges σ z ∧ uncut z) :
    meet (ends x+ends z) (ends y+ends z) = 0 := by
  rw [meet_ends σ hx.1 hy.1 hz.1]
  apply sum_eq_zero
  intro j _
  rw [meet,sum_turn]
  simp only [Pi.add_apply]
  rw [two_differences (hx.2 j).1 (hz.2 j).1,two_differences (hy.2 j).1 (hz.2 j).1,
    two_differences (hx.2 j).2 (hz.2 j).2,two_differences (hy.2 j).2 (hz.2 j).2]
  exact (show ∀ a b : Bit, a+b+a+b=0 by decide) _ _

variable [DecidableEq J]

abbrev bare : Panel (Port J) where
  C := Empty
  A := J × Turn
  fits _ x := edges σ x ∧ uncut x
  free _ i := isEmptyElim i
  family _ := (edges_family σ).and uncut_family
  ends := ends
  affine := fun _ _ _ => rfl
  even _ := fun _ _ _ => uncut_even σ

abbrev active (o : J → Bool) : Panel (Port J) where
  C := J
  A := J × Turn
  fits s x := edges σ x ∧ ∀ j, smooths (o j) (s j) (fan x j)
  free x j := loose (fan x j)
  family s := fun _ _ _ a b c =>
    ⟨edges_family _ a.1 b.1 c.1,fun j => smooths_family _ _ (a.2 j) (b.2 j) (c.2 j)⟩
  ends := ends
  affine := fun _ _ _ => rfl
  even s := by
    intro x y z hx hy hz
    rw [meet_ends σ hx.1 hy.1 hz.1]
    exact sum_eq_zero fun j _ => smooths_even (hx.2 j) (hy.2 j) (hz.2 j)

abbrev flipped (o : J → Bool) : Panel (Port J) where
  C := J
  A := J × Turn
  fits s x := (active σ o).fits s (flip σ x)
  free x j := loose (fan (flip σ x) j)
  family s := fun _ _ _ a b c => (active σ o).family s a b c
  ends := ends
  affine := fun _ _ _ => rfl
  even s := by
    intro x y z hx hy hz
    have e := (active σ o).even s hx hy hz
    let τ := (swapPort_twice σ).toPerm
    apply Eq.trans _ e
    refine (Fintype.sum_equiv τ _ _ ?_).symm
    intro i
    simp only [Pi.add_apply,ends_flip]
    rfl

end Polygon
end Positive
