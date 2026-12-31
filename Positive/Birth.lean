import Positive.Carries
import Positive.Rule
import Canon.Diagram.Resolve

/-!
# A disk at a local extremum

There is no cut end. A new circle can be oriented in two ways,
and a disappearing circle is summed over with both orientations.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset
namespace Positive
namespace Birth

abbrev outer (X : Page) : Panel Empty where
  toPage := X
  ends _ := 0
  affine := fun _ _ _ => by simp
  even := by intros; simp [meet]

abbrev small (A : Type) [Fintype A] [DecidableEq A] : Panel Empty where
  C := Empty
  A := A
  fits _ _ := True
  free _ i := isEmptyElim i
  family _ := fun _ _ _ _ _ _ => trivial
  ends _ := 0
  affine := fun _ _ _ => by simp
  even := by intros; simp [meet]

def rule (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : Fintype.card A + Fintype.card B = 1) : Rule (small A) (small B) 0 1 where
  ports := by simp
  stable₁ := fun _ i => isEmptyElim i
  stable₂ := fun _ i => isEmptyElim i
  allowed _ _ := True
  extra _ := True
  sewing := Sewing.fixed True
  family := fun _ _ _ _ _ _ => trivial
  parity := fun _ _ _ _ _ => (Polygon.change_none _ _ _ _).trans (Polygon.change_none _ _ _ _).symm
  patch := .disks 1
  balance := by decide
  counts := by
    intro s t _
    rw [number_unrestricted,number_full _ (fun _ => ⟨trivial,trivial,rfl⟩)]
    apply Patch.disks_count
    change Fintype.card (Paint A × Paint B) = 2^(1:ℕ)
    rw [Fintype.card_prod]
    simp only [Paint,Fintype.card_fun,ZMod.card,← pow_add,h]
  clean := fun _ _ _ _ _ _ _ => ⟨trivial,trivial⟩

def before (X : Page) : Window X (outer X) (small Empty) where
  cross := Equiv.sumEmpty _ _
  split u := (u,0)
  affine := fun _ _ _ => Prod.ext rfl (by simp)
  outside := fun _ _ => rfl
  inside := fun _ i => isEmptyElim i
  fit := fun _ _ => ⟨fun h => ⟨h,trivial,rfl⟩,And.left⟩
  lift := fun _ w _ => ⟨w.1,Prod.ext rfl (Subsingleton.elim _ _),fun _ e => congrArg Prod.fst e⟩

variable {D : PD} {o : D.Orientation} {q : D.addLoop.Orientation}

def includeEdge (D : PD) : D.Edge → D.addLoop.Edge :=
  Sum.map id (fun i => i.castSucc)

def includeComp (D : PD) : D.Component → D.addLoop.Component :=
  Sum.map id (fun i => i.castSucc)

def forget (D : PD) (v : Stripes D.addLoop) : Stripes D := fun e => v (includeEdge D e)

theorem forget_dart (v : Stripes D.addLoop) (d : D.Dart) :
    forget D v (D.edgeOf d) = v (D.addLoop.edgeOf d) := rfl

theorem forget_view (ho : q.out = o.out) (v : Stripes D.addLoop) (c : D.Crossing) :
    view o (forget D v) c = view q v c := by
  funext i
  unfold view arrow
  rw [forget_dart,ho]
  rfl

def extra (D : PD) := ringArc D.addLoop (Fin.last D.loops)

theorem restore (D : PD) (w : Stripes D × Paint Unit) :
    ∃! v : Stripes D.addLoop, (forget D v,fun _ : Unit => v (extra D)) = w := by
  let u : Stripes D.addLoop := Sum.elim (fun a => w.1 (Sum.inl a))
    (Fin.lastCases (motive := fun _ => Bit) (w.2 ()) (fun l => w.1 (ringArc D l)))
  have h₁ : forget D u = w.1 := by
    refine edge_ext (fun _ => rfl) ?_
    intro l
    change Fin.lastCases (motive := fun _ => Bit) (w.2 ()) (fun j => w.1 (ringArc D j)) l.castSucc = _
    simp
  have h₂ : u (extra D) = w.2 () := by
    change Fin.lastCases (motive := fun _ => Bit) (w.2 ()) (fun j => w.1 (ringArc D j)) (Fin.last D.loops) = _
    simp
  refine ⟨u,Prod.ext h₁ (funext fun i => by cases i; exact h₂),?_⟩
  intro v e
  have f : forget D v = forget D u := (congrArg Prod.fst e).trans h₁.symm
  have k : v (extra D) = u (extra D) := (congrFun (congrArg Prod.snd e) ()).trans h₂.symm
  refine edge_ext (fun d => congrFun f (D.edgeOf d)) ?_
  intro i
  induction i using Fin.lastCases with
  | last => exact k
  | cast l => exact congrFun f (ringArc D l)

def after (ho : q.out = o.out) : Window (page q) (outer (page o)) (small Unit) where
  cross := Equiv.sumEmpty _ _
  split v := (forget D v,fun _ => v (extra D))
  affine := fun _ _ _ => rfl
  outside v i := congrArg loose (forget_view ho v i).symm
  inside _ i := isEmptyElim i
  fit := by
    intro s v
    constructor
    · intro h
      refine ⟨fun i => ?_,trivial,rfl⟩
      rw [forget_view ho]
      exact h i
    · intro h i
      have e := h.1 i
      change smooths (D.isOver (i,0)) (s i) (view o (forget D v) i) at e
      erw [forget_view ho v i] at e
      exact e
  lift := fun _ w _ => restore D w

def beforeSegments (X : Page) : (before X).Segments (fun _ => False) where
  outer := id
  inner := Empty.elim
  read _ _ := by rw [if_neg not_false]; rfl
  change _ _ := Subsingleton.elim _ _

def afterSegments (ho : q.out = o.out) : (after ho).Segments (fun _ => False) where
  outer := includeEdge D
  inner _ := extra D
  read _ _ := by rw [if_neg not_false]; rfl
  change _ _ := rfl

theorem forget_color (D : PD) (b : Color D.addLoop) :
    forget D (color b) = color (b ∘ includeComp D) :=
  edge_ext (fun _ => rfl) (fun _ => rfl)

theorem orientation (ho : q.out = o.out) (b : Color D.addLoop) :
    oriented q b = oriented o (b ∘ includeComp D) := by
  funext i
  unfold oriented
  rw [← forget_color]
  exact congrArg (chosen (D.isOver (i,0))) (forget_view ho (color b) i).symm

theorem writhe (ho : q.out = o.out) : D.addLoop.writhe q = D.writhe o := by
  unfold PD.writhe
  apply sum_congr rfl
  intro i _
  unfold PD.sign
  rw [ho]
  rfl

theorem birth (ho : q.out = o.out) :
    Transfer (chart o) (chart q) 1 (fun a b => a = b ∘ includeComp D) := by
  let r := rule Empty Unit (by simp)
  let F := before (page o)
  let G := after ho
  apply (r.layer (beforeSegments (page o)) (afterSegments ho) (page_stable o)).transfer
  intro a b
  change r.disk.whole F G _ _ _ ↔ _
  rw [Disk.whole_clean r.complete F G (clean_color o a) (clean_color q b)]
  change oriented o a = oriented q b ∧ color a = forget D (color b) ↔ _
  rw [forget_color,(color_inj D).eq_iff,orientation ho]
  exact ⟨And.right,fun e => ⟨congrArg (oriented o) e,e⟩⟩

theorem death (ho : q.out = o.out) :
    Transfer (chart q) (chart o) 1 (fun b a => a = b ∘ includeComp D) := by
  let r := rule Unit Empty (by simp)
  let F := after ho
  let G := before (page o)
  apply (r.layer (afterSegments ho) (beforeSegments (page o)) (page_stable o)).transfer
  intro b a
  change r.disk.whole F G _ _ _ ↔ _
  rw [Disk.whole_clean r.complete F G (clean_color q b) (clean_color o a)]
  change oriented q b = oriented o a ∧ forget D (color b) = color a ↔ _
  rw [forget_color,(color_inj D).eq_iff,orientation ho]
  exact ⟨fun e => e.2.symm,fun e => ⟨congrArg (oriented o) e.symm,e.symm⟩⟩

end Birth
end Positive
