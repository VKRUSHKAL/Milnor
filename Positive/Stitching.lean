import Positive.Rule
import Positive.Endpoint

/-!
# Sewing two actual cuts

The crossings on the two pages give horizontal seams. Off the event
disk there is also a seam along each arc from the lower page to the
upper one. Hidden coordinates are padding in the exterior description
and give no seams. The additional rule inside the disk records any
rims that have to reverse together.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
variable {I : Type} [Fintype I] {X Y : Page} {O P Q : Panel I}

namespace Window

/-- The two ways in which an arc of a page can meet a cut disk.
Inside, reference arrows may change. Outside, only arc names change. -/
structure Segments (F : Window X O P) (hidden : O.A → Prop) where
  outer : O.A → X.A
  inner : P.A → X.A
  read : ∀ x i, F.ext x i = if hidden i then 0 else x (outer i)
  change : ∀ x d, F.inn (x+d) = F.inn x + d ∘ inner

variable {F : Window X O P} {G : Window Y O Q} {hidden : O.A → Prop}
  (U : Segments F hidden) (V : Segments G hidden)

def Segments.strips :
    Sewing (fun x : Paint (X.A ⊕ Y.A) => F.ext (x ∘ Sum.inl) = G.ext (x ∘ Sum.inr)) := by
  let S : Sewing (fun x : Paint (X.A ⊕ Y.A) =>
      ∀ i, ¬hidden i → x (.inl (U.outer i)) = x (.inr (V.outer i))) :=
    Sewing.all (fun i => Sewing.conditional (¬hidden i)
      (Sewing.tie (Sum.inl (U.outer i)) (Sum.inr (V.outer i))))
  refine S.congr ?_
  intro x
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [U.read,V.read]
  by_cases hi : hidden i <;> simp [hi]

def Segments.rims {p : P.toPage.Signs × Q.toPage.Signs → Prop}
    (S : Sewing (asOne p)) :
    Sewing (fun x : Paint (X.A ⊕ Y.A) => p (F.inn (x ∘ Sum.inl),G.inn (x ∘ Sum.inr))) := by
  let f := fun x : Paint (X.A ⊕ Y.A) => joinSigns (F.inn (x ∘ Sum.inl),G.inn (x ∘ Sum.inr))
  refine S.along (Sum.map U.inner V.inner) f ?_
  intro x d
  change joinSigns (F.inn (x ∘ Sum.inl + d ∘ Sum.inl),G.inn (x ∘ Sum.inr + d ∘ Sum.inr)) = _
  rw [U.change,V.change]
  funext i
  cases i <;> rfl

end Window

namespace Rule
variable {n : ℕ} {δ : ℤ}
    (R : Rule P Q n δ) (F : Window X O P) (G : Window Y O Q)

theorem whole_iff (s : X.State) (t : Y.State) (u : X.Signs) (v : Y.Signs) :
    R.disk.whole F G s t (u,v) ↔
      (X.fits s u ∧ Y.fits t v) ∧
      (F.out s = G.out t ∧ R.allowed (F.loc s) (G.loc t)) ∧
      F.ext u = G.ext v ∧ R.extra (F.inn u,G.inn v) := by
  constructor
  · exact fun h => ⟨R.disk.whole_fits F G h,⟨h.1.1,h.2.2.2⟩,h.1.2.1,h.2.2.1.2⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    obtain ⟨i,j,k⟩ := (F.fit_iff s u).mp a
    obtain ⟨_,m,n⟩ := (G.fit_iff t v).mp b
    exact ⟨⟨c,e,i⟩,k,⟨⟨j,m,k.symm.trans ((congrArg O.ends e).trans n)⟩,f⟩,d⟩

variable {D H : PD} {o : D.Orientation} {q : H.Orientation}
    {hidden : O.A → Prop}
    {A : Window (page o) O P} {B : Window (page q) O Q}
    (U : A.Segments hidden) (V : B.Segments hidden)

def sewing_whole (s : D.State) (t : H.State) :
    Sewing (asOne (R.disk.whole A B s t)) := by
  let bottom := (page_sewing o s).pull (Sum.inl (β := H.Edge))
  let top := (page_sewing q t).pull (Sum.inr (α := D.Edge))
  let flags := Sewing.fixed (A := D.Edge ⊕ H.Edge)
    (A.out s = B.out t ∧ R.allowed (A.loc s) (B.loc t))
  exact ((bottom.both top).both (flags.both
    ((U.strips V).both (U.rims V R.sewing)))).congr
      (fun x => R.whole_iff A B s t _ _)

variable [DecidableEq I]

def layer (hO : O.toPage.Stable) : Layer (page o) (page q) δ :=
  R.disk.install A B hO (R.sewing_whole U V)

end Rule

namespace Region
variable {D : PD} {J : Type} [Fintype J] [DecidableEq J]
    {σ : Equiv.Perm J} (R : Region D σ) (o : D.Orientation)

def portEdge (p : J × Turn) : D.Edge :=
  D.edgeOf ((R.base p.1).1,(R.base p.1).2+p.2)

omit [Fintype J] [DecidableEq J] in
theorem ink_change (u d : Stripes D) :
    R.ink o (u+d) = R.ink o u + d ∘ R.portEdge := by
  funext p
  exact (add_assoc _ _ _).symm

def segments : (R.window o).Segments R.hidden where
  outer := id
  inner := R.portEdge
  read _ _ := rfl
  change := R.ink_change o

end Region
end Positive
