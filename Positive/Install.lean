import Positive.Windows

/-!
# Installing a local resolution in an arbitrary diagram

A free end away from the event continues to the identical crossing on
the other cut. An end in the event disk has its partner within that
disk. The two matchings are combined by disjoint union.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive
open SaddlePath

namespace Page

def same (X : Page) (s t : X.State) (u v : X.Signs) : Prop :=
  s = t ∧ u = v ∧ X.fits s u

theorem straight_across {X : Page} (h : X.Stable) (s t : X.State) (u v : X.Signs)
    (i : X.C) :
    Offer true (X.free u) s (fun a => X.same a t u v) i ↔
      Offer false (X.free v) t (fun b => X.same s b u v) i := by
  by_cases he : u = v
  · subst v
    by_cases hi : X.free u i = true
    · by_cases e : toggle i s = t
      · subst t
        cases hs : s i <;> simp [Offer,same,hi,hs,h u i hi]
      have e' : s ≠ toggle i t := fun he => e (by rw [he, toggle_twice])
      simp [Offer,same,e,e']
    · simp [Offer,hi]
  · simp [Offer,same,he]

/-- The matching on the part of the page outside the event disk. -/
def passThrough {X : Page} (h : X.Stable) (s t : X.State) (u v : X.Signs) :
    Partners (layerRepairs (X.free u) (X.free v) (fun a b => X.same a b u v) s t) where
  mate := Sum.swap
  legal := by
    rintro (i|i) hi
    · exact (straight_across h s t u v i).mp hi
    · exact (straight_across h s t u v i).mpr hi
  different := by rintro (i|i) _ <;> simp
  back := by rintro (i|i) _ <;> rfl

end Page

theorem changes_flag {A : Type} [DecidableEq A] [Fintype A]
    (b : Bool) (q : A → Bool) (s : Labels A) (p : Prop) (f : Labels A → Prop) :
    changes b q (fun a => flag (p ∧ f a)) s =
      flag p * changes b q (fun a => flag (f a)) s := by
  simp only [changes,mul_sum,change,flag_and,mul_ite,mul_zero]

namespace Disk
variable {I : Type} [Fintype I] {X Y : Page} {O P Q : Panel I} {n : ℕ} {δ : ℤ}
    (D : Disk P Q n δ) (F : Window X O P) (G : Window Y O Q)

def whole (s : X.State) (t : Y.State) (w : X.Signs × Y.Signs) : Prop :=
  O.toPage.same (F.out s) (G.out t) (F.ext w.1) (G.ext w.2) ∧
  O.ends (F.ext w.1) = P.ends (F.inn w.1) ∧
  D.rel (F.loc s) (G.loc t) (F.inn w.1,G.inn w.2)

theorem whole_fits {s : X.State} {t : Y.State} {w : X.Signs × Y.Signs} (h : D.whole F G s t w) :
    X.fits s w.1 ∧ Y.fits t w.2 := by
  obtain ⟨⟨a,b,c⟩,d,e⟩ := h
  obtain ⟨f,g,k⟩ := D.fits e
  rw [F.fit_iff,G.fit_iff,← a,← b]
  exact ⟨⟨c,f,d⟩,c,g,d.trans k⟩

theorem whole_family (s : X.State) (t : Y.State) : Family (D.whole F G s t) := by
  rintro x y z ⟨⟨a,b,c⟩,d,e⟩ ⟨⟨_,g,h⟩,i,j⟩ ⟨⟨_,l,m⟩,o,p⟩
  simp only [whole,Page.same,Prod.fst_add,Prod.snd_add]
  rw [F.ext_affine,G.ext_affine,F.inn_affine,G.inn_affine,
    O.affine,P.affine,d,i,o,b,g,l]
  rw [← b,← g,← l]
  exact ⟨⟨a,rfl,O.family _ c h m⟩,rfl,D.family _ _ e j p⟩

/-- Only the crossings actually in the local disk participate
in the local choice. Use one fixed matching for each erased label
assignment and set of arrows in the disk. -/
def diskPartners (s : P.toPage.State) (t : Q.toPage.State)
    (u : P.toPage.Signs) (v : Q.toPage.Signs) :
    Partners (layerRepairs (P.free u) (Q.free v) (fun a b => D.rel a b (u,v)) s t) :=
  Partners.onDisk _ _ _ _ _ _ (D.cancel s t u v)

def wholePartners (h : O.toPage.Stable) (s : X.State) (t : Y.State)
    (u : X.Signs) (v : Y.Signs) :
    Partners (layerRepairs (X.free u) (Y.free v) (fun a b => D.whole F G a b (u,v)) s t) := by
  let agree := O.ends (F.ext u) = P.ends (F.inn u)
  let outside := (Page.passThrough h (F.out s) (G.out t) (F.ext u) (G.ext v)).provided
    (agree ∧ D.rel (F.loc s) (G.loc t) (F.inn u,G.inn v))
  let inside := (D.diskPartners (F.loc s) (G.loc t) (F.inn u) (G.inn v)).provided
    (O.toPage.same (F.out s) (G.out t) (F.ext u) (G.ext v) ∧ agree)
  let e := (Equiv.sumSumSumComm O.C O.C P.C Q.C).trans (Equiv.sumCongr F.cross G.cross)
  refine (outside.join inside).reindex e ?_
  rintro ((i|i)|(j|j))
  · change _ ↔ Offer true (X.free u) s (fun a => D.whole F G a t (u,v)) (F.cross (.inl i))
    simp only [layerRepairs,Sum.elim_inl,Offer,whole,F.outside,F.out_left,F.loc_left]
    simp [agree,Window.ext,Window.inn,Window.out,and_assoc]
  · change _ ↔ Offer false (Y.free v) t (fun b => D.whole F G s b (u,v)) (G.cross (.inl i))
    simp only [layerRepairs,Sum.elim_inl,Sum.elim_inr,Offer,whole,G.outside,G.out_left,G.loc_left]
    simp [agree,Window.ext,Window.inn,Window.out,and_assoc]
  · change _ ↔ Offer true (X.free u) s (fun a => D.whole F G a t (u,v)) (F.cross (.inr j))
    simp only [layerRepairs,Sum.elim_inl,Sum.elim_inr,Offer,whole,F.inside,F.out_right,F.loc_right]
    unfold agree Window.ext Window.inn Window.loc
    tauto
  · change _ ↔ Offer false (Y.free v) t (fun b => D.whole F G s b (u,v)) (G.cross (.inr j))
    simp only [layerRepairs,Sum.elim_inr,Offer,whole,G.inside,G.out_right,G.loc_right]
    unfold agree Window.ext Window.inn Window.loc
    tauto

theorem member {s : X.State} {t : Y.State} {w : X.Signs × Y.Signs} (h : D.whole F G s t w) :
    (O.border (F.out s)).joint (P.border (F.loc s)) (D.rel (F.loc s) (G.loc t))
      (F.ext w.1,F.inn w.1,G.inn w.2) :=
  ⟨h.1.2.2,h.2.2,h.2.1⟩

theorem whole_size (s : X.State) (t : Y.State) (he : F.out s = G.out t) :
    number ((O.border (F.out s)).joint (P.border (F.loc s)) (D.rel (F.loc s) (G.loc t))) ≤
      number (D.whole F G s t) := by
  let r := (O.border (F.out s)).joint (P.border (F.loc s)) (D.rel (F.loc s) (G.loc t))
  let f := fun w : {w // D.whole F G s t w} =>
    (⟨(F.ext w.val.1,F.inn w.val.1,G.inn w.val.2),D.member F G w.property⟩ : Subtype r)
  apply Fintype.card_le_of_surjective f
  rintro ⟨⟨a,b,c⟩,h⟩
  obtain ⟨ha,hr,heq⟩ := h
  have hr' : D.rel (F.loc s) (G.loc t) (b,c) := hr
  obtain ⟨hb,hc,heq'⟩ := D.fits hr'
  have ho : O.fits (F.out s) a := ha
  obtain ⟨u,hu,-⟩ := F.lift s (a,b) ⟨ho,hb,heq⟩
  obtain ⟨v,hv,-⟩ := G.lift t (a,c) ⟨(show O.fits (G.out t) a from he ▸ ho),hc,Eq.trans heq heq'⟩
  refine ⟨⟨(u,v),?_⟩,?_⟩
  · simp only [whole,Window.ext,Window.inn,hu,hv]
    exact ⟨⟨he,rfl,ho⟩,heq,hr'⟩
  · apply Subtype.ext
    simp only [f,Window.ext,Window.inn,hu,hv]

variable [DecidableEq I]

theorem whole_euler {s : X.State} {t : Y.State} {w : X.Signs × Y.Signs} (h : D.whole F G s t w) :
    Cost δ (number (X.fits s) * number (Y.fits t))
      (number (D.whole F G s t) * number (D.whole F G s t)) := by
  have u := D.whole_size F G s t h.1.1
  have cost := (D.counts h.2.2).cost
  rw [sub_eq_iff_eq_add.mp D.balance] at cost
  rw [F.size,G.size,← h.1.1]
  exact ((O.border (F.out s)).euler (P.border (F.loc s)) (Q.border (G.loc t)) D.ports
    (fun p => Prod.ext (paint_twice _) (paint_twice _)) (D.family _ _) (fun _ h => D.fits h)
    cost (D.member F G h)).larger (Nat.mul_le_mul u u)

def install (h : O.toPage.Stable)
    (S : ∀ s t, Sewing (asOne (D.whole F G s t))) : Layer X Y δ where
  attachment := ⟨D.patch,n⟩
  contribution := D.balance
  sewing := S
  rel := D.whole F G
  fits := fun _ _ _ a => D.whole_fits F G a
  family := D.whole_family F G
  exchange := D.wholePartners F G h
  euler := fun _ _ _ a => D.whole_euler F G a

end Disk
end Positive
