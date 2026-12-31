import Positive.Arcs
import Canon.Lemmas.Diagram.Erase

/-!
# Removing a pair of darts

The operation detach closes one pair and joins its former partners.
A sign assignment constant along edges and across the chosen pair
remains constant on the new edges. Conversely a new sign assignment
determines the old one, with one extra bit precisely when a circle
has disappeared from view.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
variable {X : Type} [DecidableEq X] {e : X → X} {a b : X}

def Hold (e : X → X) (f : Paint X) : Prop := ∀ x, f (e x) = f x

theorem Hold.move {f : Paint X} (he : Hold e f) (h : f a = f b) :
    Hold (Diagram.detach e a b) f := by
  have eq (x : X) : f (Equiv.swap a (e b) x) = f x := by
    by_cases hx : x = a
    · rw [hx,Equiv.swap_apply_left,he,h]
    by_cases hy : x = e b
    · rw [hy,Equiv.swap_apply_right,he,h]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  intro x
  rw [Diagram.detach,eq,he,eq]

theorem recover_pair {f : Paint X} (he : Function.Involutive e) (hn : ∀ t, e t ≠ t)
    (hab : a ≠ b) (hf : Hold (detach e a b) f) (v : Bit) :
    ∃ g : Paint X, Hold e g ∧ g a = g b ∧
      (∀ t, t ≠ a → t ≠ b → g t = f t) ∧ (e a = b → g a = v) := by
  let z := if e a = b then v else f (e a)
  let g := fun t => if t = a ∨ t = b then z else f t
  have ga : g a = z := if_pos (Or.inl rfl)
  have gb : g b = z := if_pos (Or.inr rfl)
  have off (t : X) (ha : t ≠ a) (hb : t ≠ b) : g t = f t :=
    if_neg (not_or.mpr ⟨ha,hb⟩)
  have ea : g (e a) = z := by
    by_cases h : e a = b
    · rw [h,gb]
    rw [off _ (hn _) h]
    exact (if_neg h).symm
  have eb : g (e b) = z := by
    by_cases h : e a = b
    · rw [← h,he,ga]
    have ne : e b ≠ a := fun h' => h (by rw [← h',he])
    rw [off _ ne (hn _)]
    have k := hf (e a)
    rw [detach_partner he hn hab] at k
    exact k.trans (if_neg h).symm
  refine ⟨g,?_,ga.trans gb.symm,off,fun h => ga.trans (if_pos h)⟩
  intro t
  by_cases ha : t = a
  · rw [ha,ga,ea]
  by_cases hb : t = b
  · rw [hb,gb,eb]
  by_cases hta : e t = a
  · exact (congrArg g hta).trans (ga.trans (ea.symm.trans
      (congrArg g (show e a = t by rw [← hta,he]))))
  by_cases htb : e t = b
  · exact (congrArg g htb).trans (gb.trans (eb.symm.trans
      (congrArg g (show e b = t by rw [← htb,he]))))
  rw [off _ hta htb,off _ ha hb,← detach_of_pair he (a := a) (b := b) rfl ha hta hb htb]
  exact hf _

omit [DecidableEq X] in
theorem Hold.unique {f g : Paint X} (hn : ∀ t, e t ≠ t)
    (hf : Hold e f) (hg : Hold e g) (fa : f a = f b) (ga : g a = g b)
    (off : ∀ t, t ≠ a → t ≠ b → f t = g t) (single : e a = b → f a = g a) :
    f = g := by
  have ha : f a = g a := by
    by_cases h : e a = b
    · exact single h
    rw [← hf a,← hg a]
    exact off _ (hn _) h
  funext t
  by_cases ht : t = a
  · rwa [ht]
  by_cases hu : t = b
  · rwa [hu,← fa,← ga]
  exact off _ ht hu

/-- Two disjoint pairs, removed in order. The two closing tests are
evaluated before the corresponding removal. -/
theorem reopen_two {a' b' : X} (he : Function.Involutive e) (hn : ∀ t, e t ≠ t)
    (ha : a ≠ a') (hb : b ≠ b') (hu : b ≠ a) (hv : b ≠ a') (hw : b' ≠ a) (hx : b' ≠ a')
    {f : Paint X} (hf : Hold (detach (detach e a a') b b') f) (v w : Bit) :
    ∃ g : Paint X, Hold e g ∧ g a = g a' ∧ g b = g b' ∧
      (∀ t, t ≠ a → t ≠ a' → t ≠ b → t ≠ b' → g t = f t) ∧
      (e a = a' → g a = v) ∧ (detach e a a' b = b' → g b = w) := by
  obtain ⟨f',hf',hf₂,off₂,c₂⟩ :=
    recover_pair (detach_involutive he a a') (detach_ne hn _ _) hb hf w
  obtain ⟨g,hg,hg₁,off₁,c₁⟩ := recover_pair he hn ha hf' v
  exact ⟨g,hg,hg₁,by rw [off₁ _ hu hv,off₁ _ hw hx,hf₂],
    fun t h₁ h₂ h₃ h₄ => (off₁ t h₁ h₂).trans (off₂ t h₃ h₄),c₁,
    fun h => (off₁ _ hu hv).trans (c₂ h)⟩

theorem unique_two {a' b' : X} (he : Function.Involutive e) (hn : ∀ t, e t ≠ t)
    (ha : a ≠ a') (hu : b ≠ a) (hv : b ≠ a') 
    {f g : Paint X} (hf : Hold e f) (hg : Hold e g)
    (fa : f a = f a') (ga : g a = g a') (fb : f b = f b') (gb : g b = g b')
    (off : ∀ t, t ≠ a → t ≠ a' → t ≠ b → t ≠ b' → f t = g t)
    (one : e a = a' → f a = g a) (two : detach e a a' b = b' → f b = g b) : f = g := by
  apply Hold.unique hn hf hg fa ga _ one
  have eq : f b = g b := by
    by_cases h : detach e a a' b = b'
    · exact two h
    let d := detach e a a'
    have ad : d b ≠ a := by
      intro hd
      have e' := detach_detach he a a' b
      rw [show detach e a a' b = a from hd,detach_left he hn ha] at e'
      exact hv e'.symm
    have ad' : d b ≠ a' := by
      intro hd
      have e' := detach_detach he a a' b
      rw [show detach e a a' b = a' from hd,detach_right hn ha] at e'
      exact hu e'.symm
    rw [← (hf.move fa) b,← (hg.move ga) b]
    exact off _ ad ad' (detach_ne hn _ _ _) h
  intro t ht ht'
  by_cases hh : t = b
  · rwa [hh]
  by_cases hh' : t = b'
  · rwa [hh',← fb,← gb]
  exact off _ ht ht' hh hh'

end Positive
