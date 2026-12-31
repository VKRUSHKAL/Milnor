import Positive.Transport
import Positive.Euler

/-!
# The exterior and the inside of a move

Cut each page on a circle surrounding the event. Crossings split into
outside and inside crossings. Signs on a full page are equivalent, on
each smoothing, to two compatible pictures with matching ends. No
oriented state is required at intermediate levels.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive

structure Panel (I : Type) [Fintype I] extends Page where
  ends : toPage.Signs → Paint I
  affine : AffineSigns ends
  even : ∀ s, ∀ ⦃u v w⦄, fits s u → fits s v → fits s w →
    meet (ends u + ends w) (ends v + ends w) = 0

variable {I : Type} [Fintype I]

def Panel.border (P : Panel I) (s : P.toPage.State) : Border I P.toPage.Signs :=
  ⟨P.fits s,P.ends,P.family s,P.affine,P.even s⟩

def Page.Stable (X : Page) : Prop :=
  ∀ u i, X.free u i = true → ∀ s, X.fits (toggle i s) u ↔ X.fits s u

/-- Coordinates for a cut. The inverse only has to exist and be unique on
compatible assignments, which allows extra subdivisions of arcs. -/
structure Window (X : Page) (O P : Panel I) where
  cross : O.C ⊕ P.C ≃ X.C
  split : X.Signs → O.toPage.Signs × P.toPage.Signs
  affine : AffineSigns split
  outside : ∀ u i, X.free u (cross (.inl i)) = O.free (split u).1 i
  inside : ∀ u i, X.free u (cross (.inr i)) = P.free (split u).2 i
  fit : ∀ s u, X.fits s u ↔ ((O.border (fun i => s (cross (.inl i)))).pair
    (P.border (fun i => s (cross (.inr i))))) (split u)
  lift : ∀ (s : X.State) w, ((O.border (fun i => s (cross (.inl i)))).pair
    (P.border (fun i => s (cross (.inr i))))) w → ∃! u, split u = w

/-- An elementary portion of the resolved projection in a disk. -/
structure Disk (P Q : Panel I) (n : ℕ) (δ : ℤ) where
  ports : Fintype.card I = n+n
  rel : P.toPage.State → Q.toPage.State → P.toPage.Signs × Q.toPage.Signs → Prop
  fits : ∀ ⦃s t w⦄, rel s t w → (P.border s).pair (Q.border t) w
  family : ∀ s t, Family (rel s t)
  cancel : ∀ s t u v,
    changes true (P.free u) (fun a => flag (rel a t (u,v))) s =
    changes false (Q.free v) (fun b => flag (rel s b (u,v))) t
  patch : Patch
  balance : patch.chi - n = δ
  counts : ∀ ⦃s t w⦄, rel s t w → patch.Counts
    (number ((P.border s).pair (Q.border t))) (number (rel s t))

variable {X Y : Page} {O P Q : Panel I} {n : ℕ} {δ : ℤ}
namespace Window
variable (F : Window X O P)

def out (s : X.State) : O.toPage.State := fun i => s (F.cross (.inl i))
def loc (s : X.State) : P.toPage.State := fun i => s (F.cross (.inr i))
def ext (u : X.Signs) : O.toPage.Signs := (F.split u).1
def inn (u : X.Signs) : P.toPage.Signs := (F.split u).2

theorem fit_iff (s : X.State) (u : X.Signs) : X.fits s u ↔
    O.fits (F.out s) (F.ext u) ∧ P.fits (F.loc s) (F.inn u) ∧
    O.ends (F.ext u) = P.ends (F.inn u) :=
  F.fit s u

theorem size (s : X.State) :
    number (X.fits s) = number ((O.border (F.out s)).pair (P.border (F.loc s))) := by
  apply number_equiv
  apply Equiv.ofBijective (fun u => ⟨F.split u.val,(F.fit s _).mp u.property⟩)
  constructor
  · intro u v h
    have e : F.split u.val = F.split v.val := congrArg Subtype.val h
    exact Subtype.ext ((F.lift s _ ((F.fit s _).mp v.property)).unique e rfl)
  · intro w
    obtain ⟨u,hu,_⟩ := F.lift s _ w.property
    exact ⟨⟨u,(F.fit s u).mpr (hu.symm ▸ w.property)⟩,Subtype.ext hu⟩

theorem ext_affine : AffineSigns F.ext := by
  intro u v w
  exact congrArg Prod.fst (F.affine u v w)

theorem inn_affine : AffineSigns F.inn := by
  intro u v w
  exact congrArg Prod.snd (F.affine u v w)

@[simp] theorem out_left (i : O.C) (s : X.State) :
    F.out (toggle (F.cross (.inl i)) s) = toggle i (F.out s) := by
  funext j
  by_cases h : j = i
  · subst j; rw [toggle_at]; exact toggle_at _ _
  rw [toggle_off h]
  exact toggle_off (fun e => h (Sum.inl.inj (F.cross.injective e))) _

@[simp] theorem out_right (i : P.C) (s : X.State) :
    F.out (toggle (F.cross (.inr i)) s) = F.out s := by
  funext j
  exact toggle_off (fun e => Sum.inl_ne_inr (F.cross.injective e)) _

@[simp] theorem loc_left (i : O.C) (s : X.State) :
    F.loc (toggle (F.cross (.inl i)) s) = F.loc s := by
  funext j
  exact toggle_off (fun e => Sum.inr_ne_inl (F.cross.injective e)) _

@[simp] theorem loc_right (i : P.C) (s : X.State) :
    F.loc (toggle (F.cross (.inr i)) s) = toggle i (F.loc s) := by
  funext j
  by_cases h : j = i
  · subst j; rw [toggle_at]; exact toggle_at _ _
  rw [toggle_off h]
  exact toggle_off (fun e => h (Sum.inr.inj (F.cross.injective e))) _

end Window

end Positive
