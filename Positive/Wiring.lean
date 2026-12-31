import Positive.CutEnds
import Positive.Resolution

/-!
# Opening the internal cuts of the movie

At fixed arrows the pieces of the movie can be tested before the
two ends of each interval are required to agree geometrically.
The pairing of legal additions on these open data is the disjoint
union of the elementary pairings. No compatibility across distinct
pieces is assumed when the pairing is constructed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Positive.SaddlePath

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]

def repairs (q : I → Bool) (r : J → Bool) (A : Word I → Labels J → Prop)
    (x : Word I) (s : Labels J) : (Port I ⊕ J) → Prop :=
  Sum.elim (Offer true (fun p => q p.1) x (fun y => A y s))
    (Offer false r s (A x))

def layerRepairs (r : J → Bool) (w : K → Bool) (B : Labels J → Labels K → Prop)
    (s : Labels J) (t : Labels K) : (J ⊕ K) → Prop :=
  Sum.elim (Offer true r s (fun a => B a t)) (Offer false w t (B s))

/-- Inspect the old and new pieces with distinct labels at the new cut. -/
def paste (A : Word I → Labels J → Prop) (B : Labels J → Labels K → Prop)
    (x : Word (I ⊕ J)) (t : Labels K) : Prop :=
  A (earlier x) (outgoing x) ∧ B (incoming x) t

/-- Conditional on all the other tests, retain the very same local
partner. In particular a move at one level cannot jump to another. -/
def pastePartners {q : I → Bool} {r : J → Bool} {w : K → Bool}
    {A : Word I → Labels J → Prop} {B : Labels J → Labels K → Prop}
    (x : Word (I ⊕ J)) (t : Labels K)
    (D : Partners (repairs q r A (earlier x) (outgoing x)))
    (E : Partners (layerRepairs r w B (incoming x) t)) :
    Partners (repairs (Sum.elim q r) w (paste A B) x t) := by
  let prev := D.provided (B (incoming x) t)
  let added := E.provided (A (earlier x) (outgoing x))
  refine (prev.join added).reindex (appendEnds I J K) ?_
  rintro ((⟨i,b⟩ | j) | (j | k))
  · obtain ⟨p,u,v⟩ := changeEarlier x i b
    simp only [repairs,appendEnds,Offer,paste,Equiv.coe_fn_mk,Sum.elim_inl,p,u,v]
    simp [earlier,and_assoc]
  · obtain ⟨p,u,v⟩ := changeOutgoing x j
    simp only [repairs,appendEnds,Offer,paste,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,p,u,v]
    simp [outgoing,and_assoc]
  · obtain ⟨p,u,v⟩ := changeIncoming x j
    simp only [repairs,layerRepairs,appendEnds,Offer,paste,Equiv.coe_fn_mk,
      Sum.elim_inl,Sum.elim_inr,p,u,v]
    unfold incoming
    tauto
  · simp only [repairs,layerRepairs,appendEnds,Offer,paste,Equiv.coe_fn_mk,
      Sum.elim_inr]
    tauto

end Positive.SaddlePath

namespace Positive.Resolution
open SaddlePath
variable {X Y : Page} {R : Resolution X} {δ k : ℤ}

/-- A coordinated set of internal crossings and a local matching
on all partially independent end labels. On the diagonal the test
is exactly the original sewing predicate, for the same arrows. -/
structure Wiring (R : Resolution X) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  encode : R.L ≃ Labels I
  free : R.Inside → I → Bool
  straight : ∀ a, R.through a ↔ ∀ i, free a i = false
  ok : Word I → X.State → R.Assignment → Prop
  agree : ∀ z s d, ok (diag (encode z)) s d ↔ R.accepts z s d
  localMoves : ∀ x s a u, Partners
    (repairs (free a) (X.free u) (fun y t => ok y t (a,u)) x s)

attribute [instance] Wiring.fi Wiring.di

namespace Wiring
def base (X : Page) [IsEmpty X.C] (e : ∀ s, Sewing (X.fits s)) :
    Wiring (disk X e) where
  I := Empty
  encode := ⟨fun _ i => isEmptyElim i,fun _ => (),fun _ => rfl,by
    intro s; funext i; exact isEmptyElim i⟩
  free _ i := isEmptyElim i
  straight _ := ⟨fun _ i => isEmptyElim i,fun _ => trivial⟩
  ok _ s w := X.fits s w.2
  agree _ _ _ := Iff.rfl
  localMoves _ _ _ _ := Partners.ofEmpty _

def extend (W : Wiring R) (P : Layer X Y δ) : Wiring (R.attach P) where
  I := W.I ⊕ X.C
  encode := (W.encode.prodCongr (Equiv.refl X.State)).trans
    (Equiv.sumArrowEquivProdArrow W.I X.C Bool).symm
  free a := Sum.elim (W.free (a ∘ Sum.inl)) (X.free (a ∘ Sum.inr))
  straight a := by
    change R.through _ ∧ X.clear _ ↔ _
    rw [W.straight]
    exact ⟨fun ⟨l,r⟩ => Sum.rec l r,fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩⟩
  ok x t d := paste
    (fun y s => W.ok y s (d.1 ∘ Sum.inl,d.1 ∘ Sum.inr))
    (fun s v => P.rel s v (d.1 ∘ Sum.inr,d.2)) x t
  agree := by
    rintro ⟨z,s⟩ t ⟨a,u⟩
    change W.ok (earlier (diag (Sum.elim (W.encode z) s)))
        (outgoing (diag (Sum.elim (W.encode z) s))) _ ∧ P.rel s t _ ↔ _
    rw [earlier_diag,outgoing_diag,W.agree]
    rfl
  localMoves x t a u :=
    pastePartners (q := W.free (a ∘ Sum.inl)) (r := X.free (a ∘ Sum.inr))
      (w := Y.free u)
      (A := fun y s => W.ok y s (a ∘ Sum.inl,a ∘ Sum.inr))
      (B := fun s v => P.rel s v (a ∘ Sum.inr,u))
      x t (W.localMoves _ _ _ _) (P.exchange _ _ _ _)

variable (W : Wiring R) (s : X.State) (u : X.Signs)

def allowed (a : R.Inside) (x : Word W.I) := W.ok x s (a,u)

/-- The boundary is fixed. A repair can only be an internal end. -/
def exchange (hu : X.clear u) (a : R.Inside) (x : Word W.I) :
    Partners (Offer true (fun p => W.free a p.1) x (W.allowed s u a)) :=
  (W.localMoves x s a u).internal fun j h => Bool.false_ne_true ((hu j).symm.trans h.1)

end Wiring

/-- Construct the matching with the resolution. The witness is
assembled using only the matching supplied by each layer. -/
theorem Built.wired (h : R.Built k) : Nonempty (Wiring R) := by
  induction h with
  | start X e _ => exact ⟨Wiring.base X e⟩
  | step _ P ih =>
    obtain ⟨W⟩ := ih
    exact ⟨W.extend P⟩

end Positive.Resolution
