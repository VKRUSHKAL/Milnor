import Positive.RegionWindow

/-!
# Local rules on a disk

Admissibility is separated into three tests. Each smoothing has to
respect the arrows. The labels have to be on the allowed list. A
prescribed annulus can impose an additional condition on the arrows.
At a free end the first test is unchanged by a switch.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Positive

theorem changes_on {A : Type} [Fintype A] [DecidableEq A] (b : Bool) (q : A → Bool)
    (s : Labels A) (p f : Labels A → Prop)
    (hp : ∀ i, q i = true → (p (toggle i s) ↔ p s)) :
    changes b q (fun a => flag (p a ∧ f a)) s = flag (p s) *
      changes b q (fun a => flag (f a)) s := by
  rw [← changes_flag]
  apply sum_congr rfl
  intro i _
  by_cases hi : q i = true
  · simp only [change,hp _ hi]
  · simp [change,hi]

variable {I : Type} [Fintype I] {P Q : Panel I} {n : ℕ} {δ : ℤ}

def restricted (P Q : Panel I) (extra : P.toPage.Signs × Q.toPage.Signs → Prop)
    (s : P.toPage.State) (t : Q.toPage.State) (w : P.toPage.Signs × Q.toPage.Signs) : Prop :=
  (P.border s).pair (Q.border t) w ∧ extra w

structure Rule (P Q : Panel I) (n : ℕ) (δ : ℤ) where
  ports : Fintype.card I = n+n
  stable₁ : P.toPage.Stable
  stable₂ : Q.toPage.Stable
  allowed : P.toPage.State → Q.toPage.State → Prop
  extra : P.toPage.Signs × Q.toPage.Signs → Prop
  sewing : Sewing (asOne extra)
  family : Family extra
  parity : ∀ s t u v, restricted P Q extra s t (u,v) →
    changes true (P.free u) (fun a => flag (allowed a t)) s =
    changes false (Q.free v) (fun b => flag (allowed s b)) t
  patch : Patch
  balance : patch.chi - n = δ
  counts : ∀ s t, allowed s t → patch.Counts (number ((P.border s).pair (Q.border t)))
    (number (restricted P Q extra s t))
  clean : ∀ ⦃s t u v⦄, P.toPage.clean s u → Q.toPage.clean t v → P.ends u = Q.ends v →
    allowed s t ∧ extra (u,v)

namespace Rule
variable (R : Rule P Q n δ)

def disk : Disk P Q n δ where
  ports := R.ports
  rel s t w := restricted P Q R.extra s t w ∧ R.allowed s t
  fits := fun _ _ _ h => h.1.1
  family s t := by
    intro x y z hx hy hz
    exact ⟨⟨(P.border s).pair_family (Q.border t) hx.1.1 hy.1.1 hz.1.1,
      R.family hx.1.2 hy.1.2 hz.1.2⟩,hx.2⟩
  cancel := by
    intro s t u v
    rw [changes_on true _ _ (fun a => restricted P Q R.extra a t (u,v)) _ (by
          intro i hi
          simp only [restricted,Border.pair,Panel.border,R.stable₁ u i hi s]),
        changes_on false _ _ (fun b => restricted P Q R.extra s b (u,v)) _ (by
          intro i hi
          simp only [restricted,Border.pair,Panel.border,R.stable₂ v i hi t])]
    by_cases h : restricted P Q R.extra s t (u,v)
    · rw [R.parity s t u v h]
    · rw [flag_of_not h,zero_mul,zero_mul]
  patch := R.patch
  balance := R.balance
  counts := by
    rintro s t w ⟨_,a⟩
    simp only [a,and_true]
    exact R.counts s t a

theorem complete : R.disk.Complete := by
  intro s t u v hu hv he
  have h := R.clean hu hv he
  exact ⟨⟨⟨hu.1,hv.1,he⟩,h.2⟩,h.1⟩

end Rule

theorem number_unrestricted (P Q : Panel I) (s : P.toPage.State) (t : Q.toPage.State) :
    number (restricted P Q (fun _ => True) s t) = number ((P.border s).pair (Q.border t)) := by
  exact congrArg number (funext fun _ => and_true _)

theorem inject_size {A B : Type} [Fintype A] [Fintype B] {p : A → Prop}
    (f : Subtype p → B) (hi : Function.Injective f) : number p ≤ Fintype.card B :=
  Fintype.card_le_of_injective f hi

theorem by_disks {A B : Type} [Fintype A] [Fintype B] {p : B → Prop}
    (f : A → B) (hi : Function.Injective f) (h : ∀ x, p (f x)) : Fintype.card A ≤ number p :=
  Fintype.card_le_of_injective (fun a => (⟨f a,h a⟩ : Subtype p))
    (fun _ _ he => hi (congrArg Subtype.val he))

namespace Polygon

variable {J : Type} [Fintype J] [DecidableEq J] (σ : Equiv.Perm J) (o : J → Bool)

theorem bare_stable : (bare σ).toPage.Stable := fun _ i => isEmptyElim i

theorem active_stable : (active σ o).toPage.Stable := by
  intro u i hi s
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  by_cases e : j = i
  · subst j
    exact iff_of_true (smooths_loose _ _ hi) (smooths_loose _ _ hi)
  rw [toggle_off e]

theorem flipped_stable : (flipped σ o).toPage.Stable :=
  fun x => active_stable σ o (flip σ x)

theorem active_clean {s : Labels J} {x : Ink J} (h : (active σ o).toPage.clean s x) :
    uncut x ∧ ∀ j, chosen (o j) (fan x j) = s j :=
  ⟨fun j => ((tight_iff _ _ _).mp ⟨h.1.2 j,h.2 j⟩).1,
   fun j => ((tight_iff _ _ _).mp ⟨h.1.2 j,h.2 j⟩).2⟩

theorem change_none (b : Bool) (q : Empty → Bool) (f : Labels Empty → Bit) (s : Labels Empty) :
    changes b q f s = 0 := changes_zero _ _ _ _ (fun i => isEmptyElim i)

end Polygon
end Positive
