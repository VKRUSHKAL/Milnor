import Positive.Promotions

/-!
# Reversible choices of an end

A matching is data. In a union of disjoint pieces we keep the partner
on its own piece. Only an elementary disk uses the evenness of the
set of local repairs to obtain a pairing. At an unchanged crossing
the partner will be the same crossing on the other cut.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Positive.SaddlePath

variable {I J : Type}

/-- At a free crossing, changing the page label to b makes the piece fit. -/
def Offer [DecidableEq I] (b : Bool) (free : I → Bool) (s : Labels I)
    (ok : Labels I → Prop) (i : I) : Prop :=
  free i = true ∧ s i ≠ b ∧ ok (toggle i s)

/-- A pairing on the legal elements. The total function is only used
where the predicate holds. -/
structure Partners (p : I → Prop) where
  mate : I → I
  legal : ∀ i, p i → p (mate i)
  different : ∀ i, p i → mate i ≠ i
  back : ∀ i, p i → mate (mate i) = i

namespace Partners
variable {p : I → Prop} {q : J → Prop}

/-- Transport a local pairing by the given identification of ends. -/
def reindex (D : Partners p) (e : I ≃ J) (h : ∀ i, p i ↔ q (e i)) : Partners q where
  mate j := e (D.mate (e.symm j))
  legal j hj := (h _).mp (D.legal _ ((h _).mpr (by simpa using hj)))
  different j hj eq := D.different (e.symm j) ((h _).mpr (by simpa using hj))
    (e.injective (by simpa using eq))
  back j hj := by
    rw [e.symm_apply_apply, D.back _ ((h _).mpr (by simpa using hj)), e.apply_symm_apply]

/-- Unaffected tests are constant throughout an exchange. -/
def provided (D : Partners p) (r : Prop) : Partners (fun i => p i ∧ r) where
  mate := D.mate
  legal i h := ⟨D.legal i h.1,h.2⟩
  different i h := D.different i h.1
  back i h := D.back i h.1

/-- No mate can cross from one piece to the other. -/
def join (D : Partners p) (E : Partners q) : Partners (Sum.elim p q) where
  mate := Sum.map D.mate E.mate
  legal := by
    rintro (i | j) h
    · exact D.legal i h
    · exact E.legal j h
  different := by
    rintro (i | j) h e
    · exact D.different i h (Sum.inl.inj e)
    · exact E.different j h (Sum.inr.inj e)
  back := by
    rintro (i | j) h
    · exact congrArg Sum.inl (D.back i h)
    · exact congrArg Sum.inr (E.back j h)

def ofEmpty [IsEmpty I] (p : I → Prop) : Partners p where
  mate := id
  legal := fun i => isEmptyElim i
  different := fun i => isEmptyElim i
  back := fun i => isEmptyElim i

/-- A clear boundary supplies no offers. Discard it without changing
any internal partner. -/
def internal (D : Partners (Sum.elim p q)) (h : ∀ j, ¬ q j) : Partners p := by
  let f (i : I) := Sum.elim id (fun _ => i) (D.mate (.inl i))
  have eq (i : I) (hi : p i) : D.mate (.inl i) = .inl (f i) := by
    have v := D.legal (.inl i) hi
    unfold f
    cases e : D.mate (.inl i) with
    | inl k => rfl
    | inr j => rw [e] at v; exact (h j v).elim
  have good (i : I) (hi : p i) : p (f i) := by
    have v := D.legal (.inl i) hi
    rw [eq i hi] at v
    exact v
  refine ⟨f,good,?_,?_⟩
  · intro i hi e
    exact D.different (.inl i) hi ((eq i hi).trans (congrArg Sum.inl e))
  · intro i hi
    have k := D.back (.inl i) hi
    rw [eq i hi,eq _ (good i hi)] at k
    exact Sum.inl.inj k

/-- Two copies of a finite set are paired by flipping the copy bit.
This constructor is applied solely to the admissible additions in
one elementary disk. -/
private def byPairs [Fintype I] (p : I → Prop) (h : 2 ∣ number p) : Partners p := by
  let n := number p / 2
  have card : Fintype.card (Subtype p) = Fintype.card (Bool × Fin n) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.mul_div_cancel' h).symm
  let e := Fintype.equivOfCardEq card
  let flip : Bool × Fin n → Bool × Fin n := fun z => (!z.1,z.2)
  let g (x : Subtype p) := e.symm (flip (e x))
  have twice (x : Subtype p) : g (g x) = x := by simp [g,flip]
  have diff (x : Subtype p) : g x ≠ x := by
    intro eq
    have v : !(e x).1 = (e x).1 := by
      simpa [g,flip] using congrArg (fun y => (e y).1) eq
    cases hv : (e x).1 <;> simp [hv] at v
  let f (i : I) := if hi : p i then (g ⟨i,hi⟩).val else i
  have val (i : I) (hi : p i) : f i = (g ⟨i,hi⟩).val := dif_pos hi
  have good (i : I) (hi : p i) : p (f i) := (val i hi).symm ▸ (g ⟨i,hi⟩).property
  refine ⟨f,good,?_,?_⟩
  · intro i hi eq
    exact diff ⟨i,hi⟩ (Subtype.ext ((val i hi).symm.trans eq))
  · intro i hi
    rw [val i hi,val _ (g _).property]
    exact congrArg Subtype.val (twice ⟨i,hi⟩)

private theorem cast_number [Fintype I] (P : I → Prop) :
    (number P : Bit) = ∑ i, flag (P i) := by
  rw [number,Fintype.card_subtype]
  simp only [flag,Finset.sum_boole]

private theorem flags [DecidableEq I] (b : Bool) (q : I → Bool) (s : Labels I)
    (f : Labels I → Prop) (i : I) :
    flag (Offer b q s f i) = change b q i (fun x => flag (f x)) s := by
  by_cases hi : q i = true ∧ s i ≠ b
  · simp [Offer,hi.1,hi.2,change]
  · simp only [Offer,← and_assoc,change,if_neg hi,flag_of_not (not_and_of_not_left _ hi)]

/-- The two page directions give opposite conventions on inward
labels. Equal parities on the two sides pair the set of possible
additions in this disk, including pairs on the same side. -/
def onDisk [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (q : I → Bool) (r : J → Bool) (s : Labels I) (t : Labels J)
    (u : Labels I → Prop) (v : Labels J → Prop)
    (h : changes true q (fun x => flag (u x)) s =
      changes false r (fun x => flag (v x)) t) :
    Partners (Sum.elim (Offer true q s u) (Offer false r t v)) := by
  apply byPairs
  apply (Fin.natCast_eq_zero (n := 2)).mp
  change (number _ : Bit) = 0
  rw [cast_number,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,flags]
  unfold changes at h
  rw [h,bit_twice]

end Partners
end Positive.SaddlePath
