import Positive.Choose
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Selecting a resolution by counting marked ends

A flag of the first kind marks the unique 1 on the chosen interval.
A flag of the second kind marks one of the two ends of the interval
carrying 11. Erasing the marked 1 gives a complete assignment μ.
The chain identities are included for comparison. The proof below
uses the cardinality and the fibres of this erasure map directly.

The only choices used are the local pairings of possible completions
already furnished by the elementary disk calculations. The proof never
follows a path. All parity sums are in ZMod 2.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Positive Positive.SaddlePath

namespace ParityComparison

theorem countBits {T : Type} [Fintype T] (P : T → Prop) :
    (number P : Bit) = ∑ t : T, flag (P t) := by
  rw [number, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : P t <;> simp [flag,h]

namespace Chain
variable {I : Type} [Fintype I] [DecidableEq I] {q : I → Bool} {A : Word I → Prop}

/-- The ends away from x, counted before reducing modulo two. -/
abbrev End (q : I → Bool) (A : Word I → Prop) := {z : SaddlePath.Flag I // Valid q A z}

/-- The ends at x correspond to the ordinary states. -/
def atX (z : End q A) : Prop := z.val.2 = none

/-- Boundary evaluated against an arbitrary test function on vertices.
The point x is none. A second-kind labelling occurs twice, once at
each mark, with neither marked end at x. -/
def boundary (A : Word I → Prop) (h : Free q) (f : Option (Word I) → Bit) : Bit :=
  ∑ z : End q A, (flag (atX z) * f none + f (some (SaddlePath.erase (first q h) z.val)))

/-- All ends away from x cancel within their own erased assignment. -/
theorem cancel (D : ∀ x, Partners (Addable q A x)) (h : Free q)
    (f : Word I → Bit) :
    (∑ z : End q A, f (SaddlePath.erase (first q h) z.val)) = 0 := by
  let e := first q h
  let μ := fun z : End q A => SaddlePath.erase e z.val
  let p := fun z : End q A => pivot e z.val
  let r := fun z : End q A => (D (μ z)).mate (p z)
  have can (z : End q A) : Addable q A (μ z) (p z) := (lower z.property h).2.1
  have add (z : End q A) := raise (h := h) (lower z.property h).1
    ((D (μ z)).legal _ (can z))
  let g := fun z : End q A => (⟨promote e (μ z) (r z), (add z).1⟩ : End q A)
  have same (z : End q A) : μ (g z) = μ z := (add z).2.1
  have mark (z : End q A) : p (g z) = r z := (add z).2.2
  change (∑ z : End q A, f (μ z)) = 0
  apply Finset.sum_involution (fun z _ => g z)
  · intro z _
    rw [same, bit_twice]
  · intro z _ _ eq
    exact (D (μ z)).different _ (can z) ((mark z).symm.trans (congrArg p eq))
  · intro z _
    exact Finset.mem_univ _
  · intro z _
    have back : r (g z) = p z := by
      change (D (μ (g z))).mate (p (g z)) = _
      rw [same, mark]
      exact (D (μ z)).back _ (can z)
    apply Subtype.ext
    change promote e (μ (g z)) (r (g z)) = z.val
    rw [same, back]
    exact (lower z.property h).2.2

/-- The chain has boundary N[x]. -/
theorem boundary_eq (D : ∀ x, Partners (Addable q A x)) (h : Free q)
    (f : Option (Word I) → Bit) :
    boundary A h f = (number (@atX I _ _ q A) : Bit) * f none := by
  rw [boundary, Finset.sum_add_distrib, cancel D h (fun μ => f (some μ)), add_zero,
    countBits, Finset.sum_mul]

/-- With the constant function 1 every interval contributes twice.
The two ends of a second-kind labelling are interchanged by other. -/
theorem augmentation (A : Word I → Prop) (h : Free q) :
    boundary A h (fun _ => 1) = 0 := by
  let rev : End q A → End q A := fun z => by
    rcases z with ⟨⟨x,_|p⟩,hs,ha⟩
    · exact ⟨(x,none),hs,ha⟩
    · exact ⟨(x,some (other p)),marked_iff.mp hs,ha⟩
  unfold boundary
  apply Finset.sum_involution (fun z _ => rev z)
  · rintro ⟨⟨x,_|p⟩,hs,ha⟩ _ <;> simp [rev,atX,flag]
  · rintro ⟨⟨x,_|p⟩,hs,ha⟩ _ hn eq
    · exact hn (by simp [flag,atX])
    · exact other_ne p (Option.some.inj (congrArg (fun z : End q A => z.val.2) eq))
  · intro z _
    exact Finset.mem_univ _
  · rintro ⟨⟨x,_|p⟩,hs,ha⟩ _ <;> apply Subtype.ext <;> simp [rev]

/-- The number in the fibre over one complete erased labelling μ is even.
The involution in cancel acts within the fibre. No choices of partners
at successive vertices are needed. -/
theorem even_fibre (D : ∀ x, Partners (Addable q A x)) (h : Free q) (μ : Word I) :
    Even (number (fun z : End q A => SaddlePath.erase (first q h) z.val = μ)) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [countBits]
  exact cancel D h (fun ν => flag (ν = μ))

/-- Unmarked second-kind labellings. The interval carrying 11 is part of
the record. Its false end is used as a representative, since either end
is a valid mark by marked_iff. -/
def second (q : I → Bool) (A : Word I → Prop) (r : Word I × I) : Prop :=
  Valid q A (r.1, some (r.2,false))

private theorem eitherEnd (q : I → Bool) (A : Word I → Prop)
    (x : Word I) (i : I) (b : Bool) :
    Valid q A (x,some (i,b)) ↔ second q A (x,i) := by
  cases b
  · exact Iff.rfl
  · exact and_congr (marked_iff (q := q) (x := x) (p := (i,false))).symm Iff.rfl

/-- The first kind contributes once, the second kind twice. -/
def unmark (q : I → Bool) (A : Word I → Prop) :
    End q A ≃ ({z : End q A // atX z} ⊕ (Bool × {r // second q A r})) where
  toFun := by
    rintro ⟨⟨x,_|⟨i,b⟩⟩,hz⟩
    · exact .inl ⟨⟨(x,none),hz⟩,rfl⟩
    · exact .inr (b,⟨(x,i),(eitherEnd q A x i b).mp hz⟩)
  invFun
    | .inl z => z.val
    | .inr (b,⟨(x,i),h⟩) => ⟨(x,some (i,b)),(eitherEnd q A x i b).mpr h⟩
  left_inv := by
    rintro ⟨⟨x,_|⟨i,b⟩⟩,h⟩ <;> rfl
  right_inv := by
    rintro (⟨⟨⟨x,_|p⟩,h⟩,hn⟩|⟨b,⟨⟨x,i⟩,h⟩⟩)
    · rfl
    · exfalso
      exact (Option.some_ne_none p) hn
    · rfl

theorem marked_count (q : I → Bool) (A : Word I → Prop) :
    Fintype.card (End q A) =
      number (@atX I _ _ q A) + 2 * number (second q A) := by
  rw [Fintype.card_congr (unmark q A), Fintype.card_sum,
      Fintype.card_prod, Fintype.card_bool]
  rfl

private theorem card_eq_number {T : Type} [Fintype T] (p : T → Prop) [Fintype {x // p x}] :
    Fintype.card {x // p x} = number p := by
  unfold number
  exact congrArg (@Fintype.card {x // p x}) (Subsingleton.elim _ _)

/-- Direct marked-end proof. The sum over marks counts the fibres
modulo two and hence vanishes. Subtract the duplicated marks. -/
theorem even_ordinary (D : ∀ x, Partners (Addable q A x)) (h : Free q) :
    Even (number (@atX I _ _ q A)) := by
  have total : (Fintype.card (End q A) : Bit) = 0 := by
    let forget := fun z : End q A => SaddlePath.erase (first q h) z.val
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv forget), Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [card_eq_number]
    exact ZMod.natCast_eq_zero_iff_even.mpr (even_fibre D h μ)
  rw [marked_count, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : Bit) = 0 by decide,
      zero_mul, add_zero] at total
  exact ZMod.natCast_eq_zero_iff_even.mp total

end Chain

open Positive.Resolution
variable {X : Page} {R : Resolution X} {s : X.State} {u : X.Signs} {k : ℤ}

/-- Ordinary states in this very movie are precisely the endpoints at x. -/
def ordinary (W : R.Wiring) (s : X.State) (u : X.Signs) (a : R.Inside) :
    {z : Chain.End (W.free a) (W.allowed s u a) // Chain.atX z} ≃
      {l : R.L // R.accepts l s (a,u)} where
  toFun := by
    rintro ⟨⟨⟨x,_|p⟩,hs,ha⟩,h⟩
    · exact ⟨W.recover x, (W.recover_ok hs).mp ha⟩
    · exfalso
      exact (Option.some_ne_none p) h
  invFun := fun l =>
    ⟨⟨(SaddlePath.diag (W.encode l.val),none), complete _, (W.agree l.val s (a,u)).mpr l.property⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x,_|p⟩,hs,ha⟩,h⟩
    · apply Subtype.ext
      apply Subtype.ext
      have hx : Complementary x := hs
      change (SaddlePath.diag (W.encode (W.recover x)),none) = (x,none)
      rw [Wiring.recover, W.encode.apply_symm_apply, restore hx]
    · exfalso
      exact (Option.some_ne_none p) h
  right_inv := by
    rintro ⟨l,hl⟩
    apply Subtype.ext
    change W.recover (SaddlePath.diag (W.encode l)) = l
    exact W.recover_diag _

/-- Lemma 4.7 for a fixed assignment on the cut movie. -/
theorem fixed_arrows (W : R.Wiring) (hu : X.clear u) (a : R.Inside)
    (hf : Free (W.free a)) :
    Even (number (fun l => R.accepts l s (a,u))) := by
  rw [← number_equiv (ordinary W s u a)]
  exact Chain.even_ordinary (W.exchange s u hu a) hf

/-- Fix the arrows first. The only surviving pairs pass through every
original strand, and connectedness has already given their count. -/
theorem count_by_arrows (h : R.Built k) (hu : X.clear u) (hc : R.count s u = 1) :
    (∑ a : R.Inside, ∑ l : R.L, flag (R.accepts l s (a,u))) = 1 := by
  obtain ⟨W⟩ := h.wired
  have ref : (number (R.reference s u) : Bit) = 1 := by
    rw [← count_eq, hc, Nat.cast_one]
  rw [countBits, Fintype.sum_prod_type] at ref
  rw [← ref]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases h₀ : R.through a
  · simp only [reference, h₀, true_and]
  · have hf : Free (W.free a) := by
      by_contra none
      apply h₀
      rw [W.straight]
      intro i
      exact Bool.eq_false_iff.mpr (fun hi => none ⟨i,hi⟩)
    have even := fixed_arrows (s := s) W hu a hf
    rw [← countBits, ZMod.natCast_eq_zero_iff_even.mpr even]
    exact (Finset.sum_eq_zero (fun l _ => flag_of_not (fun hp => h₀ hp.1))).symm

end ParityComparison

/- Fixed-boundary form of Lemma 4.3. The next equivalence and its cardinality
   proof are reused from PositiveGenus/audit/ClosedCount.lean. They work
   unchanged in the newer SaddleGenus sewing model. -/
namespace Positive.Resolution
variable {X : Page} (R : Resolution X) (z : R.L) (s : X.State)

/-- A closed component contains no arc of the outside diagram. -/
abbrev ClosedPiece := {t : (R.sewing z s).Piece // ∀ j : X.A, R.part z s (.inr j) ≠ t}

private def extendInside (c : Paint (R.ClosedPiece z s)) : Paint (R.sewing z s).Piece :=
  fun t => if h : ∀ j : X.A, R.part z s (.inr j) ≠ t then c ⟨t,h⟩ else 0

private theorem extendOutside (c : Paint (R.ClosedPiece z s)) (j : X.A) :
    R.extendInside z s c (R.part z s (.inr j)) = 0 := by
  exact dif_neg (fun e => e j rfl)

private theorem extendAt (c : Paint (R.ClosedPiece z s)) (t : R.ClosedPiece z s) :
    R.extendInside z s c t.val = c t := by
  exact dif_pos t.property

variable {R z s} {u : X.Signs} {a : R.Inside}

/-- The free bits on the closed pieces give precisely all allowed
interior assignments with the specified exterior. -/
def independentFlips (ha : R.accepts z s (a,u)) :
    Paint (R.ClosedPiece z s) ≃ {b : R.Inside // R.accepts z s (b,u)} := by
  let x := joinSigns (a,u)
  let S := R.sewing z s
  have hx : asOne (R.accepts z s) x := ha
  let adjust (c : Paint (R.ClosedPiece z s)) (i : R.A) :=
    a i + R.extendInside z s c (R.part z s (.inl i))
  have heq (c : Paint (R.ClosedPiece z s)) :
      x + R.extendInside z s c ∘ S.piece = joinSigns (adjust c,u) := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
      change u j + R.extendInside z s c (R.part z s (.inr j)) = u j
      rw [R.extendOutside, add_zero]
  have ok (c : Paint (R.ClosedPiece z s)) : R.accepts z s (adjust c,u) := by
    have h := (S.reverse hx _).mpr (S.constant (R.extendInside z s c))
    rw [heq] at h
    exact h
  refine Equiv.ofBijective (fun c => ⟨adjust c,ok c⟩) ⟨?_,?_⟩
  · intro c d eq
    have e : adjust c = adjust d := congrArg Subtype.val eq
    have ee : R.extendInside z s c ∘ S.piece = R.extendInside z s d ∘ S.piece := by
      apply add_left_cancel (a := x)
      rw [heq,heq,e]
    funext t
    rw [← R.extendAt z s c t,← R.extendAt z s d t]
    obtain ⟨i,hi⟩ := Quotient.mk_surjective t.val
    change S.piece i = t.val at hi
    rw [← hi]
    exact congrFun ee i
  · rintro ⟨b,hb⟩
    have hy : asOne (R.accepts z s) (joinSigns (b,u)) := hb
    obtain ⟨d,he⟩ := (S.assignments hx).surjective ⟨_,hy⟩
    have hd : x + d ∘ S.piece = joinSigns (b,u) := congrArg Subtype.val he
    have outside (j : X.A) : d (R.part z s (.inr j)) = 0 := by
      have e : u j + d (R.part z s (.inr j)) = u j := congrFun hd (.inr j)
      exact add_left_cancel (e.trans (add_zero _).symm)
    let c : Paint (R.ClosedPiece z s) := fun t => d t.val
    have hc : R.extendInside z s c = d := by
      funext t
      by_cases h : ∀ j : X.A, R.part z s (.inr j) ≠ t
      · exact R.extendAt z s c ⟨t,h⟩
      · push Not at h
        obtain ⟨j,rfl⟩ := h
        exact (R.extendOutside z s c j).trans (outside j).symm
    refine ⟨c, Subtype.ext ?_⟩
    change adjust c = b
    funext i
    change a i + R.extendInside z s c (R.part z s (.inl i)) = b i
    rw [hc]
    exact congrFun hd (.inl i)

/-- The exact count is 2^z if at least one extension exists. -/
theorem number_fixed_boundary (ha : R.accepts z s (a,u)) :
    number (fun b : R.Inside => R.accepts z s (b,u)) =
      2 ^ Nat.card (R.ClosedPiece z s) := by
  let _ := Fintype.ofFinite (R.ClosedPiece z s)
  rw [number,← Fintype.card_congr (independentFlips ha),Nat.card_eq_fintype_card]
  simp [Paint,ZMod.card]

end Positive.Resolution

namespace ParityComparison
open Positive.Resolution
variable {X : Page} {R : Resolution X} {s : X.State} {u : X.Signs} {k : ℤ}

/-- A state contributes if it has compatible arrows AND reaches the boundary
on every component. It is important to impose both conditions. -/
def Good (R : Resolution X) (s : X.State) (u : X.Signs) (l : R.L) : Prop :=
  (∃ a, R.accepts l s (a,u)) ∧ R.Reaches l s

/-- Lemma 4.3 with the boundary fixed, reduced modulo two. -/
theorem count_by_state (R : Resolution X) (s : X.State) (u : X.Signs) (l : R.L) :
    (∑ a : R.Inside, flag (R.accepts l s (a,u))) = flag (Good R s u l) := by
  by_cases ex : ∃ a, R.accepts l s (a,u)
  · obtain ⟨a,ha⟩ := ex
    rw [← countBits, number_fixed_boundary ha]
    by_cases hit : R.Reaches l s
    · have empty : IsEmpty (R.ClosedPiece l s) := by
        constructor
        intro c
        obtain ⟨i,hi⟩ := Quotient.mk_surjective c.val
        obtain ⟨j,hj⟩ := hit i
        exact c.property j (hj.symm.trans hi)
      have z : Nat.card (R.ClosedPiece l s) = 0 := by simp
      rw [z, pow_zero, Nat.cast_one]
      exact (flag_of (show Good R s u l from ⟨⟨a,ha⟩,hit⟩)).symm
    · rw [flag_of_not (show ¬ Good R s u l from fun z => hit z.2)]
      unfold Reaches at hit
      push Not at hit
      obtain ⟨i,hi⟩ := hit
      have nonempty : Nonempty (R.ClosedPiece l s) :=
        ⟨⟨R.part l s i, fun j e => hi j e.symm⟩⟩
      rw [Nat.cast_pow, show ((2 : ℕ) : Bit) = 0 by decide, zero_pow Nat.card_pos.ne']
  · rw [flag_of_not (show ¬ Good R s u l from fun z => ex z.1)]
    exact Finset.sum_eq_zero fun a _ => flag_of_not (fun ha => ex ⟨a,ha⟩)

/-- The corrected oddness assertion in Section 4. -/
theorem odd_good (h : R.Built k) (hu : X.clear u) (hc : R.count s u = 1) :
    Odd (number (Good R s u)) := by
  apply ZMod.natCast_eq_one_iff_odd.mp
  rw [countBits]
  have total := count_by_arrows h hu hc
  rw [Finset.sum_comm] at total
  simp_rw [count_by_state] at total
  exact total

/-- The same resolution that survives the two counts gives the estimate. -/
theorem estimate (h : R.Built k) (hu : X.clear u) (hc : R.count s u = 1)
    {r : ℕ} (hr : number (X.fits s) = 2^r) :
    ∃ l, Good R s u l ∧ k ≤ (R.components l s : ℤ) ∧ R.components l s ≤ r := by
  have pos : 0 < number (Good R s u) := by
    obtain ⟨n,hn⟩ := odd_good h hu hc
    omega
  obtain ⟨⟨l,hg⟩⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨a,ha⟩ := hg.1
  have both := hg.2.estimate h ha hr
  rw [h.characteristic] at both
  exact ⟨l,hg,both⟩

#print axioms Chain.even_fibre
#print axioms Chain.marked_count
#print axioms Chain.boundary_eq
#print axioms Chain.augmentation
#print axioms odd_good
#print axioms estimate
end ParityComparison
