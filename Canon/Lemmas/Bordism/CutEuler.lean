import Canon.Lemmas.Bordism.CylinderSlicing

/-!
# Counting components and genera in a sliced bordism

An independent derivation of the identity used to read off the Euler
characteristic of a smooth filling from its Morse movie. Cut just above
one critical point at a time. A component with no outgoing circle is a
cap. Every other component accounts for one outgoing circle before
splittings are counted. Sewing subtracts one from the sum of the
numbers of components minus the genera for each sewn circle.

The collar identifications in `components_of_slab`, the identification
of the last slab and parts of the induction on levels are adapted from
Quantum topology in Lean, Canon/Lemmas/Bordism/MorseStateSum.lean,
copyright 2026 Anthropic PBC, Apache-2.0. See the distribution notice.
Only topological lemmas and counting are used here.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Classical
open Set Function

noncomputable section
namespace BordismB
variable {M N P : ClosedOrientedManifold 1}

/-- Sum of `1 - genus` over the components. -/
def cutCount (W : BordismB M N) : ℤ :=
  Fintype.card (ConnectedComponents W.carrier) -
    (∑ c : ConnectedComponents W.carrier, W.genus c : ℕ)

private theorem sum_cards_of_fibres {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) : ∑ b : B, Fintype.card {a // f a = b} = Fintype.card A := by
  simp only [Fintype.card_subtype, Finset.card_eq_sum_ones]
  rw [Finset.sum_fiberwise]
  simp

/-- Summing the component version of the topological genus gluing formula. -/
theorem cutCount_glue {E : BordismB M N} {V : BordismB N P} {X : BordismB M P}
    {j : E.carrier → X.carrier} {k : V.carrier → X.carrier} (h : IsGluing E V X j k) :
    cutCount X = cutCount E + cutCount V - Fintype.card (ConnectedComponents N.carrier) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun c _ => genus_glue h (hasGenus E) (hasGenus V) c)
  simp only [Finset.sum_add_distrib] at he
  rw [sum_cards_of_fibres h.compMap, Fintype.card_sum, Finset.sum_fiberwise,
    Fintype.sum_sum_type, sum_cards_of_fibres (fun e => h.compMap (.inl (E.compOut e)))] at he
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at he
  unfold cutCount
  omega

namespace AdaptedMorseFunction.Slicing

variable {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- Each component meets an end. Take the union to count components once
even when several circles of either end meet the same component. -/
theorem components_of_slab {i : Fin s.slabs} {L L' : ClosedOrientedManifold 1} (E : BordismB L L')
    {κ : E.carrier → W.carrier} (hκ : Continuous κ) (hκi : Injective κ)
    (e : Fin (s.count i.castSucc) ≃ ConnectedComponents L.carrier)
    (e' : Fin (s.count i.succ) ≃ ConnectedComponents L'.carrier)
    (hslab : s.slab i = range κ)
    (hcirc : ∀ a, s.circle i.castSucc a =
      κ '' (E.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e a}))
    (hcirc' : ∀ b, s.circle i.succ b =
      κ '' (E.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = e' b}))
    (hcover : ∀ K : ConnectedComponents E.carrier, K ∈ range E.compIn ∪ range E.compOut) :
    (range (s.incoming i) ∪ range (s.outgoing i)).ncard =
      Fintype.card (ConnectedComponents E.carrier) := by
  have hind : Topology.IsInducing κ := (hκ.isClosedEmbedding hκi).isInducing
  have h1 : ∀ a, s.incoming i a = κ '' (ConnectedComponents.mk ⁻¹' {E.compIn (e a)}) := by
    intro a
    rw [incoming, hslab, hcirc]
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (e a)
    refine morseOperator.componentsMeeting_range_image hind
      ⟨E.inCollar (Manifold.halfLineMk 0, y), (Manifold.halfLineMk 0, y),
        ⟨(halfLine_coord_eq_zero_iff _).2 rfl, hy⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz0, hzK⟩, rfl⟩
    have hz : z = (Manifold.halfLineMk 0, z.2) :=
      Prod.ext ((halfLine_coord_eq_zero_iff _).1 hz0) rfl
    rw [← hzK, hz]
    rfl
  have h2 : ∀ b, s.outgoing i b = κ '' (ConnectedComponents.mk ⁻¹' {E.compOut (e' b)}) := by
    intro b
    rw [outgoing, hslab, hcirc']
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (e' b)
    refine morseOperator.componentsMeeting_range_image hind
      ⟨E.outCollar (Manifold.halfLineMk 0, y), (Manifold.halfLineMk 0, y),
        ⟨(halfLine_coord_eq_zero_iff _).2 rfl, hy⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz0, hzK⟩, rfl⟩
    have hz : z = (Manifold.halfLineMk 0, z.2) :=
      Prod.ext ((halfLine_coord_eq_zero_iff _).1 hz0) rfl
    rw [← hzK, hz]
    rfl
  have hU : range (s.incoming i) ∪ range (s.outgoing i) =
      range (fun K : ConnectedComponents E.carrier => κ '' (ConnectedComponents.mk ⁻¹' {K})) := by
    ext Y
    constructor
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨E.compIn (e a), (h1 a).symm⟩
      · exact ⟨E.compOut (e' b), (h2 b).symm⟩
    · rintro ⟨K, rfl⟩
      rcases hcover K with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨e.symm a, by rw [h1, e.apply_symm_apply]⟩
      · exact Or.inr ⟨e'.symm b, by rw [h2, e'.apply_symm_apply]⟩
  rw [hU, Set.ncard_range_of_injective (injective_image_preimage_mk hκi),
    Nat.card_eq_fintype_card]

/-- A slab with no handles contributes its number of caps minus its
number of splittings after the top circles are deducted. -/
theorem slab_cutCount {i : Fin s.slabs} {L L' : ClosedOrientedManifold 1} (E : BordismB L L')
    (hgen : ∀ K, genus E K = 0)
    (hcard : (range (s.incoming i) ∪ range (s.outgoing i)).ncard =
      Fintype.card (ConnectedComponents E.carrier)) :
    (s.closedCount i : ℤ) - s.splitCount i = cutCount E - s.count i.succ := by
  have hle : (range (s.outgoing i)).ncard ≤ s.count i.succ := by
    rw [← image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp [Nat.card_eq_fintype_card])
  rw [← Set.ncard_sdiff_add_ncard _ _ (finite_range _) (finite_range _)] at hcard
  unfold closedCount splitCount cutCount
  simp only [hgen, Finset.sum_const_zero, Nat.cast_zero, sub_zero]
  omega

/-- Sum of caps minus splittings strictly above a given cut. -/
def upperCount (i : Fin (s.slabs + 1)) : ℤ :=
  ∑ j : Fin s.slabs, if i.val ≤ j.val then (s.closedCount j : ℤ) - s.splitCount j else 0

theorem upperCount_last : s.upperCount (Fin.last s.slabs) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  exact if_neg (not_le.mpr j.isLt)

theorem upperCount_step (i : Fin s.slabs) :
    s.upperCount i.castSucc =
      ((s.closedCount i : ℤ) - s.splitCount i) + s.upperCount i.succ := by
  let a := fun j : Fin s.slabs => (s.closedCount j : ℤ) - s.splitCount j
  have hi : (∑ j : Fin s.slabs, if i = j then a j else 0) = a i := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  change _ = a i + _
  rw [← hi, upperCount, upperCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [a]
  · rw [if_neg h, zero_add]
    have he : (i.castSucc.val ≤ j.val) ↔ (i.succ.val ≤ j.val) := by
      change i.val ≤ j.val ↔ i.val + 1 ≤ j.val
      omega
    simp only [he]

variable {s}

/-- The very last slab may also be a product, with no critical point. -/
theorem IsUpperPart.cutCount_last {i : Fin s.slabs}
    (htop : i.succ = Fin.last s.slabs) {L : ClosedOrientedManifold 1} {V : BordismB L N}
    {ι : V.carrier → W.carrier} {e : Fin (s.count i.castSucc) ≃ ConnectedComponents L.carrier}
    (h : s.IsUpperPart i.castSucc V ι e) :
    s.upperCount i.castSucc = cutCount V - q := by
  have hlev : s.level i.succ = 1 := by
    rw [htop]
    exact s.level_last
  have hslab : s.slab i = range ι := by
    rw [h.range_eq]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hlev ▸ (f.mem_Icc x).2⟩⟩
  have hIoo : ∀ z : V.carrier, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun (ι z) →
      f.toFun (ι z) ∈ Ioo (s.level i.castSucc) (s.level i.succ) := fun z hz =>
    ⟨lt_of_le_of_ne (h.level_le z) (s.regular _ hz _).symm,
      lt_of_le_of_ne (hlev ▸ (f.mem_Icc _).2) (s.regular _ hz _)⟩
  have hsub : (criticalSet V (f.toFun ∘ ι)).Subsingleton := by
    intro x hx y hy
    have hx' := h.isCriticalPoint_apply hx
    have hy' := h.isCriticalPoint_apply hy
    rcases s.existsUnique_critical i with hu | ⟨-, hnone⟩
    · exact h.injective (hu.unique ⟨hx', hIoo x hx'⟩ ⟨hy', hIoo y hy'⟩)
    · exact absurd hx' (hnone _)
  obtain ⟨hgen, hcov⟩ := h.isMorseOn.isGenusZero_of_subsingleton hsub
  have hcirc' : ∀ b, s.circle i.succ b = ι '' (V.outCollar '' {z | z.1.1 0 = 0 ∧
      ConnectedComponents.mk z.2 = ((finCongr (congrArg s.count htop)).trans s.outEquiv) b}) := by
    intro b
    rw [s.circle_eq_of_eq_last _ htop b]
    exact (image_image_collar_zero h.apply_outCollar fun y => ConnectedComponents.mk y =
      ((finCongr (congrArg s.count htop)).trans s.outEquiv) b).symm
  have hc := s.components_of_slab (i := i) V h.continuous h.injective e
    ((finCongr (congrArg s.count htop)).trans s.outEquiv) hslab h.circle_eq hcirc' hcov
  have hs := s.slab_cutCount V (hgen genusData) hc
  rw [s.upperCount_step, hs, htop, s.count_last, s.upperCount_last, add_zero]

/-- Induction from the top. The number of circles deducted for a slab
is just the correction in the gluing formula along its upper boundary. -/
theorem IsUpperPart.cutCount_eq {i : Fin (s.slabs + 1)} (hi : i ≠ Fin.last s.slabs)
    {L : ClosedOrientedManifold 1} {V : BordismB L N} {ι : V.carrier → W.carrier}
    {e : Fin (s.count i) ≃ ConnectedComponents L.carrier} (h : s.IsUpperPart i V ι e) :
    s.upperCount i = cutCount V - q := by
  induction i using Fin.reverseInduction generalizing L with
  | last => exact absurd rfl hi
  | cast i ih =>
    by_cases htop : i.succ = Fin.last s.slabs
    · exact h.cutCount_last htop
    obtain ⟨L', E, V', j₁, j₂, e', hglue, -, ⟨hgen, hcov⟩, hup, hslab, hcirc, hcirc'⟩ :=
      h.exists_isGluing htop
    have hc := s.components_of_slab (i := i) E (h.continuous.comp hglue.continuous_left)
      (h.injective.comp hglue.injective_left) e e' hslab hcirc hcirc' hcov
    have hs := s.slab_cutCount E (hgen genusData) hc
    rw [s.upperCount_step, hs, ih htop hup, cutCount_glue hglue, ← Fintype.card_congr e',
      Fintype.card_fin]
    omega

variable (s)

/-- Normalize the collars without changing the incidence of the level
circles or the components of any slab. Then sum the gluing formula. -/
theorem geometric_caps_splits :
    ∑ i, s.closedCount i + q + ∑ c : ConnectedComponents W.carrier, genus W c =
      Fintype.card (ConnectedComponents W.carrier) + ∑ i, s.splitCount i := by
  obtain ⟨g, hg, hcrit, hval, hle⟩ := s.exists_isMorseOn_le_iff
  let t := s.transfer g hcrit hval hle
  have he := (t.isUpperPart_zero hg).cutCount_eq t.zero_ne_last
  have hc : ∀ i : Fin s.slabs, t.closedCount i = s.closedCount i := by
    intro i
    unfold closedCount
    rw [show t.incoming i = _ from s.transfer_incoming g hcrit hval hle i,
      show t.outgoing i = _ from s.transfer_outgoing g hcrit hval hle i]
    rfl
  have hs : ∀ i : Fin s.slabs, t.splitCount i = s.splitCount i := by
    intro i
    unfold splitCount
    rw [show t.outgoing i = _ from s.transfer_outgoing g hcrit hval hle i]
    rfl
  have hw : t.upperCount 0 =
      (↑(∑ i, s.closedCount i : ℕ) : ℤ) - ↑(∑ i, s.splitCount i : ℕ) := by
    rw [upperCount, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (if_pos (show (0 : Fin (t.slabs + 1)).val ≤ i.val from Nat.zero_le _)).trans
      (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (hc i) (hs i))
  rw [hw, cutCount] at he
  omega

end AdaptedMorseFunction.Slicing
end BordismB
