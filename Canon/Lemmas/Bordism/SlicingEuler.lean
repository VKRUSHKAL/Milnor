/-
Quantum topology in Lean, copyright 2026 Anthropic PBC, Apache-2.0.
Modified for the saddle path proof. The first proof uses CutEuler.
The remaining proofs and the four theorem statements are unchanged.
-/
import Canon.Lemmas.Bordism.CutEuler

open scoped Manifold ContDiff TensorProduct
open Set Function PiTensorProduct

noncomputable section

namespace BordismB

namespace AdaptedMorseFunction.Slicing

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

theorem sum_closedCount_add_add_sum_genus :
    ∑ i, s.closedCount i + q + ∑ c : ConnectedComponents W.carrier, genus W c =
      Fintype.card (ConnectedComponents W.carrier) + ∑ i, s.splitCount i := by
  exact s.geometric_caps_splits

/-- **A slab without critical point.**  If the Morse function has no critical point, no
component of a slab is closed off by a cap, no circle splits, and the two levels of the slab have
the same number of circles. -/
theorem closedCount_eq_zero_of_forall_not_isNondegenerateCriticalPoint
    (hno : ∀ x, ¬ Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    s.closedCount i = 0 ∧ s.splitCount i = 0 ∧ s.count i.succ = s.count i.castSucc := by
  by_cases hW : Nonempty W.carrier
  · obtain ⟨x⟩ := hW
    have htriv := f.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint hno
    have h1 : s.slabs = 1 := by
      rcases s.existsUnique_critical i with ⟨y, ⟨hy, -⟩, -⟩ | ⟨h, -⟩
      · exact absurd (f.nondegenerate y hy) (hno y)
      · exact h
    have hi0 : i.castSucc = 0 := by
      ext
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_zero]
      omega
    have hi1 : i.succ = Fin.last s.slabs := by
      ext
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_last]
      omega
    have hcirc : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
    have hE : IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x
        (cylinder BordismB.circle) := by
      rw [hi0, hi1, s.level_zero, s.level_last]
      exact ⟨f.mem_Icc x, htriv x (f.mem_Icc x), fun y hy _ => htriv y hy⟩
    have h2 := splitCount_add_one_of_isElementaryBetween hE
    have h3 := s.count_succ_add_card i hE
    rw [card_connectedComponents_circle] at h2 h3
    exact ⟨closedCount_eq_zero_of_isElementaryBetween hE, by omega, by omega⟩
  · have hcount : ∀ j, s.count j = 0 := fun j => by
      by_contra hj
      obtain ⟨y, -⟩ := s.nonempty_circle j ⟨0, Nat.pos_of_ne_zero hj⟩
      exact hW ⟨y⟩
    have hin : range (s.incoming i) = ∅ := by
      rw [range_eq_empty_iff]
      exact ⟨fun d => absurd d.isLt (by have := hcount i.castSucc; omega)⟩
    refine ⟨?_, ?_, by rw [hcount, hcount]⟩
    · rw [closedCount, hin, empty_sdiff, ncard_empty]
    · have := hcount i.succ
      unfold splitCount
      omega

open Classical in
/-- **The Euler characteristic of a Morse decomposition.**  In a slicing of a Morse function
adapted to a two-dimensional bordism with `p` incoming and `q` outgoing circles, the number of
slabs with a critical point of index `0` or `2`, minus the number of slabs with a critical point
of index `1`, is the sum of `2 - 2 g` over the components, `g` the genus of the component, minus
`p + q`: the Euler characteristic of the surface. -/
theorem card_index_zero_add_card_index_two_sub :
    (Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0} : ℤ) +
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2} -
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1} =
    ∑ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ)) - p - q := by
  have htel := s.sum_count_succ_sub_count
  have hsum : (∑ i, (s.closedCount i : ℤ)) + q + ∑ c : ConnectedComponents W.carrier,
      (genus W c : ℤ) = Fintype.card (ConnectedComponents W.carrier) +
        ∑ i, (s.splitCount i : ℤ) := by
    exact_mod_cast s.sum_closedCount_add_add_sum_genus
  have hrhs : ∑ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ)) =
      2 * Fintype.card (ConnectedComponents W.carrier) -
        2 * ∑ c : ConnectedComponents W.carrier, (genus W c : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum]
    simp
    ring
  rw [hrhs]
  by_cases hc : ∃ x, Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x
  · choose k hk hcase using fun i => s.exists_morseIndex_slab hc i
    have hcard : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} =
        ∑ i : Fin s.slabs, if k i = j then 1 else 0 := by
      intro j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hj : k i = j
      · rw [if_pos hj, if_pos ((hk i j).2 hj.symm)]
      · rw [if_neg hj, if_neg fun h => hj ((hk i j).1 h).symm]
    have hslab : ∀ i, ((if k i = 0 then 1 else 0 : ℤ) + (if k i = 2 then 1 else 0) -
        (if k i = 1 then 1 else 0)) =
        ((s.count i.succ : ℤ) - s.count i.castSucc) +
          2 * ((s.closedCount i : ℤ) - s.splitCount i) := by
      intro i
      rcases hcase i with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3⟩ <;>
      · rw [h0, h2, h3]
        norm_num
        omega
    have hfinal : (∑ i, (if k i = 0 then 1 else 0 : ℤ)) + ∑ i, (if k i = 2 then 1 else 0 : ℤ) -
        ∑ i, (if k i = 1 then 1 else 0 : ℤ) =
        ((q : ℤ) - p) + 2 * (∑ i, (s.closedCount i : ℤ) - ∑ i, (s.splitCount i : ℤ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun i _ => hslab i, Finset.sum_add_distrib, htel, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hcard 0, hcard 2, hcard 1]
    push_cast
    linarith
  · have hno : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} = 0 := by
      intro j
      have : IsEmpty {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          Manifold.morseIndexB (𝓡∂ 2) f.toFun x = j} :=
        ⟨fun ⟨_, x, hx, _, _⟩ => hc ⟨x, f.nondegenerate x hx⟩⟩
      exact Nat.card_of_isEmpty
    have htriv := fun i => s.closedCount_eq_zero_of_forall_not_isNondegenerateCriticalPoint
      (fun x hx => hc ⟨x, hx⟩) i
    have h1 : ∑ i, (s.closedCount i : ℤ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(htriv i).1]; rfl
    have h2 : ∑ i, (s.splitCount i : ℤ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(htriv i).2.1]; rfl
    have h3 : ∑ i : Fin s.slabs, ((s.count i.succ : ℤ) - s.count i.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(htriv i).2.2, sub_self]
    rw [hno 0, hno 2, hno 1]
    push_cast
    linarith

open Classical in
/-- **The Euler characteristic of a Morse decomposition of a connected surface.**  In a slicing
of a Morse function adapted to a connected two-dimensional bordism of genus `g` with `p` incoming
and `q` outgoing circles, the number of slabs with a critical point of index `0` or `2`, minus
the number of slabs with a critical point of index `1`, is `2 - 2 g - p - q`. -/
theorem card_index_zero_add_card_index_two_sub_of_connected [ConnectedSpace W.carrier]
    (x : W.carrier) :
    (Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0} : ℤ) +
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2} -
      Nat.card {i : Fin s.slabs // ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1} =
    2 - 2 * (genus W (ConnectedComponents.mk x) : ℤ) - p - q := by
  rw [s.card_index_zero_add_card_index_two_sub]
  have : Unique (ConnectedComponents W.carrier) :=
    { default := ConnectedComponents.mk x
      uniq := fun c => Subsingleton.elim _ _ }
  rw [Fintype.sum_unique, Subsingleton.elim (default : ConnectedComponents W.carrier)
    (ConnectedComponents.mk x)]

end AdaptedMorseFunction.Slicing

end BordismB
