import Correspondence.SurfaceAtlas

/-!
# Check genus by maps to the circle

Prove an equivalence with a formulation using compactness, connectedness,
orientability and the rank of the group of continuous circle-valued maps
modulo maps with a continuous real argument. No model surface, movie or
bordism occurs in these replacement hypotheses.

The passage to a level surface below adapts the pole inversion proof in
Canon/Lemmas/Knot/SliceLevel.lean of Quantum topology in Lean, copyright
2026 Anthropic PBC, Apache 2.0. The adaptation assumes compactness and
local charts only. It deliberately drops the surface type hypothesis
so that the topological type can be deduced afterwards.
-/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Metric Set Knot GeometricCheck Bruschlinsky
namespace SurfaceCheck

variable {K : Knot.Link (𝓡 3) (sphere (0 : R4) 1) 1} {S : Set R4} {g : ℕ}

/-- Turn the ball into a half-space using a pole off the boundary knot.
Nothing is assumed about the homeomorphism type of the surface. -/
private theorem at_pole {k : Knot.Link (𝓡 3) R3 1}
    (hcomp : IsCompact S) (h : Neat S)
    (boundary : S ∩ sphere 0 1 = range (fun t => (k.toSphere 0 t).val)) :
    ∃ F : Set (R3 × ℝ), IsLevelSurface F k ∧ Nonempty (S ≃ₜ F) := by
  have hmem : ∀ t, (k.toSphere 0 t : R4) ∈ S := by
    intro t
    have a : (k.toSphere 0 t).val ∈ S ∩ sphere 0 1 := boundary.symm ▸ mem_range_self t
    exact a.1
  have hsph : ∀ y ∈ S, ‖y‖ = 1 → ∃ t, y = stereoInv (k 0 t) := by
    intro y hy hy1
    have a : y ∈ S ∩ sphere 0 1 := ⟨hy, by simpa using hy1⟩
    rw [boundary] at a
    obtain ⟨t, rfl⟩ := a
    exact ⟨t,rfl⟩
  have hN : ∀ y ∈ S, y ≠ EuclideanSpace.single 3 1 := by
    intro y hy hyN
    obtain ⟨t, ht⟩ := hsph y hy (by rw [hyN]; simp)
    exact stereoInv_ne_pole (k 0 t) (ht ▸ hyN)
  have hcont : ContinuousOn (fun y : R4 => poleInversion y 3) S :=
    (continuous_apply 3).comp_continuousOn
      ((PiLp.continuous_ofLp 2 _).comp_continuousOn (contDiffOn_poleInversion.continuousOn.mono hN))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hC : 0 < |M| + 1 := by positivity
  set e := poleLevelChart (|M| + 1) hC.ne' with he
  have hsrc : S ⊆ e.source := hN
  have hsnd : ∀ y, (e y).2 = 1 + poleInversion y 3 / (|M| + 1) := fun y => rfl
  refine ⟨e '' S, ⟨?_, ?_, ?_, ?_⟩, ⟨e.homeomorphOfImageSubsetSource hsrc rfl⟩⟩
  · exact hcomp.image_of_continuousOn (e.continuousOn.mono hsrc)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨φ, hqφ, hφ, hφs, hball', hS'⟩ := images h q hq
    refine ⟨e.symm.trans φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    rotate_left 4
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨e.map_source (hsrc hq), by simpa [e.left_inv (hsrc hq)] using hqφ⟩
    · exact hφ.comp ((contDiffOn_poleLevelChart_symm _ hC.ne').mono fun x hx => hx.1)
        fun x hx => hx.2
    · exact (contDiffOn_poleLevelChart _ hC.ne').comp (hφs.mono fun z hz => hz.1) fun z hz => hz.2
    · refine image_symm_trans_inter_eq e φ (fun y hy => ?_) hball'
      change (e y).2 ≤ 1 ↔ _
      rw [hsnd, ← poleInversion_apply_three_nonpos_iff hy]
      constructor
      · intro h1
        by_contra h2
        have := div_pos (not_le.1 h2) hC
        linarith
      · intro h1
        have := div_nonpos_of_nonpos_of_nonneg h1 hC.le
        linarith
    · refine image_symm_trans_inter_eq e φ (fun y hy => ?_) hS'
      constructor
      · rintro ⟨y', hy', hyy'⟩
        rwa [← e.injOn (hsrc hy') hy hyy']
      · exact fun hy' => ⟨y, hy', rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hsnd]
    have h1 : |poleInversion y 3| ≤ |M| := (hM y hy).trans (le_abs_self M)
    have h2 : -|M| ≤ poleInversion y 3 := by linarith [neg_abs_le (poleInversion y 3)]
    have h3 : -(|M| + 1) < poleInversion y 3 := by linarith
    have h4 : -1 < poleInversion y 3 / (|M| + 1) := by
      rw [lt_div_iff₀ hC]
      linarith
    linarith
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx1⟩
      have h1 : poleInversion y 3 = 0 := by
        have h2 : 1 + poleInversion y 3 / (|M| + 1) = 1 := hx1
        have h3 : poleInversion y 3 / (|M| + 1) = 0 := by linarith
        rcases div_eq_zero_iff.1 h3 with h4 | h4
        · exact h4
        · exact absurd h4 hC.ne'
      have hy1 : ‖y‖ = 1 := (poleInversion_apply_three_eq_zero_iff (hN y hy)).1 h1
      obtain ⟨t, rfl⟩ := hsph y hy hy1
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change k 0 t = (!₂[poleInversion _ 0, poleInversion _ 1, poleInversion _ 2] : _)
        rw [poleInversion_of_norm_eq_one hy1 (stereoInv_apply_three_ne_one _),
          stereoProj_stereoInv]
      · exact hx1.symm
    · rintro ⟨t, rfl⟩
      have hy1 : ‖(stereoInv (k 0 t) : R4)‖ = 1 := by simp
      have h1 : poleInversion (stereoInv (k 0 t) : R4) 3 = 0 :=
        (poleInversion_apply_three_eq_zero_iff (stereoInv_ne_pole _)).2 hy1
      have h2 : e (stereoInv (k 0 t) : R4) = (k 0 t, 1) := by
        refine Prod.ext ?_ ?_
        · change (!₂[poleInversion _ 0, poleInversion _ 1, poleInversion _ 2] : _) = k 0 t
          rw [poleInversion_of_norm_eq_one hy1 (stereoInv_apply_three_ne_one _),
            stereoProj_stereoInv]
        · rw [hsnd, h1]
          simp
      exact ⟨⟨_, hmem t, h2⟩, rfl⟩

private theorem level (compact : IsCompact S) (charts : Neat S)
    (boundary : S ∩ sphere 0 1 = range (fun t => (K 0 t).val)) :
    ∃ (k : Knot.Link (𝓡 3) R3 1) (F : Set (R3 × ℝ)), IsLevelSurface F k ∧
      Nonempty (S ≃ₜ F) := by
  have : Fact (Module.finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k,A,hk,_⟩ := K.exists_rotate_eq_toSphere
  have b : (A '' S) ∩ sphere 0 1 = range (fun t => (k.toSphere 0 t).val) := by
    rw [← hk]
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      rw [mem_sphere_zero_iff_norm, A.norm_map] at hy
      have t : x ∈ S ∩ sphere 0 1 := ⟨hx,mem_sphere_zero_iff_norm.mpr hy⟩
      rw [boundary] at t
      obtain ⟨u,rfl⟩ := t
      exact ⟨u,rfl⟩
    · rintro ⟨t,rfl⟩
      have e : (K 0 t).val ∈ S ∩ sphere 0 1 := by rw [boundary]; exact mem_range_self t
      exact ⟨⟨_,e.1,rfl⟩, ((K.rotate A) 0 t).property⟩
  have a : Neat (A '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨φ,u,d,d',h⟩ := charts _ hx
    let e := A.symm.toHomeomorph.toOpenPartialHomeomorph
    refine ⟨e.trans φ,⟨mem_univ _,by change A.symm (A x) ∈ φ.source; rwa [A.symm_apply_apply]⟩,
      ?_,?_,?_⟩
    · exact d.comp A.symm.contDiff.contDiffOn (fun z hz => hz.2)
    · exact A.contDiff.comp_contDiffOn (d'.mono fun z hz => hz.1)
    · intro q hq
      have e' := h (A.symm q) hq.2
      change (q ∈ closedBall 0 1 ↔ 0 ≤ φ (A.symm q) 0) ∧
        (q ∈ A '' S ↔ 0 ≤ φ (A.symm q) 0 ∧ φ (A.symm q) 2 = 0 ∧ φ (A.symm q) 3 = 0)
      rw [← e'.2,← e'.1,mem_closedBall_zero_iff,mem_closedBall_zero_iff,A.symm.norm_map]
      refine ⟨Iff.rfl,?_⟩
      constructor
      · rintro ⟨x,hx,rfl⟩
        rwa [A.symm_apply_apply]
      · exact fun t => ⟨_,t,A.apply_symm_apply _⟩
  obtain ⟨F,hF,⟨e⟩⟩ := at_pole (compact.image A.continuous) a b
  exact ⟨_,_,hF,⟨(A.toHomeomorph.image S).trans e⟩⟩

/-- Recover the genus and its normalization from smooth orientability.
The only information about the boundary is its set of points. -/
theorem classification (compact : IsCompact S) (connected : IsConnected S)
    (charts : Neat S) (boundary : S ∩ sphere 0 1 = range (fun t => (K 0 t).val))
    (orientation : Orientable S) :
    ∃ n : ℕ, Knot.IsSliceSurface K S n ∧ Module.Finite ℤ (H1 S) ∧
      Module.finrank ℤ (H1 S) = 2 * n := by
  obtain ⟨k,F,hF,⟨e⟩⟩ := level compact charts boundary
  obtain ⟨cS,mS,oS⟩ := orientation
  let _ := cS
  have _ := mS
  obtain ⟨cF,mF,hsd,hinj,hbd⟩ := hF.exists_chartedSpace
  let _ := cF
  have _ := mF
  have oF : Manifold.IsOrientableB (𝓡∂ 2) F :=
    Manifold.IsOrientableB.of_continuous_injective e.symm.continuous e.symm.injective oS
  obtain ⟨W,b,_,_⟩ := hF.exists_bordism_of_isSmoothDomain hsd hinj hbd oF
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp connected
  obtain ⟨n,t,fin,rk⟩ := W.exists_isOfType_of_homeomorph (b.trans e.symm)
  refine ⟨n,⟨images charts,?_,t⟩,fin,rk⟩
  rw [boundary, Knot.Link.carrier]
  ext q
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,mem_iUnion.mpr ⟨0,s,rfl⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hx
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩

theorem rank (f : Knot.IsSliceSurface K S g) :
    Module.Finite ℤ (H1 S) ∧ Module.finrank ℤ (H1 S) = 2 * g := by
  obtain ⟨_,c,k⟩ := consequences f
  obtain ⟨a,b,_⟩ := filling_iff.mp f
  obtain ⟨n,t,fin,rk⟩ := classification (isCompact_iff_compactSpace.mpr c)
    (isConnected_iff_connectedSpace.mpr k) a b (oriented f)
  exact ⟨fin,by rw [rk,f.2.2.genus_unique t.2.2]⟩

/-- Both directions. In the reverse direction no genus, topological
model or finiteness of the group is presupposed. -/
theorem filling_iff_rank :
    Knot.IsSliceSurface K S g ↔
      IsCompact S ∧ IsConnected S ∧ Neat S ∧
      S ∩ sphere 0 1 = range (fun t => (K 0 t).val) ∧ Orientable S ∧
      Module.finrank ℤ (H1 S) = 2 * g := by
  constructor
  · intro f
    obtain ⟨_,c,k⟩ := consequences f
    obtain ⟨a,b,_⟩ := filling_iff.mp f
    exact ⟨isCompact_iff_compactSpace.mpr c, isConnected_iff_connectedSpace.mpr k,
      a,b,oriented f,(rank f).2⟩
  · rintro ⟨c,k,a,b,o,r⟩
    obtain ⟨n,t,_,h⟩ := classification c k a b o
    have : n = g := by omega
    exact this ▸ t


end SurfaceCheck
