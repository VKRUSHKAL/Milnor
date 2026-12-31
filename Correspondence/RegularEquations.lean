import Correspondence.SurfaceAtlas
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Transversality and local equations

A surface in the ball is locally the common zero set of two independent
smooth equations, cut off by the ball. At the sphere we ask that the
differential of the ball's defining function be independent of the two
differentials as well. This file turns these conditions into simultaneous
straightening charts.
-/
set_option autoImplicit false
noncomputable section
open GeometricCheck
open scoped Topology ContDiff InnerProductSpace
open Set Metric Filter Function
namespace SurfaceCheck
variable {S : Set R4}

/-- Positive on the open unit ball and zero on its boundary. -/
def depth (x : R4) := 1 - ‖x‖ ^ 2

/-- Regular local equations with the standard transversality condition.
The rank conditions are surjectivity to a plane and to a line times that
plane, respectively. Each choice of equations is local to the point. -/
def Regular (S : Set R4) : Prop :=
  ∀ p ∈ S, ∃ (U : Set R4) (f : R4 → R2), IsOpen U ∧ p ∈ U ∧
    ContDiffOn ℝ ∞ f U ∧ (∀ q ∈ U, q ∈ S ↔ ‖q‖ ≤ 1 ∧ f q = 0) ∧
    Surjective (fderiv ℝ f p) ∧
    (‖p‖ = 1 → Surjective (fderiv ℝ (fun x => (depth x, f x)) p))

theorem depth_nonneg (x : R4) : 0 ≤ depth x ↔ ‖x‖ ≤ 1 := by
  unfold depth
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

section Coordinate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Extend an onto derivative by an independent covector. -/
theorem pair_onto {d : R4 →L[ℝ] V} (hd : Surjective d) {l : R4 →L[ℝ] ℝ}
    {v : R4} (hv : d v = 0) (ne : l v ≠ 0) : Surjective (l.prod d) := by
  rintro ⟨t,w⟩
  obtain ⟨u,rfl⟩ := hd w
  refine ⟨u + ((t - l u) / l v) • v, Prod.ext ?_ ?_⟩
  · change l _ = t
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne]
    ring
  · change d _ = d u
    rw [map_add,map_smul,hv,smul_zero,add_zero]

/-- Add an affine coordinate with value one at the point. -/
private theorem complete [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V < 4)
    {U : Set R4} {p : R4} {f : R4 → V}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : Surjective (fderiv ℝ f p)) :
    ∃ g : R4 → ℝ, ContDiff ℝ ∞ g ∧ g p = 1 ∧
      Surjective (fderiv ℝ (fun q => (g q, f q)) p) := by
  have hk : LinearMap.ker (fderiv ℝ f p : R4 →ₗ[ℝ] V) ≠ ⊥ := by
    intro h
    have t := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_euclideanSpace_fin] at t
    exact dim.not_ge t
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let l : R4 →L[ℝ] ℝ := innerSL ℝ v
  have ne : l v ≠ 0 := (real_inner_self_pos.mpr hv').ne'
  have d := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨fun q => l q + (1 - l p), l.contDiff.add contDiff_const, by ring, ?_⟩
  rw [((l.hasFDerivAt.add_const (1 - l p)).prodMk d.hasFDerivAt).fderiv]
  exact pair_onto hs (v := v) hv ne

end Coordinate

/-- At the edge use the depth. In the interior use an affine coordinate,
restricting the neighborhood so both inequalities are automatic. -/
private theorem first_coord {U : Set R4} {p : R4} {f : R4 → R2}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hb : ‖p‖ ≤ 1)
    (hs : Surjective (fderiv ℝ f p))
    (ht : ‖p‖ = 1 → Surjective (fderiv ℝ (fun x => (depth x, f x)) p)) :
    ∃ r : R4 → ℝ, ContDiff ℝ ∞ r ∧
      Surjective (fderiv ℝ (fun q => (r q, f q)) p) ∧
      ∀ᶠ q in 𝓝 p, ‖q‖ ≤ 1 ↔ 0 ≤ r q := by
  rcases hb.eq_or_lt with e | l
  · exact ⟨depth,contDiff_const.sub (contDiff_norm_sq ℝ),ht e,
      Eventually.of_forall (fun x => (depth_nonneg x).symm)⟩
  · obtain ⟨r,d,v,h⟩ := complete (by rw [finrank_euclideanSpace_fin]; decide) hU hp hf hs
    refine ⟨r,d,h,?_⟩
    have b := (isOpen_lt continuous_norm continuous_const).mem_nhds l
    have t := (isOpen_lt continuous_const d.continuous).mem_nhds (show 0 < r p by rw [v];norm_num)
    filter_upwards [b,t] with q hq hq'
    exact iff_of_true (le_of_lt hq) (le_of_lt hq')

/-- Put the defining function first and the two equations last. -/
private def pack : (ℝ × ℝ × R2) →L[ℝ] R4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => !₂[u.2.1, u.1, u.2.2 0, u.2.2 1]
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro a b; ext i; fin_cases i <;> rfl }

private theorem pack_onto : Surjective pack := by
  intro q
  exact ⟨(q 1,q 0,!₂[q 2,q 3]),by ext i; fin_cases i <;> rfl⟩

private theorem packed_chart {p : R4} {U : Set R4} {T : R4 → ℝ × ℝ × R2}
    (hU : IsOpen U) (hp : p ∈ U) (hT : ContDiffOn ℝ ∞ T U)
    (h : Surjective (fderiv ℝ T p)) :
    ∃ φ : OpenPartialHomeomorph R4 R4, p ∈ φ.source ∧ φ.source ⊆ U ∧
      (∀ q, φ q = pack (T q)) ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  let d := pack.comp (fderiv ℝ T p)
  have hd : Surjective d := pack_onto.comp h
  have hi : Injective d := (LinearMap.injective_iff_surjective (f := (d : R4 →ₗ[ℝ] R4))).mpr hd
  let A := (LinearEquiv.ofInjectiveEndo (d : R4 →ₗ[ℝ] R4) hi).toContinuousLinearEquiv
  have e : (A : R4 →L[ℝ] R4) = d := by ext x; simp [A,LinearEquiv.coe_ofInjectiveEndo]
  apply Manifold.exists_openPartialHomeomorph_contDiffOn hU hp (pack.contDiff.comp_contDiffOn hT)
    (A := A)
  rw [e]
  exact pack.hasFDerivAt.comp p
    ((hT.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

/-- Every regular surface with boundary transverse to the sphere has the
charts used by the embedded-surface theorem. -/
theorem neat_of_regular (h : Regular S) : Neat S := by
  intro p hp
  obtain ⟨U,f,o,a,d,hf,hs,ht⟩ := h p hp
  obtain ⟨r,dr,t,w⟩ := first_coord o a d (((hf _ a).mp hp).1) hs ht
  have b : Module.finrank ℝ (ℝ × R2) < 4 := by
    rw [Module.finrank_prod, Module.finrank_self,finrank_euclideanSpace_fin]
    decide
  obtain ⟨s,ds,_,u⟩ := complete b o a (dr.contDiffOn.prodMk d) t
  obtain ⟨V,hV,v,hpV⟩ := _root_.mem_nhds_iff.mp (show {q | ‖q‖ ≤ 1 ↔ 0 ≤ r q} ∈ 𝓝 p from w)
  obtain ⟨φ,a',j,k,d₁,d₂⟩ := packed_chart (o.inter v) (show p ∈ U ∩ V from ⟨a,hpV⟩)
    (ds.contDiffOn.prodMk (dr.contDiffOn.prodMk (d.mono inter_subset_left))) u
  refine ⟨φ,a',d₁,d₂,?_⟩
  intro q hq
  have e : ‖q‖ ≤ 1 ↔ 0 ≤ r q := hV (j hq).2
  rw [k,mem_closedBall_zero_iff,hf q (j hq).1]
  change (‖q‖ ≤ 1 ↔ 0 ≤ r q) ∧ ((‖q‖ ≤ 1 ∧ f q = 0) ↔
    0 ≤ r q ∧ f q 0 = 0 ∧ f q 1 = 0)
  refine ⟨e,and_congr e ?_⟩
  constructor
  · intro z
    rw [z]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a₀,a₁⟩
    ext i
    fin_cases i
    · exact a₀
    · exact a₁

end SurfaceCheck
