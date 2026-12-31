import Correspondence.RegularEquations

/-!
# The chart definition implies transversality

Take the last two coordinates of the chart as the two local equations.
The derivative of depth kills the tangents to the flattened sphere.
It does not kill the first coordinate direction because the chart has
an invertible derivative and the sphere has nonzero normal.
-/

set_option autoImplicit false
noncomputable section
open GeometricCheck
open scoped Topology ContDiff InnerProductSpace
open Set Metric Filter Function
namespace SurfaceCheck

private def lastTwo : R4 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => !₂[q 2, q 3]
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro a b; ext i; fin_cases i <;> rfl }

private theorem onto : Surjective lastTwo := by
  intro u
  exact ⟨!₂[0,0,u 0,u 1], by ext i; fin_cases i <;> rfl⟩

private theorem vanishes (q : R4) : lastTwo q = 0 ↔ q 2 = 0 ∧ q 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun y : R2 => y 0) h,congrArg (fun y : R2 => y 1) h⟩
  · rintro ⟨a,b⟩
    ext i
    fin_cases i
    · exact a
    · exact b

private theorem left_diff (φ : OpenPartialHomeomorph R4 R4) {p : R4} (hp : p ∈ φ.source)
    (d : DifferentiableAt ℝ φ p) (d' : DifferentiableAt ℝ φ.symm (φ p)) (v : R4) :
    fderiv ℝ φ.symm (φ p) (fderiv ℝ φ p v) = v := by
  have e : id =ᶠ[𝓝 p] φ.symm ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with y hy
    exact (φ.left_inv hy).symm
  have c := d'.hasFDerivAt.comp p d.hasFDerivAt
  exact DFunLike.congr_fun ((c.congr_of_eventuallyEq e).unique (hasFDerivAt_id p)) v

private theorem depth_diff (p : R4) :
    HasFDerivAt depth (-(2 • innerSL ℝ p)) p := by
  exact (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1

private theorem tangent (φ : OpenPartialHomeomorph R4 R4) {p : R4} (hp : p ∈ φ.source)
    (b : ∀ q ∈ φ.source, q ∈ closedBall 0 1 ↔ 0 ≤ φ q 0)
    (e : ‖p‖ = 1) (d' : DifferentiableAt ℝ φ.symm (φ p)) {w : R4} (hw : w 0 = 0) :
    fderiv ℝ depth p (fderiv ℝ φ.symm (φ p) w) = 0 := by
  have h0 := (edge φ hp b).mpr (mem_sphere_zero_iff_norm.mpr e)
  let line := fun t : ℝ => φ p + t • w
  have dl : HasDerivAt line w 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ p)
  have l0 : line 0 = φ p := by simp [line]
  have c : HasFDerivAt (depth ∘ φ.symm)
      ((fderiv ℝ depth p).comp (fderiv ℝ φ.symm (φ p))) (line 0) := by
    rw [l0]
    have h := (depth_diff (φ.symm (φ p))).differentiableAt.hasFDerivAt.comp (φ p) d'.hasFDerivAt
    rwa [φ.left_inv hp] at h
  have he : (depth ∘ φ.symm) ∘ line =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have ev : ∀ᶠ t in 𝓝 0, line t ∈ φ.target :=
      dl.continuousAt (φ.open_target.mem_nhds (by rw [l0]; exact φ.map_source hp))
    filter_upwards [ev] with t ht
    have e₀ : φ (φ.symm (line t)) 0 = 0 := by rw [φ.right_inv ht];simp [line,h0,hw]
    have u := mem_sphere_zero_iff_norm.mp ((edge φ (φ.map_target ht) b).mp e₀)
    change depth (φ.symm (line t)) = 0
    rw [depth,u]
    norm_num
  exact (c.comp_hasDerivAt 0 dl).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)

private theorem transverse (φ : OpenPartialHomeomorph R4 R4) {p : R4} (hp : p ∈ φ.source)
    (b : ∀ q ∈ φ.source, q ∈ closedBall 0 1 ↔ 0 ≤ φ q 0)
    (d : DifferentiableAt ℝ φ p) (d' : DifferentiableAt ℝ φ.symm (φ p)) (e : ‖p‖ = 1) :
    fderiv ℝ depth p (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1)) ≠ 0 := by
  intro h
  let v := fderiv ℝ φ p p
  have t := tangent φ hp b e d' (w := v - (v 0) • EuclideanSpace.single 0 (1 : ℝ)) (by simp)
  rw [map_sub,map_smul,map_sub,map_smul,h,smul_zero,sub_zero] at t
  unfold v at t
  rw [left_diff φ hp d d' p,(depth_diff p).fderiv] at t
  simp [e] at t

theorem regular_of_neat {S : Set R4} (h : Neat S) : Regular S := by
  intro p hp
  obtain ⟨φ,a,d,d',b⟩ := h p hp
  have u : DifferentiableAt ℝ φ p :=
    (d.contDiffAt (φ.open_source.mem_nhds a)).differentiableAt (by simp)
  have v : DifferentiableAt ℝ φ.symm (φ p) :=
    (d'.contDiffAt (φ.open_target.mem_nhds (φ.map_source a))).differentiableAt (by simp)
  have inv (x : R4) : fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) x) = x := by
    have t : DifferentiableAt ℝ φ (φ.symm (φ p)) := by rwa [φ.left_inv a]
    have e := left_diff φ.symm (φ.map_source a) v t x
    change fderiv ℝ φ (φ.symm (φ p)) (fderiv ℝ φ.symm (φ p) x) = x at e
    rwa [φ.left_inv a] at e
  have hs : Surjective (fderiv ℝ φ p) := fun x => ⟨_,inv x⟩
  have dc := lastTwo.hasFDerivAt.comp p u.hasFDerivAt
  have hc : Surjective (lastTwo.comp (fderiv ℝ φ p)) := onto.comp hs
  refine ⟨φ.source,lastTwo ∘ φ,φ.open_source,a,lastTwo.contDiff.comp_contDiffOn d,?_,
    by rwa [dc.fderiv],?_⟩
  · intro q hq
    obtain ⟨m,n⟩ := b q hq
    rw [mem_closedBall_zero_iff] at m
    rw [n,m,comp_apply,vanishes]
  · intro e
    rw [((depth_diff p).differentiableAt.hasFDerivAt.prodMk dc).fderiv]
    apply pair_onto hc (v := fderiv ℝ φ.symm (φ p) (EuclideanSpace.single 0 1))
    · rw [ContinuousLinearMap.comp_apply,inv,vanishes]
      exact ⟨by simp, by simp⟩
    · exact transverse φ a (fun q hq => (b q hq).1) u v e

/-- Equivalence of the two definitions, even before assuming compactness,
connectedness, orientability or any knot information. -/
theorem neat_iff_regular (S : Set R4) : Neat S ↔ Regular S :=
  ⟨regular_of_neat,neat_of_regular⟩

end SurfaceCheck
