import Correspondence.DepthSign

/-!
# The image after the push is a regular surface

The last two coordinates give independent equations. The estimate on
depth has two uses. It rules out extra zeros just beyond the boundary
and supplies a third independent differential at the edge.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology ContDiff InnerProductSpace
open Specification SurfaceCheck Set Metric Filter Function
namespace BoundaryPush

private def lastTwo : E4 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => !₂[q 2, q 3]
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro a b; ext i; fin_cases i <;> rfl }

private theorem onto : Surjective lastTwo := by
  intro u
  exact ⟨!₂[0,0,u 0,u 1], by ext i; fin_cases i <;> rfl⟩

private theorem vanishes (q : E4) : lastTwo q = 0 ↔ q 2 = 0 ∧ q 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun y : E2 => y 0) h,congrArg (fun y : E2 => y 1) h⟩
  · rintro ⟨a,b⟩
    ext i
    fin_cases i
    · exact a
    · exact b

private theorem left_diff (φ : OpenPartialHomeomorph E4 E4) {p : E4} (hp : p ∈ φ.source)
    (d : DifferentiableAt ℝ φ p) (d' : DifferentiableAt ℝ φ.symm (φ p)) (v : E4) :
    fderiv ℝ φ.symm (φ p) (fderiv ℝ φ p v) = v := by
  have e : id =ᶠ[𝓝 p] φ.symm ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with y hy
    exact (φ.left_inv hy).symm
  have c := d'.hasFDerivAt.comp p d.hasFDerivAt
  exact DFunLike.congr_fun ((c.congr_of_eventuallyEq e).unique (hasFDerivAt_id p)) v

private theorem depth_diff (p : E4) :
    HasFDerivAt depth (-(2 • innerSL ℝ p)) p := by
  exact (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1

theorem regular {S : Set E4} (ball : ∀ p ∈ S, ‖p‖ ≤ 1)
    (grows : ∀ p ∈ S, ∃ (φ : OpenPartialHomeomorph E4 E4) (ε : ℝ),
      p ∈ φ.source ∧ SurfaceChart S φ ∧ 0 < ε ∧
      ∀ᶠ x in 𝓝 p, x ∈ S → ε * φ x 0 ≤ depth x) : Embedded S := by
  change Regular S
  intro p hp
  obtain ⟨φ,ε,a,c,e,g⟩ := grows p hp
  have d := c.1
  have d' := c.2.1
  have sl := fun b => slope a c hp b e g
  obtain ⟨U,w,op,pu⟩ := _root_.mem_nhds_iff.mp (inter_mem (φ.open_source.mem_nhds a) (side a c hp sl))
  have u : DifferentiableAt ℝ φ p :=
    (d.contDiffAt (φ.open_source.mem_nhds a)).differentiableAt (by simp)
  have v : DifferentiableAt ℝ φ.symm (φ p) :=
    (d'.contDiffAt (φ.open_target.mem_nhds (φ.map_source a))).differentiableAt (by simp)
  have inv (x : E4) : fderiv ℝ φ p (fderiv ℝ φ.symm (φ p) x) = x := by
    have t : DifferentiableAt ℝ φ (φ.symm (φ p)) := by rwa [φ.left_inv a]
    have e := left_diff φ.symm (φ.map_source a) v t x
    change fderiv ℝ φ (φ.symm (φ p)) (fderiv ℝ φ.symm (φ p) x) = x at e
    rwa [φ.left_inv a] at e
  have hs : Surjective (fderiv ℝ φ p) := fun x => ⟨_,inv x⟩
  have dc := lastTwo.hasFDerivAt.comp p u.hasFDerivAt
  have hc : Surjective (lastTwo.comp (fderiv ℝ φ p)) := onto.comp hs
  refine ⟨U,lastTwo ∘ φ,op,pu,lastTwo.contDiff.comp_contDiffOn
    (d.mono fun _ hx => (w hx).1),?_,by rwa [dc.fderiv],?_⟩
  · intro q hq
    rw [comp_apply,vanishes]
    constructor
    · exact fun h => ⟨ball q h,((c.2.2.1 q (w hq).1).mp h).2⟩
    · rintro ⟨b,n,m⟩
      exact (c.2.2.1 q (w hq).1).mpr ⟨(w hq).2 b n m,n,m⟩
  · intro b
    rw [((depth_diff p).differentiableAt.hasFDerivAt.prodMk dc).fderiv]
    apply pair_onto hc (v := fderiv ℝ φ.symm (φ p) inward)
    · rw [ContinuousLinearMap.comp_apply,inv,vanishes]
      exact ⟨by simp [inward], by simp [inward]⟩
    · have t := sl b
      rw [fderiv_comp (φ p) (depth_diff _).differentiableAt v,φ.left_inv a,
        ContinuousLinearMap.comp_apply] at t
      exact t.ne'

end BoundaryPush
