import Correspondence.Proper
import Correspondence.RegularEquations
import Canon.Lemmas.Analysis.StraightenCoordinate

/-!
# Detecting transversality from a one-sided estimate on the surface

At an edge point, a linear lower bound for depth along the inward
coordinate gives a strictly positive derivative. Just across the edge
the continued plane lies outside the ball.

The one-variable mean-value argument adapts the three-dimensional lemma
in Canon/Lemmas/Analysis/StraightenCoordinate.lean of Quantum topology
in Lean, copyright 2026 Anthropic PBC, Apache 2.0.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology ContDiff
open Set Metric Filter Function Specification SurfaceCheck
namespace BoundaryPush

abbrev inward : E4 := EuclideanSpace.single 0 1

private theorem line (a s : ℝ) :
    HasDerivAt (fun t : ℝ => (!₂[t,a,0,0] : E4)) inward s := by
  have h : (fun t : ℝ => (!₂[t,a,0,0] : E4)) =
      fun t : ℝ => (!₂[0,a,0,0] : E4) + t • inward := by
    funext t
    ext i
    fin_cases i <;> simp [inward]
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const inward).const_add (!₂[0,a,0,0] : E4)

private theorem sign {H : E4 → ℝ} {z : E4} {η : ℝ} (z0 : z 0 = 0)
    (d : ∀ y ∈ ball z η, DifferentiableAt ℝ H y)
    (p : ∀ y ∈ ball z η, 0 < fderiv ℝ H y inward)
    (edge : ∀ y ∈ ball z η, y 0 = 0 → y 2 = 0 → y 3 = 0 → H y = 0)
    {y : E4} (hy : y ∈ ball z η) (y2 : y 2 = 0) (y3 : y 3 = 0)
    (a : 0 ≤ H y) : 0 ≤ y 0 := by
  by_contra! b
  have m : ∀ t ∈ Icc (y 0) 0, (!₂[t,y 1,0,0] : E4) ∈ ball z η := by
    intro t ht
    rw [mem_ball, EuclideanSpace.dist_eq] at hy ⊢
    refine lt_of_le_of_lt (Real.sqrt_le_sqrt ?_) hy
    simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs]
    have e0 : (![t,y 1,0,0] : Fin 4 → ℝ) 0 = t := rfl
    have e1 : (![t,y 1,0,0] : Fin 4 → ℝ) 1 = y 1 := rfl
    have e2 : (![t,y 1,0,0] : Fin 4 → ℝ) 2 = 0 := rfl
    have e3 : (![t,y 1,0,0] : Fin 4 → ℝ) 3 = 0 := rfl
    rw [e0,e1,e2,e3,z0,y2,y3]
    nlinarith [ht.1,ht.2]
  have eq : (!₂[y 0,y 1,0,0] : E4) = y := by
    ext i
    fin_cases i <;> simp [y2,y3]
  have u : ∀ t ∈ Icc (y 0) 0, HasDerivAt (fun s : ℝ => H !₂[s,y 1,0,0])
      (fderiv ℝ H !₂[t,y 1,0,0] inward) t :=
    fun t h => (d _ (m t h)).hasFDerivAt.comp_hasDerivAt t (line (y 1) t)
  have mono : StrictMonoOn (fun t : ℝ => H !₂[t,y 1,0,0]) (Icc (y 0) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (u t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(u t (Ioo_subset_Icc_self ht)).deriv]
      exact p _ (m t (Ioo_subset_Icc_self ht))
  have l := mono (left_mem_Icc.mpr b.le) (right_mem_Icc.mpr b.le) b
  have e := edge _ (m 0 (right_mem_Icc.mpr b.le)) rfl rfl rfl
  simp only [eq,e] at l
  exact (not_lt.mpr a) l

variable {F : Set E4} {p : E4} {φ : OpenPartialHomeomorph E4 E4}

private theorem smooth (c : SurfaceChart F φ) :
    ContDiffOn ℝ ∞ (depth ∘ φ.symm) φ.target := by
  have d : ContDiff ℝ ∞ depth := contDiff_const.sub (contDiff_norm_sq ℝ)
  exact d.comp_contDiffOn c.2.1

theorem slope (a : p ∈ φ.source) (c : SurfaceChart F φ) (m : p ∈ F)
    (b : ‖p‖ = 1) {ε : ℝ} (e : 0 < ε)
    (grow : ∀ᶠ x in 𝓝 p, x ∈ F → ε * φ x 0 ≤ depth x) :
    0 < fderiv ℝ (depth ∘ φ.symm) (φ p) inward := by
  have z := (c.2.2.2 p a m).mp b
  obtain ⟨_,u,v⟩ := (c.2.2.1 p a).mp m
  let l := fun t : ℝ => φ p + t • inward
  have dl : HasDerivAt l inward 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const inward).const_add (φ p)
  have z' : l 0 = φ p := by simp [l]
  have j := φ.map_source a
  have t : Tendsto l (𝓝 0) (𝓝 (φ p)) := z' ▸ dl.continuousAt.tendsto
  have dy := ((smooth c).contDiffAt (φ.open_target.mem_nhds j)).differentiableAt (by simp)
  have u' : HasDerivAt ((depth ∘ φ.symm) ∘ l)
      (fderiv ℝ (depth ∘ φ.symm) (φ p) inward) 0 := by
    have dh := dy.hasFDerivAt
    rw [← z'] at dh
    rw [← z']
    exact dh.comp_hasDerivAt 0 dl
  have w : Tendsto (φ.symm ∘ l) (𝓝 0) (𝓝 p) := by
    have y := (φ.continuousAt_symm j).tendsto.comp t
    rwa [φ.left_inv a] at y
  refine e.trans_le (StraightenCoordinate.le_of_eventually_mul_le_of_hasDerivAt u' ?_ ?_)
  · simp [z',φ.left_inv a,depth,b]
  · filter_upwards [nhdsWithin_le_nhds (t (φ.open_target.mem_nhds j)),
      nhdsWithin_le_nhds (w.eventually grow),self_mem_nhdsWithin] with r hr g h
    have hl : φ.symm (l r) ∈ F := by
      rw [c.2.2.1 _ (φ.map_target hr),φ.right_inv hr]
      have hh : 0 ≤ r := h
      simp [l,inward,z,u,v,hh]
    specialize g hl
    simpa [l,inward,φ.right_inv hr,z] using g

theorem side (a : p ∈ φ.source) (c : SurfaceChart F φ) (m : p ∈ F)
    (sl : ‖p‖ = 1 → 0 < fderiv ℝ (depth ∘ φ.symm) (φ p) inward) :
    ∀ᶠ q in 𝓝 p, ‖q‖ ≤ 1 → φ q 2 = 0 → φ q 3 = 0 → 0 ≤ φ q 0 := by
  by_cases b : ‖p‖ = 1
  · have j := φ.map_source a
    have sm := smooth c
    have d := sm.continuousOn_fderiv_of_isOpen φ.open_target (by simp)
    have t : ContinuousAt (fun y => fderiv ℝ (depth ∘ φ.symm) y inward) (φ p) :=
      (d.continuousAt (φ.open_target.mem_nhds j)).clm_apply continuousAt_const
    obtain ⟨η,hη,h⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (φ.open_target.mem_nhds j) (t (Ioi_mem_nhds (sl b))))
    have z := (c.2.2.2 p a m).mp b
    have edge : ∀ y ∈ ball (φ p) η, y 0 = 0 → y 2 = 0 → y 3 = 0 →
        (depth ∘ φ.symm) y = 0 := by
      intro y hy y0 y2 y3
      have ht := (h hy).1
      have r : φ.symm y ∈ F := by
        rw [c.2.2.1 _ (φ.map_target ht),φ.right_inv ht]
        exact ⟨y0.ge,y2,y3⟩
      have w := (c.2.2.2 _ (φ.map_target ht) r).mpr (by rw [φ.right_inv ht,y0])
      simp [depth,w]
    filter_upwards [φ.open_source.mem_nhds a,φ.continuousAt a (ball_mem_nhds _ hη)]
      with q hq q'
    intro q1 q2 q3
    apply sign z (fun y hy =>
      (sm.contDiffAt (φ.open_target.mem_nhds (h hy).1)).differentiableAt (by simp))
      (fun y hy => (h hy).2) edge q' q2 q3
    rwa [comp_apply, φ.left_inv hq, depth_nonneg]
  · have w := ((c.2.2.1 p a).mp m).1.lt_of_ne (Ne.symm (mt (c.2.2.2 p a m).mpr b))
    have d : ContinuousAt (fun y => φ y 0) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.comp (φ.continuousAt a))
    filter_upwards [d (Ioi_mem_nhds w)] with q hq
    exact fun _ _ _ => le_of_lt hq

end BoundaryPush
