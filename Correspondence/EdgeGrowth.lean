import Correspondence.Proper
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A nonnegative function growing at least linearly in an inward coordinate

Sum the inward coordinates in finitely many surface charts, with a bump
function for each chart. On the surface the summands are nonnegative.
At each boundary point one bump is identically one nearby.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology ContDiff
open Metric Set Filter Specification

namespace BoundaryPush

variable {F : Set E4}

/-- One cutoff inward coordinate, extended by zero. -/
private theorem summand {p : E4} (hp : p ∈ F) (s : Proper F) :
    ∃ (U : Set E4) (f : E4 → ℝ) (φ : OpenPartialHomeomorph E4 E4),
      IsOpen U ∧ p ∈ U ∧ U ⊆ φ.source ∧ SurfaceChart F φ ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x ∈ F, 0 ≤ f x) ∧ (∀ x ∈ F, ‖x‖ = 1 → f x = 0) ∧
      ∀ x ∈ U, f x = φ x 0 := by
  obtain ⟨φ,a,c⟩ := s.2 p hp
  obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (φ.open_source.mem_nhds a)
  let b : ContDiffBump p := ⟨r/2, r, half_pos pr, half_lt_self pr⟩
  let f := fun x : E4 => b x * φ x 0
  have supp : tsupport b ⊆ φ.source := by rw [b.tsupport_eq];exact sub
  have z (x : E4) (hx : x ∉ φ.source) : f =ᶠ[𝓝 x] fun _ => 0 := by
    have w : x ∈ (tsupport b)ᶜ := fun h => hx (supp h)
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds w] with y hy
    simp only [f,image_eq_zero_of_notMem_tsupport hy,zero_mul]
  refine ⟨ball p b.rIn,f,φ,isOpen_ball,mem_ball_self b.rIn_pos,?_,c,?_,?_,?_,?_,?_⟩
  · exact fun x hx => sub (mem_closedBall.mpr ((mem_ball.mp hx).le.trans b.rIn_lt_rOut.le))
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ φ.source
    · have dx := c.1.contDiffAt (φ.open_source.mem_nhds hx)
      exact b.contDiffAt.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.comp x dx)
    · exact contDiffAt_const.congr_of_eventuallyEq (z x hx)
  · exact HasCompactSupport.mul_right (f' := fun x => φ x 0) b.hasCompactSupport
  · intro x hx
    by_cases a : x ∈ φ.source
    · exact mul_nonneg b.nonneg ((c.2.2.1 x a).mp hx).1
    · exact (z x a).eq_of_nhds.ge
  · intro x hx e
    by_cases a : x ∈ φ.source
    · unfold f
      rw [(c.2.2.2 x a hx).mp e,mul_zero]
    · exact (z x a).eq_of_nhds
  · intro x hx
    unfold f
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]

/-- A lower bound in one inward coordinate at each point suffices.
The same function works simultaneously at every point of the boundary. -/
theorem growth (s : Proper F) (k : IsCompact F) :
    ∃ h : E4 → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x ∈ F, 0 ≤ h x) ∧ (∀ x ∈ F, ‖x‖ = 1 → h x = 0) ∧
      ∀ p ∈ F, ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ SurfaceChart F φ ∧
        ∀ᶠ x in 𝓝 p, x ∈ F → φ x 0 ≤ h x := by
  classical
  choose U f φ op mem sub ch d c nn z eq using fun p : F => summand p.property s
  obtain ⟨t,cover⟩ := k.elim_finite_subcover U op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  refine ⟨fun x => ∑ i ∈ t, f i x,ContDiff.sum (fun i _ => d i),?_,?_,?_,?_⟩
  · have r := HasCompactSupport.finset_sum (s := t) (fun i _ => c i)
    rw [show (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i by ext x;rw [Finset.sum_apply]]
    exact r
  · exact fun x hx => Finset.sum_nonneg fun i _ => nn i x hx
  · exact fun x hx e => Finset.sum_eq_zero fun i _ => z i x hx e
  · intro p hp
    obtain ⟨i,hp'⟩ := mem_iUnion.mp (cover hp)
    obtain ⟨hi,hpi⟩ := mem_iUnion.mp hp'
    refine ⟨φ i,sub i hpi,ch i,?_⟩
    filter_upwards [(op i).mem_nhds hpi] with x hx
    intro a
    rw [← eq i x hx]
    exact Finset.single_le_sum (fun j _ => nn j x a) hi

end BoundaryPush
