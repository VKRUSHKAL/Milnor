import Correspondence.EdgeGrowth
import Correspondence.RadialPerturbation
import Correspondence.RegularEquations

/-!
# Moving a possibly tangent surface relative to its boundary

After the small ambient perturbation the depth in the ball grows at
least linearly in a local inward coordinate. The sphere still meets
the surface in exactly the original subset, pointwise fixed.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology ContDiff
open Set Metric Filter Function Specification SurfaceCheck

namespace BoundaryPush

variable {F : Set E4}

private theorem transport (e : E4 ≃ₜ E4) (d : ContDiff ℝ ∞ e) (i : ContDiff ℝ ∞ e.symm)
    (b : ∀ x ∈ F, ‖e x‖ = 1 ↔ ‖x‖ = 1) {φ : OpenPartialHomeomorph E4 E4}
    (c : SurfaceChart F φ) :
    SurfaceChart (e '' F) (e.symm.toOpenPartialHomeomorph.trans φ) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact c.1.comp i.contDiffOn fun x hx => hx.2
  · exact d.comp_contDiffOn (c.2.1.mono fun x hx => hx.1)
  · intro x hx
    have m : x ∈ e '' F ↔ e.symm x ∈ F := by
      rw [← e.injective.mem_set_image (s := F) (a := e.symm x), e.apply_symm_apply]
    exact m.trans (c.2.2.1 _ hx.2)
  · rintro _ hx ⟨x,hxF,rfl⟩
    change ‖e x‖ = 1 ↔ φ (e.symm (e x)) 0 = 0
    have a : e.symm (e x) ∈ φ.source := hx.2
    rw [e.symm_apply_apply] at a ⊢
    exact (b x hxF).trans (c.2.2.2 _ a hxF)

def GrowsInward (S : Set E4) : Prop :=
  ∀ p ∈ S, ∃ (φ : OpenPartialHomeomorph E4 E4) (ε : ℝ),
    p ∈ φ.source ∧ SurfaceChart S φ ∧ 0 < ε ∧
      ∀ᶠ x in 𝓝 p, x ∈ S → ε * φ x 0 ≤ depth x

theorem move (s : Proper F) (k : IsCompact F) {δ : ℝ} (small : 0 < δ) :
    ∃ e : E4 ≃ₜ E4, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, dist (e x) x < δ) ∧ (∀ p ∈ F, ‖p‖ = 1 → e p = p) ∧
      (e '' F ∩ sphere 0 1 = F ∩ sphere 0 1) ∧
      (∀ p ∈ e '' F, ‖p‖ ≤ 1) ∧ GrowsInward (e '' F) := by
  obtain ⟨h,d,c,nn,z,g⟩ := growth s k
  obtain ⟨ε,e,a,u,r,l,de,di⟩ := perturb d c small
  have fixed (x : E4) (hx : x ∈ F) (e₁ : ‖x‖ = 1) : e x = x := by
    simp [r,z x hx e₁]
  have le (x : E4) (hx : x ∈ F) : ‖e x‖ ≤ ‖x‖ := by
    rw [r,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (u x).le)]
    exact mul_le_of_le_one_left (norm_nonneg x)
      (sub_le_self _ (mul_nonneg a.le (nn x hx)))
  have edge (x : E4) (hx : x ∈ F) : ‖e x‖ = 1 ↔ ‖x‖ = 1 := by
    refine ⟨fun h₁ => le_antisymm (s.1 x hx) (h₁ ▸ le x hx),?_⟩
    intro hx'
    rwa [fixed x hx hx']
  refine ⟨e,de,di,l,fixed,?_,?_,?_⟩
  · ext y
    simp only [mem_inter_iff,mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,b⟩
      rw [fixed _ hx ((edge _ hx).mp b)]
      exact ⟨hx,(edge _ hx).mp b⟩
    · rintro ⟨hy,b⟩
      exact ⟨⟨y,hy,fixed y hy b⟩,b⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (le x hx).trans (s.1 x hx)
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨φ,ap,cp,gp⟩ := g p hp
    refine ⟨e.symm.toOpenPartialHomeomorph.trans φ, ε, ⟨mem_univ _,?_⟩,
      transport e de di edge cp, a, ?_⟩
    · change e.symm (e p) ∈ φ.source
      rwa [e.symm_apply_apply]
    · have t : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
        simpa only [e.symm_apply_apply] using (e.symm.continuous.continuousAt (x := e p)).tendsto
      filter_upwards [t.eventually gp] with y hy
      rintro ⟨x,hx,rfl⟩
      rw [e.symm_apply_apply] at hy
      change ε * φ (e.symm (e x)) 0 ≤ depth (e x)
      rw [e.symm_apply_apply]
      apply (mul_le_mul_of_nonneg_left (hy hx) a.le).trans
      have v : ‖e x‖ ≤ 1 - ε * h x := by
        rw [r,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (u x).le)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr (u x).le) (s.1 x hx)
      have w : ‖e x‖ ≤ 1 := (le x hx).trans (s.1 x hx)
      unfold depth
      nlinarith [norm_nonneg (e x)]

end BoundaryPush
