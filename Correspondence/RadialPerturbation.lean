import Correspondence.Proper
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Small radial perturbations of the ambient space

For a smooth compactly supported function h and any positive displacement
bound, x ↦ (1 - ε h x) x is a global diffeomorphism for some ε > 0.
The operator norm bound is used twice, for global invertibility and for
smoothness of the inverse.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology ContDiff NNReal
open Set Function Specification

namespace BoundaryPush

private theorem smooth_inverse {V : E4 → E4} (d : ContDiff ℝ ∞ V)
    (b : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2) :
    ∃ e : E4 ≃ₜ E4, (∀ x, e x = x - V x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let L := ContinuousLinearEquiv.refl ℝ E4
  let f : E4 → E4 := fun x => x - V x
  have vd : Differentiable ℝ V := d.differentiable (by simp)
  have lip : LipschitzWith (1 / 2) V :=
    lipschitzWith_of_nnnorm_fderiv_le vd fun x => by
      rw [← NNReal.coe_le_coe]
      simpa using b x
  have c : ApproximatesLinearOn f (L : E4 →L[ℝ] E4) univ (1 / 2) := by
    intro x _ y _
    have h : f x - f y - L (x - y) = V y - V x := by
      change x - V x - (y - V y) - (x - y) = _
      abel
    change ‖f x - f y - L (x - y)‖ ≤ _
    rw [h, norm_sub_rev]
    exact lip.norm_sub_le x y
  have sz : (1 / 2 : ℝ≥0) < ‖(L.symm : E4 →L[ℝ] E4)‖₊⁻¹ := by
    change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E4‖₊⁻¹
    norm_num
  let e := c.toHomeomorph f (Or.inr sz)
  have d' : ContDiff ℝ ∞ e := contDiff_id.sub d
  refine ⟨e,fun _ => rfl,d',?_⟩
  have ex : ∀ x, ∃ A : E4 ≃L[ℝ] E4, HasFDerivAt e (A : E4 →L[ℝ] E4) x := by
    intro x
    let A := ContinuousLinearMap.id ℝ E4 - fderiv ℝ V x
    have a : HasFDerivAt e A x := (hasFDerivAt_id x).sub (vd x).hasFDerivAt
    have inj : Injective A := by
      intro u v eq
      have z : A (u - v) = 0 := by rw [map_sub,eq,sub_self]
      change u - v - fderiv ℝ V x (u - v) = 0 at z
      have h := (fderiv ℝ V x).le_opNorm (u - v)
      have h' := mul_le_mul_of_nonneg_right (b x) (norm_nonneg (u - v))
      rw [← sub_eq_zero.mp z] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u - v)]))
    let B := (LinearEquiv.ofInjectiveEndo (A : E4 →ₗ[ℝ] E4) inj).toContinuousLinearEquiv
    exact ⟨B,a⟩
  choose A hA using ex
  exact e.contDiff_symm hA d'

private theorem factor (a b c : ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε * a < 1 ∧ ε * b < δ ∧ ε * c ≤ 1 / 2 := by
  let M := |a| + |b| + |c| + 1
  have m : 0 < M := by unfold M; positivity
  let ε := min δ (1 / 2) / M
  have ep : 0 < ε := div_pos (lt_min pos (by norm_num)) m
  have small {x : ℝ} (hx : x < M) : ε * x < min δ (1 / 2) := by
    have h₁ := mul_lt_mul_of_pos_left hx ep
    rwa [show ε * M = min δ (1 / 2) from div_mul_cancel₀ _ m.ne'] at h₁
  have ma : a < M := by unfold M; linarith only [le_abs_self a,abs_nonneg b,abs_nonneg c]
  have mb : b < M := by unfold M; linarith only [le_abs_self b,abs_nonneg a,abs_nonneg c]
  have mc : c < M := by unfold M; linarith only [le_abs_self c,abs_nonneg b,abs_nonneg a]
  exact ⟨ε,ep,(small ma).trans (lt_of_le_of_lt (min_le_right _ _) (by norm_num)),
    (small mb).trans_le (min_le_left _ _),(small mc).le.trans (min_le_right _ _)⟩

private theorem scale {V : E4 → E4} {ε : ℝ} (d : ContDiff ℝ ∞ V)
    (ep : 0 < ε) (c : ∀ x, ε * ‖fderiv ℝ V x‖ ≤ 1 / 2) :
    ∃ e : E4 ≃ₜ E4, (∀ x, e x = x - ε • V x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  apply smooth_inverse (V := fun x => ε • V x) (d.const_smul ε)
  intro x
  have u := ((d.differentiable (by simp)) x).hasFDerivAt.fun_const_smul ε
  rw [u.fderiv,norm_smul,Real.norm_of_nonneg ep.le]
  exact c x

private theorem scaled {V : E4 → E4} (d : ContDiff ℝ ∞ V) (k : HasCompactSupport V)
    (a : ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (ε : ℝ) (e : E4 ≃ₜ E4), 0 < ε ∧ ε * a < 1 ∧
      (∀ x, e x = x - ε • V x) ∧ (∀ x, dist (e x) x < δ) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨b,hb⟩ := k.exists_bound_of_continuous d.continuous
  obtain ⟨c,hc⟩ := (k.fderiv ℝ).exists_bound_of_continuous (d.continuous_fderiv (by simp))
  obtain ⟨ε,ep,ea,eb,ec⟩ := factor a b c pos
  have bd (x : E4) := (mul_le_mul_of_nonneg_left (hc x) ep.le).trans ec
  obtain ⟨e,he,de,di⟩ := scale d ep bd
  refine ⟨ε,e,ep,ea,he,?_,de,di⟩
  intro x
  rw [he,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg ep.le]
  exact (mul_le_mul_of_nonneg_left (hb x) ep.le).trans_lt eb

private def field (h : E4 → ℝ) : E4 → E4 := fun x => h x • x

private theorem field_cont {h : E4 → ℝ} (d : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (field h) := by
  exact d.smul (contDiff_id : ContDiff ℝ ∞ (id : E4 → E4))

private theorem field_compact {h : E4 → ℝ} (k : HasCompactSupport h) :
    HasCompactSupport (field h) := by
  apply k.mono
  intro x hx h0
  exact hx (by change h x = 0 at h0; simp [field,h0])

private theorem field_calc (h : E4 → ℝ) (ε : ℝ) (x : E4) :
    x - ε • field h x = (1 - ε * h x) • x := by
  unfold field
  rw [sub_smul, one_smul, mul_smul]

theorem perturb {h : E4 → ℝ} (d : ContDiff ℝ ∞ h) (k : HasCompactSupport h)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ (ε : ℝ) (e : E4 ≃ₜ E4), 0 < ε ∧ (∀ x, ε * h x < 1) ∧
      (∀ x, e x = (1 - ε * h x) • x) ∧ (∀ x, dist (e x) x < δ) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨a,ha⟩ := k.exists_bound_of_continuous d.continuous
  obtain ⟨ε,e,ep,ea,he,dist,de,di⟩ := scaled (V := field h) (field_cont d) (field_compact k) a pos
  refine ⟨ε,e,ep,?_,fun x => (he x).trans (field_calc h ε x),dist,de,di⟩
  intro x
  have hx := ha x
  rw [Real.norm_eq_abs] at hx
  exact (mul_le_mul_of_nonneg_left ((le_abs_self (h x)).trans hx) ep.le).trans_lt ea

end BoundaryPush
