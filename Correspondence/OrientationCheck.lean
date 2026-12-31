import Canon.Lemmas.Knot.Stereographic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The sign of the actual stereographic parametrization

The orientation on the sphere is outward normal first in the ordered
coordinates of four-space. We check its sign at every point in the
stereographic chart, using the exact map used for knots in the proof.
-/

set_option autoImplicit false
noncomputable section
namespace OrientationCheck
open Knot
open scoped ContDiff InnerProductSpace
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Ordered rows are the position vector followed by the three coordinate
derivatives. For a map to the unit sphere the first row is its outward normal. -/
def frame (f : R3 → R4) (x : R3) : M4 :=
  Matrix.of ![fun j => f x j,
    fun j => fderiv ℝ f x (EuclideanSpace.single 0 1) j,
    fun j => fderiv ℝ f x (EuclideanSpace.single 1 1) j,
    fun j => fderiv ℝ f x (EuclideanSpace.single 2 1) j]

private def scale (x : R3) := ‖x‖ ^ 2 + 1

private def coeff (r a b c : ℝ) : M4 :=
  !![r,0,0,0; a,r,0,0; b,0,r,0; c,0,0,r]

private theorem det_coeff (r a b c : ℝ) : (coeff r a b c).det = r ^ 4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [coeff, Matrix.det_fin_three]
  ring

private theorem det_numerator (a b c z : ℝ) :
    Matrix.det !![2*a,2*b,2*c,z-1; 2,0,0,2*a; 0,2,0,2*b; 0,0,2,2*c] =
      8 * (2 * (a ^ 2 + b ^ 2 + c ^ 2) - z + 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private theorem d_vec (x v : R3) :
    fderiv ℝ stereoVec x v = !₂[2 * v 0, 2 * v 1, 2 * v 2, 2 * ⟪x,v⟫_ℝ] := by
  have h := (contDiff_stereoVec.differentiable (by simp) x).hasFDerivAt
  have hC (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h
  have hj (i : Fin 3) :
      HasFDerivAt (fun y : R3 => 2 * y i) ((2 : ℝ) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul 2
  have hk : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  ext i
  fin_cases i
  · exact DFunLike.congr_fun ((hj 0).unique (hC 0)).symm v
  · exact DFunLike.congr_fun ((hj 1).unique (hC 1)).symm v
  · exact DFunLike.congr_fun ((hj 2).unique (hC 2)).symm v
  · simpa [two_smul,two_mul] using DFunLike.congr_fun (hC 3 |>.unique hk) v

private theorem det_vec (x : R3) : (frame stereoVec x).det = 8 * scale x := by
  have eq : frame stereoVec x =
      !![2*x 0,2*x 1,2*x 2,‖x‖^2-1; 2,0,0,2*x 0; 0,2,0,2*x 1; 0,0,2,2*x 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, d_vec, EuclideanSpace.inner_single_right, stereoVec]
  rw [eq,det_numerator,scale,norm_sq_eq_sum_three]
  ring

private theorem product (u : R3 → ℝ) (f : R3 → R4) {x : R3}
    (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f x) :
    frame (u • f) x =
      coeff (u x) (fderiv ℝ u x (EuclideanSpace.single 0 1))
        (fderiv ℝ u x (EuclideanSpace.single 1 1)) (fderiv ℝ u x (EuclideanSpace.single 2 1))
        * frame f x := by
  ext i j
  fin_cases i <;> simp [frame, Matrix.mul_apply, Fin.sum_univ_four, coeff, fderiv_smul hu hf,
    add_comm]

/-- In particular a positive crossing viewed from higher third coordinate
has the sign corresponding to the boundary orientation in the paper. -/
theorem determinant (x : R3) :
    (frame (fun y => (stereoInv y).val) x).det = 8 / (‖x‖ ^ 2 + 1) ^ 3 := by
  have hp : 0 < scale x := by unfold scale; positivity
  have u : DifferentiableAt ℝ scale x :=
    ((differentiableAt_id (x := x)).norm_sq ℝ).add_const 1
  have d := contDiff_coe_stereoInv.differentiable (by simp) x
  have eq : scale • (fun y => (stereoInv y).val) = stereoVec := by
    funext y
    change scale y • (stereoInv y).val = stereoVec y
    rw [stereoInv_coe, scale, smul_inv_smul₀ (by positivity)]
  have t := congrArg Matrix.det (product _ _ u d)
  rw [eq,det_vec, Matrix.det_mul,det_coeff] at t
  change _ = 8 / scale x ^ 3
  apply (eq_div_iff (pow_pos hp 3).ne').mpr
  apply mul_left_cancel₀ hp.ne'
  rw [show scale x * 8 = 8 * scale x by ring, t]
  ring

theorem positive (x : R3) : 0 < (frame (fun y => (stereoInv y).val) x).det := by
  rw [determinant]
  positivity

end OrientationCheck

namespace OrientationCheck

/-- In the half-space of the manuscript, adopt the boundary coordinates
(x₂, −x₃, x₄). Together with the first outward normal they give the ambient
orientation. The last coordinate still orders the two branches. -/
theorem boundary_frame :
    (!![(-1:ℝ),0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]).det = 1 := by
  have e : !![(-1:ℝ),0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1] =
      Matrix.diagonal ![(-1:ℝ),1,-1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e,Matrix.det_diagonal,Fin.prod_univ_four]
  change (-1:ℝ) * 1 * (-1) * 1 = 1
  norm_num

/-- In the projection half-space the end normal points inward. For the
upper tangent (a,b) and lower tangent (c,d) in (x₂,x₃) the corresponding
end determinant is the negative of the writhe determinant in (x₂,−x₃). -/
theorem outside_end (a b c d : ℝ) :
    (!![(1:ℝ),0,0; 0,a,b; 0,c,d]).det = -(!![a,-b; c,-d]).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp
  ring

end OrientationCheck
