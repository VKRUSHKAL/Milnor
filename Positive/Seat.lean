import Canon.Lemmas.Diagram.SaddleResolve
import Canon.Lemmas.Diagram.SaddleStations
import Canon.Lemmas.Diagram.SaddleSwitch
import Canon.Lemmas.Diagram.SaddleShare

/-!
# A plane saddle as the two smoothings of a single auxiliary crossing

Adapted from Quantum topology in Lean,
Canon/Lemmas/Diagram/SaddleBridge.lean, copyright 2026 Anthropic PBC,
Apache-2.0. These three geometric lemmas have been isolated and placed
in a separate namespace. Only the geometric prerequisites are imported.
See the distribution notice.
-/

set_option autoImplicit false
open Metric Set Diagram Diagram.PlaneDiagram
namespace Positive
namespace Seat
variable {n n' : ℕ}

/-- Four points in counterclockwise order on a circle are different. -/
theorem ccw_injective {a : Fin 4 → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 < r) (h : IsCcwOn a x r) : Function.Injective a := by
  obtain ⟨α, hα, hlt, ha⟩ := h
  have key : ∀ k k' : Fin 4, k < k' → a k ≠ a k' := by
    intro k k' hkk' heq
    rw [ha k, ha k', add_right_inj] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hang : (α k : Real.Angle) = α k' :=
      Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' h0) (mul_left_cancel₀ hr.ne' h1)
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
    obtain ⟨m, hm⟩ := hang
    have e1 : α k < α k' := hα hkk'
    have e2 : α k' ≤ α 3 := hα.monotone (Fin.le_last k')
    have e3 : α 0 ≤ α k := hα.monotone (Fin.zero_le k)
    have hm0 : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hm1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm0' : m < 0 := by exact_mod_cast hm0
    have hm1' : -1 < m := by exact_mod_cast hm1
    omega
  intro k k' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt
  · exact key k k' hlt' heq
  · exact key k' k hgt heq.symm

/-- **The code of a saddle.**  Let `a 0`, `a 1`, `a 2`, `a 3` be four different points of the
circle of radius `r` about `x`.  Let the plane diagrams `D` and `D'` have the same branches, with
the same directions and overcrossings, off the open disc; let `D` consist, in the closed disc, of
an arc from `a 0` to `a 3` and an arc from `a 2` to `a 1`, and `D'` of an arc from `a 0` to `a 1`
and an arc from `a 2` to `a 3`, all without crossings; let a straight segment join the two arcs of
`D` on their right.  Then there is a code `Q` with a crossing `c`, placed on both diagrams off
the disc with every dart on a common branch, such that `D` consists, in the disc, of the two arcs
of the `0`-smoothing of `c`, and `D'` of the two arcs of the `1`-smoothing. -/
theorem exists_saddleCode {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {a : ZMod 4 → EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ j, a j ∈ sphere x r) (hinj : Function.Injective a)
    (h1 : ∀ i s, D i s ∉ ball x r →
      ∃ j t, D.SameBranch D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (h2 : ∀ j t, D' j t ∉ ball x r →
      ∃ i s, D.SameBranch D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (hD : D.HasArcsIn x r ![a 0, a 2] ![a 3, a 1])
    (hD' : D'.HasArcsIn x r ![a 0, a 2] ![a 1, a 3])
    (hb : D.HasRightBridgeIn x r (a 0) (a 2)) :
    ∃ (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) (comp : Q.Dart → Fin n)
      (par : Q.Dart → ℝ) (comp' : Q.Dart → Fin n') (par' : Q.Dart → ℝ),
      Q.IsSaddleMarking c out D x r comp par ∧ Q.HasSaddleArcs c false D x r comp par ∧
        Q.IsSaddleMarking c out D' x r comp' par' ∧ Q.HasSaddleArcs c true D' x r comp' par' ∧
        ∀ d, D.SameBranch D' (comp d) (par d) (comp' d) (par' d) := by
  obtain ⟨Q, c, out, comp, par, hodd, hm, hpos⟩ := D.exists_isSaddleMarking ha hinj hD hb
  obtain ⟨comp', par', hm', hsb⟩ := hm.transfer hD'.1 h1 h2
  have hpos' : ∀ j, D' (comp' (c, j)) (par' (c, j)) = a j := fun j =>
    (hsb (c, j)).1.trans (hpos j)
  have hov : ∀ j : ZMod 4, Q.isOver (c, j) = (decide (j = 1 ∨ j = 3) == false) := fun j => by
    rw [Q.isOver_eq, hodd]
  have hs0f : Q.smooth (fun _ => false) (c, 0) = (c, 3) := by
    unfold PD.smooth
    rw [hov]
    rfl
  have hs2f : Q.smooth (fun _ => false) (c, 2) = (c, 1) := by
    unfold PD.smooth
    rw [hov]
    rfl
  have hs0t : Q.smooth (fun _ => true) (c, 0) = (c, 1) := by
    unfold PD.smooth
    rw [hov]
    rfl
  have hs2t : Q.smooth (fun _ => true) (c, 2) = (c, 3) := by
    unfold PD.smooth
    rw [hov]
    rfl
  refine ⟨Q, c, out, comp, par, comp', par', hm, hm.hasSaddleArcs ?_, hm',
    hm'.hasSaddleArcs ?_, hsb⟩
  · rw [hs0f, hs2f, hpos, hpos, hpos, hpos]
    exact hD
  · rw [hs0t, hs2t, hpos', hpos', hpos', hpos']
    exact hD'

/-- **The code of a saddle read in either direction.**  Let the plane diagrams `D` and `D'`
differ by a saddle in a round disc, read from `D` to `D'` or from `D'` to `D`.  Then there is a
code `Q` with a crossing `c`, placed on both diagrams off the disc with every dart on a common
branch, such that `D` consists, in the disc, of the two arcs of the `0`-smoothing of `c`, and `D'`
of the two arcs of the `1`-smoothing.

In both directions the four darts at `c` sit at the four points of the boundary circle in their
counterclockwise order, and the segment that joins the two arcs of the first diagram of the saddle
on their right is handed to the code: for the saddle read backwards, `Q` is the code of the saddle
read forwards with the crossing `c` changed, which exchanges its two smoothings. -/
theorem exists_saddleCode_of_isSaddleIn {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r) :
    ∃ (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) (comp : Q.Dart → Fin n)
      (par : Q.Dart → ℝ) (comp' : Q.Dart → Fin n') (par' : Q.Dart → ℝ),
      Q.IsSaddleMarking c out D x r comp par ∧ Q.HasSaddleArcs c false D x r comp par ∧
        Q.IsSaddleMarking c out D' x r comp' par' ∧ Q.HasSaddleArcs c true D' x r comp' par' ∧
        (∀ d, D.SameBranch D' (comp d) (par d) (comp' d) (par' d)) ∧
        (∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t) ∧
        ∀ j t, D' j t ∉ ball x r → ∃ i s, D.SameBranch D' i s j t := by
  rcases h with ⟨hr, h1, h2, a, hccw, hD, hD', hb⟩ | ⟨hr, h1, h2, a, hccw, hD', hD, hb⟩
  · obtain ⟨Q, c, out, comp, par, comp', par', hm, ha0, hm', ha1, hsb⟩ :=
      exists_saddleCode (fun j => hccw.mem_sphere hr.le j) (ccw_injective hr hccw) h1 h2 hD hD' hb
    exact ⟨Q, c, out, comp, par, comp', par', hm, ha0, hm', ha1, hsb,
      fun i s hs => (h1 i s hs).imp fun j hj => hj.imp fun t ht => ht.1,
      fun j t ht => (h2 j t ht).imp fun i hi => hi.imp fun s hs => hs.1⟩
  · obtain ⟨Q, c, out, comp', par', comp, par, hm', ha0, hm, ha1, hsb⟩ :=
      exists_saddleCode (fun j => hccw.mem_sphere hr.le j) (ccw_injective hr hccw) h1 h2 hD' hD hb
    refine ⟨Q.crossingChange c, c, out, comp, par, comp', par', hm.crossingChange,
      ha1.crossingChange, hm'.crossingChange, ha0.crossingChange, fun d => (hsb d).symm,
      fun i s hs => ?_, fun j t ht => ?_⟩
    · obtain ⟨j, t, hb, -⟩ := h2 i s hs
      exact ⟨j, t, hb.symm⟩
    · obtain ⟨i, s, hb, -⟩ := h1 j t ht
      exact ⟨i, s, hb.symm⟩

end Seat
end Positive
