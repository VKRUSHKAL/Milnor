import Positive.Placement
import Positive.Film

/-!
# The count for a connected movie of plane diagrams

The movie begins just above a minimum. Supply its missing disk, then
add one for each birth or death and subtract one for each saddle.
Connectedness here is tested on the actual numbered plane curves.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD

namespace Positive

theorem start_level {L : PlaneLevel} {D : PlaneDiagram 1} (h : L = ⟨1,D⟩)
    (hc : D.crossings = ∅) (X : Frame L.1) (hp : X.Placed L.2) : X.OK 1 (fun _ => 1) := by
  subst L
  obtain ⟨comp,par,hm,_⟩ := hp
  have z : X.code.numCrossings = 0 := by
    by_contra hn
    let c : X.code.Crossing := ⟨0,Nat.pos_of_ne_zero hn⟩
    have he : D (comp (c,0)) (par (c,0)) ∈ D.crossings := hm.mem_crossings (c,0)
    rw [hc] at he
    exact he
  have hP : X.code.Presents X.orient D := ⟨comp,par,hm⟩
  exact X.start z ((X.code.numComponents_of_numCrossings_eq_zero z).symm.trans hP.numComponents_eq)

/-- It suffices to read each plane movie step as a framed motion. The
realization of this hypothesis is independent of connectedness. -/
theorem count_plane_movie (M : PlaneMovie) {D₀ D₁ : PlaneDiagram 1} {g : ℕ}
    (empty : D₀.crossings = ∅)
    (start : M.level 0 = ⟨1,D₀⟩) (stop : M.level (Fin.last M.length) = ⟨1,D₁⟩)
    (euler : M.euler = -2 * (g : ℤ))
    (conn : ∀ T : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b)
    (X : ∀ i, Frame (M.level i).1)
    (placed : ∀ i, (X i).Placed (M.level i).2)
    (step : ∀ i : Fin M.length, (X i.castSucc).Motion (X i.succ) (M.step i).euler (M.step i).Rel) :
    ∃ Y : Frame 1, Y.Placed D₁ ∧ ∃ f, Y.OK (1 - 2 * (g : ℤ)) f ∧ f 0 = 1 := by
  have h := through_movie (n := fun i => (M.level i).1) X
    (fun i => (M.step i).euler) (fun i => (M.step i).Rel) step conn
    (by rw [stop]; exact Nat.one_ne_zero) (start_level start empty _ (placed 0))
  let result (L : PlaneLevel) : Prop := ∃ Y : Frame L.1, Y.Placed L.2 ∧
    ∃ f, Y.OK (1 - 2 * (g : ℤ)) f ∧ f 0 = 1
  change result ⟨1,D₁⟩
  rw [← stop]
  refine ⟨_,placed (Fin.last M.length),?_⟩
  unfold PlaneMovie.euler at euler
  rw [euler,neg_mul,← sub_eq_add_neg] at h
  exact h

end Positive
