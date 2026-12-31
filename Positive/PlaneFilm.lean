import Positive.PlaneCount
import Positive.PlaneTrack
import Positive.PlaneSaddle

/-!
# Following a movie of genuine plane projections

Place a numbered frame at each cut. Independently choose appropriate
local codes for each elementary event. The intervening chains of
tracked moves let us compare any two such choices at a cut.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD

namespace Positive

theorem plane_step {L L' : PlaneLevel} (s : PlaneStep L L')
    {X : Frame L.1} {Y : Frame L'.1} (hX : X.Placed L.2) (hY : Y.Placed L'.2) :
    X.Motion Y s.euler s.Rel := by
  cases s with
  | chain h => exact Frame.chain (hX.chain hY h)
  | @birth n D₀ D D' D₁ j x r a h b =>
    obtain ⟨Z,hZ⟩ := Frame.place D
    exact Frame.surround (hX.chain hZ a) (Birth.arise Z j) ((hZ.add h).chain hY b)
  | @death n D D₁ D₀ D' j x r a h b =>
    obtain ⟨Z,hZ⟩ := Frame.place D
    exact Frame.surround (hX.chain (hZ.add h) a) (Birth.disappear Z j) (hZ.chain hY b)
  | saddle _ _ a h b =>
    obtain ⟨U,V,hU,hV,t⟩ := Seat.saddle h
    exact Frame.surround (hX.chain hU a) t (hV.chain hY b)

theorem plane_film (M : PlaneMovie) {D₀ D₁ : PlaneDiagram 1} {g : ℕ}
    (empty : D₀.crossings = ∅)
    (start : M.level 0 = ⟨1,D₀⟩) (stop : M.level (Fin.last M.length) = ⟨1,D₁⟩)
    (euler : M.euler = -2 * (g : ℤ))
    (conn : ∀ T : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
      ∀ i a j b, T i a = T j b) :
    ∃ Y : Frame 1, Y.Placed D₁ ∧ ∃ f, Y.OK (1 - 2 * (g : ℤ)) f ∧ f 0 = 1 := by
  choose X placed using fun i => Frame.place (M.level i).2
  exact count_plane_movie M empty start stop euler conn X placed fun i =>
    plane_step (M.step i) (placed _) (placed _)

end Positive
