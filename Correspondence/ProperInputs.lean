import Correspondence.MoveSurface
import Correspondence.RegularImage
import Correspondence.DoubleModel

/-!
# Two boundary conventions give the same possible genera

The comparison does not involve a positive diagram, a movie, or the
genus inequality. A tangency is removed by moving only the filling.
The conclusion records how far each point moves and states that each
boundary point is fixed.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Metric Specification

namespace BoundaryPush

variable {F : Set E4} {γ : ℝ → E3} {g : ℕ}

theorem proper_of_embedded (s : Embedded F) : Proper F := by
  have n := SurfaceCheck.neat_of_regular (S := F) s
  constructor
  · intro p hp
    obtain ⟨U,f,_,a,_,j,_⟩ := s p hp
    exact ((j p a).mp hp).1
  · intro p hp
    obtain ⟨φ,a,d,i,b⟩ := n p hp
    refine ⟨φ,a,d,i,fun q hq => (b q hq).2,?_⟩
    intro q hq _
    exact mem_sphere_zero_iff_norm.symm.trans
      (SurfaceCheck.edge φ hq (fun r hr => (b r hr).1)).symm

/-- Arbitrarily small displacement in the Euclidean metric. The
diffeomorphism is of the ambient space and fixes the boundary curve.
The image of the surface, rather than the image of the entire ball,
is required to be contained in the ball. -/
theorem approximate (s : Proper F) (k : IsCompact F) {δ : ℝ} (p : 0 < δ) :
    ∃ e : E4 ≃ₜ E4, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, dist (e x) x < δ) ∧ (∀ x ∈ F, ‖x‖ = 1 → e x = x) ∧
      e '' F ∩ sphere 0 1 = F ∩ sphere 0 1 ∧ Embedded (e '' F) := by
  obtain ⟨e,d,i,b,f,j,u,v⟩ := move s k p
  exact ⟨e,d,i,b,f,j,regular u v⟩

private theorem compact (t : Genus F g) : IsCompact F := by
  obtain ⟨disk,op,⟨e⟩⟩ := (DoubleCheck.genus_iff F g).mp t
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.mp (Surface.isCompact_standard g)
  have : CompactSpace ↥(disk '' ball 0 1)ᶜ :=
    isCompact_iff_compactSpace.mp (op.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

/-- Fix the genus and the boundary curve before comparing the possible
fillings. Positivity of the diagram is not used. -/
theorem attainable :
    (∃ F, Proper F ∧ Genus F g ∧ Boundary F γ) ↔
      (∃ F, Embedded F ∧ Genus F g ∧ Boundary F γ) := by
  constructor
  · rintro ⟨F,s,t,b⟩
    obtain ⟨e,_,_,_,_,a,h⟩ := approximate s (compact t) zero_lt_one
    refine ⟨e '' F,h,?_,?_⟩
    · obtain ⟨disk,op,⟨f⟩⟩ := t
      exact ⟨disk,op,⟨(e.image F).symm.trans f⟩⟩
    · obtain ⟨H,d,i,m⟩ := b
      refine ⟨H,d,i,?_⟩
      intro x
      have z : x.val ∈ e '' F ↔ x.val ∈ F := by
        have eq := Set.ext_iff.mp a x.val
        simpa only [mem_inter_iff,x.property,and_true] using eq
      exact z.trans (m x)
  · rintro ⟨F,s,t,b⟩
    exact ⟨F,proper_of_embedded s,t,b⟩

theorem equivalent : ProperGenusBound ↔ GenusBound := by
  constructor
  · exact fun h F g γ s => h F g γ (proper_of_embedded s)
  · intro h F g γ s t p b
    obtain ⟨G,s',t',b'⟩ := attainable.mp ⟨F,s,t,b⟩
    exact h G g γ s' t' p b'

end BoundaryPush
