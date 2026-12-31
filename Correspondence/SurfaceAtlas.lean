import Correspondence.GeometricStatement
import Canon.Lemmas.Knot.LevelBordism

/-!
# The intrinsic surface in the statement

Start with simultaneous straightening charts in ordinary four-space.
The sphere is exactly the edge in those charts. Restricting them gives
a smooth surface with boundary, embedded by inclusion. The boundary
in the sense of smooth manifolds is precisely the inverse image of
the unit sphere.
-/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open GeometricCheck Metric Set Knot

namespace SurfaceCheck

variable {K : Knot.Link (𝓡 3) (sphere (0 : R4) 1) 1} {S : Set R4} {g : ℕ}

/-- A statement about one ambient coordinate chart, even away from the surface. -/
theorem edge (φ : OpenPartialHomeomorph R4 R4) {p : R4} (hp : p ∈ φ.source)
    (h : ∀ q ∈ φ.source, q ∈ closedBall 0 1 ↔ 0 ≤ φ q 0) :
    φ p 0 = 0 ↔ p ∈ sphere 0 1 := by
  have hi : φ p ∈ interior {y : R4 | 0 ≤ y 0} ↔ p ∈ interior (closedBall 0 1) := by
    rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
    change (∀ᶠ y in 𝓝 (φ p), 0 ≤ y 0) ↔ ∀ᶠ q in 𝓝 p, q ∈ closedBall 0 1
    rw [φ.eventually_nhds _ hp]
    apply Filter.eventually_congr
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact (h q hq).symm
  rw [interior_halfSpace, interior_closedBall _ one_ne_zero] at hi
  change 0 < φ p 0 ↔ p ∈ ball 0 1 at hi
  rw [mem_ball_zero_iff] at hi
  have hb := h p hp
  rw [mem_closedBall_zero_iff] at hb
  rw [mem_sphere_zero_iff_norm]
  exact ⟨fun z => le_antisymm (hb.mpr z.ge) (not_lt.mp (mt hi.mpr (not_lt.mpr z.le))),
    fun z => le_antisymm (not_lt.mp (mt hi.mp (not_lt.mpr z.ge))) (hb.mp z.le)⟩

/-- Repackage the pointwise condition as the two actual chart images. -/
theorem images (h : Neat S) (p : R4) (hp : p ∈ S) :
    ∃ φ : OpenPartialHomeomorph R4 R4,
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨φ,u,d,d',b⟩ := h p hp
  have img (A B : Set R4) (e : ∀ x ∈ φ.source, x ∈ A ↔ φ x ∈ B) :
      φ '' (φ.source ∩ A) = φ.target ∩ B := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨φ.map_source hx,(e x hx).mp hx'⟩
    · rintro ⟨hy,hy'⟩
      have hx := φ.map_target hy
      exact ⟨φ.symm y,⟨hx,(e _ hx).mpr (by rwa [φ.right_inv hy])⟩,φ.right_inv hy⟩
  exact ⟨φ,u,d,d',img _ _ (fun x hx => (b x hx).1),img _ _ (fun x hx => (b x hx).2)⟩

private theorem half_plane (h : Neat S) (x : S) :
    ∃ d : Manifold.HalfPlaneChart flatPlaneIncl flatPlaneProj S x,
      flatPlaneProj (d.toFlat x) 0 = 0 ↔ (x : R4) ∈ sphere 0 1 := by
  obtain ⟨φ,hx,d,d',b⟩ := h x x.property
  refine ⟨⟨φ,hx,d,d',flatPlaneProj_flatPlaneIncl,?_⟩,?_⟩
  · ext y
    change y ∈ φ '' (φ.source ∩ S) ↔
      y ∈ φ.target ∩ {y | flatPlaneIncl (flatPlaneProj y) = y ∧ 0 ≤ flatPlaneProj y 0}
    simp only [mem_inter_iff, mem_ofPred_eq, flatPlaneIncl_flatPlaneProj_eq_iff,
      flatPlaneProj_apply_zero]
    constructor
    · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
      obtain ⟨a,c,e⟩ := (b q hq).2.mp hq'
      exact ⟨φ.map_source hq,⟨c,e⟩,a⟩
    · rintro ⟨hy,⟨c,e⟩,a⟩
      have ht := φ.map_target hy
      refine ⟨φ.symm y,⟨ht,(b _ ht).2.mpr ?_⟩,φ.right_inv hy⟩
      rw [φ.right_inv hy]
      exact ⟨a,c,e⟩
  · rw [flatPlaneProj_apply_zero]
    exact edge φ hx (fun q hq => (b q hq).1)

/-- The subset has the smooth atlas and boundary required by the manuscript.
The differential of the inclusion is injective at boundary points as well. -/
theorem atlas (h : Neat S) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) S,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ S ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : S → R4) ∧
      (∀ x : S, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, R4) (Subtype.val : S → R4) x)) ∧
      (𝓡∂ 2).boundary S = Subtype.val ⁻¹' sphere 0 1 :=
  Manifold.exists_chartedSpace_of_halfPlaneChart (half_plane h)

/-- The topology on the subset supports an oriented surface atlas.
The differential-geometric meaning of orientation is the existence of
tangent-space orientations locally constant in smooth coordinates. -/
def Orientable (S : Set R4) : Prop :=
  ∃ cs : ChartedSpace (EuclideanHalfSpace 2) S, letI := cs
    ∃ hm : IsManifold (𝓡∂ 2) ∞ S, letI := hm
      Manifold.IsOrientableB (𝓡∂ 2) S

theorem oriented (f : Knot.IsSliceSurface K S g) : Orientable S := by
  obtain ⟨cs,hm,_⟩ := atlas (filling_iff.mp f).1
  let _ := cs
  have _ := hm
  exact ⟨cs,hm,f.2.2.isOrientable⟩


end SurfaceCheck
