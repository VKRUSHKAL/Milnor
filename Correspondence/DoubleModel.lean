import Correspondence.Specification
import Correspondence.GeometricStatement
import Canon.Lemmas.Surface.StandardModel

/-!
# The independent double and the algebraic surface model

Map the two copies to the upper and lower graphs of the square root.
This identifies precisely the points glued by the definition. The
continuous bijection from the compact quotient to the Hausdorff model
is a homeomorphism. It carries one deleted disk to one deleted disk.
-/

set_option autoImplicit false
noncomputable section
open Specification Metric Set Surface.StandardModel
namespace DoubleCheck

variable {g : ℕ}

/-- Centers and radii put every closed hole strictly inside the unit
disk, with a positive gap between any two. For g = 0 there is no i. -/
theorem placement (i : Fin g) :
    0 < radius g ∧ |center g i| + radius g < 1 ∧
    ∀ j, j ≠ i → 2 * radius g < |center g i - center g j| := by
  have l : -1 < center g i - radius g := neg_one_lt_centre_sub_radius i
  have u : center g i + radius g < 1 := centre_add_radius_lt_one i
  have r : 0 < radius g := radius_pos i
  refine ⟨r,?_,?_⟩
  · rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith
  · intro j h
    have s : 3 * radius g < |center g i - center g j| :=
      three_radius_lt_abs_centre_sub h.symm
    linarith

theorem over_base (g : ℕ) (z : ℂ) : z ∈ region g ↔ 0 ≤ profile g z.re z.im := by
  rw [profile_nonneg_iff]
  change _ ∧ _ ↔ _ ∧ _
  constructor
  · rintro ⟨h,b⟩
    exact ⟨by linarith,fun i => sub_nonneg.mpr (b i)⟩
  · rintro ⟨h,b⟩
    exact ⟨by linarith,fun i => sub_nonneg.mp (b i)⟩

theorem over_rim (g : ℕ) (z : ℂ) : rim g z ↔ profile g z.re z.im = 0 := by
  rw [profile_eq_zero_iff,rim]
  apply or_congr
  · constructor <;> intro e <;> linarith
  · exact exists_congr (fun _ => sub_eq_zero.symm)

private theorem compact (g : ℕ) : IsCompact (region g) := by
  let π : E3 → ℂ := fun q => ⟨q 0,q 1⟩
  have cont : Continuous π := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.prodMk
        (EuclideanSpace.proj (1 : Fin 3)).continuous)
  have im : π '' carrier g = region g := by
    ext z
    rw [over_base]
    constructor
    · rintro ⟨q,hq,rfl⟩
      show 0 ≤ profile g (q 0) (q 1)
      change q 2 ^ 2 = profile g (q 0) (q 1) at hq
      rw [← hq]
      exact sq_nonneg _
    · intro h
      exact ⟨sheet g 1 z,sheet_mem_carrier (by norm_num) h,rfl⟩
  rw [← im]
  exact (isCompact_carrier g).image cont

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def face (x : Bool × region g) : Surface.standard g :=
  ⟨sheet g (sign x.1) x.2, sheet_mem_carrier
    (by cases x.1 <;> norm_num [sign]) ((over_base g _).mp x.2.property)⟩

private theorem continuous_face (g : ℕ) : Continuous (@face g) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  exact ((continuous_sheet g (sign b)).comp continuous_subtype_val).subtype_mk _

/-- Equality of images is exactly equality in the double. -/
private theorem face_iff (x y : Bool × region g) : face x = face y ↔ (glue g).r x y := by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  change _ ↔ u = v ∧ (a = b ∨ rim g u.val)
  constructor
  · intro e
    have h : u = v := Subtype.ext (Complex.ext
      (congrArg (fun z : Surface.standard g => z.val 0) e)
      (congrArg (fun z : Surface.standard g => z.val 1) e))
    subst v
    refine ⟨rfl,or_iff_not_imp_left.mpr fun ne => ?_⟩
    have z := congrArg (fun z : Surface.standard g => z.val 2) e
    change sign a * Real.sqrt (profile g u.val.re u.val.im) =
      sign b * Real.sqrt (profile g u.val.re u.val.im) at z
    have t : Real.sqrt (profile g u.val.re u.val.im) = 0 := by
      cases a <;> cases b <;> simp [sign] at ne z <;> linarith
    rw [over_rim,←Real.sq_sqrt ((over_base g _).mp u.property),t]
    norm_num
  · rintro ⟨rfl,h⟩
    rcases h with rfl|h
    · rfl
    · rw [over_rim] at h
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [face,sheet,h]

private def down (g : ℕ) : Double g → Surface.standard g :=
  Quotient.lift face (fun x y => (face_iff x y).mpr)

private theorem continuous_down (g : ℕ) : Continuous (down g) :=
  (continuous_face g).quotient_lift (s := glue g) (fun x y => (face_iff x y).mpr)

private theorem onto (g : ℕ) : Function.Surjective (down g) := by
  rintro ⟨q,hq⟩
  change q ∈ carrier g at hq
  rw [carrier_eq_union] at hq
  rcases hq with ⟨z,h,rfl⟩|⟨z,h,rfl⟩
  · exact ⟨Quotient.mk _ (true,⟨z,(over_base g z).mpr h⟩),rfl⟩
  · exact ⟨Quotient.mk _ (false,⟨z,(over_base g z).mpr h⟩),rfl⟩

private theorem one_to_one (g : ℕ) : Function.Injective (down g) := by
  intro x y
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective y
  exact fun h => Quotient.sound ((face_iff u v).mp h)

/-- A concrete homeomorphism from the glued double to the library's model. -/
def homeo (g : ℕ) : Double g ≃ₜ Surface.standard g := by
  have : CompactSpace (region g) := isCompact_iff_compactSpace.mp (compact g)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (down g) ⟨one_to_one g,onto g⟩) (continuous_down g)

private theorem move_disk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Set E4} (e : X ≃ₜ Y) (d : E2 → X) (o : Topology.IsOpenEmbedding d)
    (h : Nonempty (F ≃ₜ ↥(d '' ball 0 1)ᶜ)) :
    ∃ b : E2 → Y, Topology.IsOpenEmbedding b ∧ Nonempty (F ≃ₜ ↥(b '' ball 0 1)ᶜ) := by
  refine ⟨e ∘ d,e.isOpenEmbedding.comp o,?_⟩
  obtain ⟨w⟩ := h
  refine ⟨w.trans (e.subtype ?_)⟩
  intro x
  change x ∉ d '' ball 0 1 ↔ e x ∉ (e ∘ d) '' ball 0 1
  rw [image_comp,e.injective.mem_set_image]

theorem genus_iff (F : Set E4) (g : ℕ) :
    Genus F g ↔ GeometricCheck.OneBoundary F g := by
  constructor
  · rintro ⟨d,o,h⟩
    exact move_disk (homeo g) d o h
  · rintro ⟨d,o,h⟩
    exact move_disk (homeo g).symm d o h


end DoubleCheck
