import Correspondence.ExactStatement
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# The boundary knot

Check that the isotopy used to read diagrams is exactly parametrized
ambient isotopy, including for families defined smoothly only on the
time interval. Reversal of the parametrization preserves the possible
pairs of counts and the admissible surfaces.
-/

set_option autoImplicit false
noncomputable section
open Knot Diagram GeometricCheck
open scoped Manifold ContDiff
open Metric Set

namespace StatementCheck

abbrev S3 := sphere (0 : R4) 1

variable {K K' : Knot.Link (𝓡 3) S3 1} {c r : ℕ}

/-- All times are represented by diffeomorphisms. Smooth dependence
is needed only for times in [0,1]. The endpoints match as parametrized knots. -/
def Ambient (K K' : Knot.Link (𝓡 3) S3 1) : Prop :=
  ∃ H : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × S3 => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    H 0 = Diffeomorph.refl (𝓡 3) S3 ∞ ∧ ∀ t, H 1 (K 0 t) = K' 0 t

theorem ambient_iff : K.IsotopicB K' ↔ Ambient K K' := by
  constructor
  · intro h
    obtain ⟨H,d,a,b⟩ := h.exists_diffeomorph_family_sphere
    exact ⟨H,d.contMDiffOn,a,b 0⟩
  · rintro ⟨H,d,a,b⟩
    let F : ℝ → Knot.Link (𝓡 3) S3 1 := fun u => K.mapDiffeo (H u)
    have j (i : Fin 1) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun p : ℝ × ℝ => F p.1 i p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
      have t : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun p : ℝ × ℝ => (p.1,K i p.2)) :=
        contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd)
      exact d.comp t.contMDiffOn (fun p hp => ⟨hp.1,mem_univ _⟩)
    have a' : F 0 = K := by
      ext1 i t
      change H 0 _ = _
      rw [a]
      rfl
    have b' : F 1 = K' := by
      ext1 i t
      rw [Subsingleton.elim i 0]
      exact b t
    have h := Link.isotopic_of_contMDiffOn_family (F := F) (ordConnected_Icc) j
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rwa [a',b'] at h

theorem Picture.reverse (h : Picture K c r) : Picture K.reverse c r := by
  obtain ⟨P,o,⟨L,m,n⟩,s,hc,hr⟩ := counts_iff.mpr h
  obtain ⟨o',u⟩ := o.exists_reverse
  refine counts_iff.mp ⟨P,o',⟨L.reverse,m.reverse,n.reverse u⟩,?_,hc,hr⟩
  intro a
  rw [← s a]
  unfold PD.sign
  rw [u,u]
  cases o.out (a,0) <;> cases o.out (a,1) <;> rfl

theorem picture_reverse_iff : Picture K.reverse c r ↔ Picture K c r :=
  ⟨fun h => by simpa using h.reverse,Picture.reverse⟩

theorem filling_reverse_iff {S : Set R4} {g : ℕ} :
    IsSliceSurface K.reverse S g ↔ IsSliceSurface K S g := by
  rw [IsSliceSurface,IsSliceSurface,Knot.Link.carrier_reverse]

theorem picture_ambient_iff (h : Ambient K K') : Picture K c r ↔ Picture K' c r := by
  have e := ambient_iff.mpr h
  constructor
  · rintro ⟨L,D,f,d⟩
    exact ⟨L,D,e.symm.trans f,d⟩
  · rintro ⟨L,D,f,d⟩
    exact ⟨L,D,e.trans f,d⟩


end StatementCheck
