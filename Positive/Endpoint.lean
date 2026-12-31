import Positive.Diagram

/-!
# The two ends of a movie

At the initial disk the two orientations both occur. At an oriented
smoothing the number of compatible arrow assignments is two to the
number of Seifert circles. The unique reference orientation on the last page
contributes one to the parity count.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
variable {D : PD}

/-- Return to the planar smoothing convention. -/
abbrev planar (D : PD) (s : D.State) : D.State := fun c => !s c

theorem smooths_dart (o : D.Orientation) (s : D.State) (u : Stripes D) (d : D.Dart) :
    smooths (D.isOver d) (s d.1) (rays o u d) →
    arrow o u d + arrow o u (D.smooth (planar D s) d) = 1 := by
  intro h
  simp only [smooths,joins,rays_zero,rays_one] at h
  rw [PD.smooth,planar]
  by_cases he : D.isOver d = s d.1
  · rw [if_pos he] at h
    rw [if_neg (by rw [he]; cases s d.1 <;> decide)]
    have a : d.2-1 = d.2+3 := (show ∀ i : Turn, i-1=i+3 by decide) _
    rw [a]
    exact h.1
  · rw [if_neg he] at h
    rw [if_pos (show D.isOver d = !s d.1 from
      (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ he)]
    exact h.1

theorem fits_dart (o : D.Orientation) (s : D.State) (u : Stripes D) :
    (page o).fits s u ↔ ∀ d, arrow o u d + arrow o u (D.smooth (planar D s) d) = 1 := by
  constructor
  · intro h d
    exact smooths_dart o s u d ((smooths_rays _ _ _ _).mpr (h _))
  · intro h c
    have a := h (c,0)
    have b := h (c,2)
    have eq : D.isOver (c,2) = D.isOver (c,0) :=
      (D.isOver_rot c 1).trans (by rw [show (1 : Turn) = 0+1 by decide,
        D.isOver_rot,Bool.not_not])
    simp only [PD.smooth,planar,eq] at a b
    change joins (D.isOver (c,0)) (s c) (arrow o u (c,0)) (arrow o u (c,1))
      (arrow o u (c,2)) (arrow o u (c,3))
    by_cases he : D.isOver (c,0) = s c
    · have hn : D.isOver (c,0) ≠ !s c := by rw [he]; cases s c <;> decide
      rw [joins,if_pos he]
      rw [if_neg hn] at a b
      exact ⟨a,(add_comm _ _).trans b⟩
    · rw [joins,if_neg he]
      rw [if_pos ((show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ he)] at a b
      exact ⟨a,b⟩

theorem circle_factor (s : D.State) (u : Stripes D)
    (h : ∀ d, u (D.edgeOf d) = u (D.edgeOf (D.smooth s d))) :
    ∃ a : Paint (D.Circle s), ∀ e, a (D.circleOf s e) = u e := by
  have eq (d e : D.Dart) (he : D.dartCircle s d = D.dartCircle s e) :
      u (D.edgeOf d) = u (D.edgeOf e) := by
    have hr : Relation.EqvGen (fun d e => e = D.edge d ∨ e = D.smooth s d) d e :=
      (D.dartCircle_eq_iff_circleSetoid s d e).mp he
    clear he
    induction hr with
    | rel a b hab =>
      rcases hab with rfl|rfl
      · rw [edge_same]
      · exact h _
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  choose rep hre using D.circleOf_surjective s
  refine ⟨fun a => u (rep a),fun e => ?_⟩
  dsimp only
  have he := hre (D.circleOf s e)
  generalize rep (D.circleOf s e) = f at *
  rcases edge_cases D f with ⟨d,rfl⟩|⟨l,rfl⟩ <;>
    rcases edge_cases D e with ⟨b,rfl⟩|⟨j,rfl⟩
  · exact eq d b he
  · exact (D.dartCircle_ne_loopCircle s _ _ he).elim
  · exact (D.dartCircle_ne_loopCircle s _ _ he.symm).elim
  · rw [D.loopCircle_injective s (show D.loopCircle s l = D.loopCircle s j from he)]

theorem number_of_bij {A B : Type} [Fintype A] [Fintype B]
    {p : A → Prop} {f : B → Subtype p} (h : Function.Bijective f) :
    number p = Fintype.card B := (Fintype.card_congr (Equiv.ofBijective f h)).symm

theorem count_fits (o : D.Orientation) (s : D.State) (z : Stripes D) (hz : (page o).fits s z) :
    number ((page o).fits s) = 2 ^ D.numCircles (planar D s) := by
  let t := planar D s
  let f := fun a : Paint (D.Circle t) => fun e => z e + a (D.circleOf t e)
  have hf (a) : (page o).fits s (f a) := by
    apply (fits_dart o s _).mpr
    intro d
    have h := (fits_dart o s z).mp hz d
    change arrow o (f a) d + arrow o (f a) (D.smooth t d) = 1
    simp only [arrow,f,D.circleOf_edgeOf,D.dartCircle_smooth,← add_assoc (bit _)]
    rw [add_add_add_comm,bit_twice,add_zero]
    exact h
  have bij : Function.Bijective (fun a => (⟨f a,hf a⟩ : {u // (page o).fits s u})) := by
    constructor
    · intro a b he
      have he' : f a = f b := congrArg Subtype.val he
      funext c
      obtain ⟨e,rfl⟩ := D.circleOf_surjective t c
      exact add_left_cancel (congrFun he' e)
    · rintro ⟨u,hu⟩
      have h (d : D.Dart) :
          (z+u) (D.edgeOf d) = (z+u) (D.edgeOf (D.smooth t d)) := by
        have e := two_differences ((fits_dart o s z).mp hz d) ((fits_dart o s u).mp hu d)
        simp only [arrow] at e
        rw [add_add_add_comm,bit_twice,zero_add,add_add_add_comm (bit _),bit_twice,zero_add] at e
        exact e
      obtain ⟨a,ha⟩ := circle_factor t (z+u) h
      refine ⟨a,Subtype.ext (show f a = u from ?_)⟩
      funext e
      simp only [f,ha,Pi.add_apply,← add_assoc,bit_twice,zero_add]
  refine (number_of_bij (p := (page o).fits s) bij).trans ?_
  simp [Paint,t,ZMod.card,D.card_circle]

/-- A seam for each smoothing joins the two actual diagram edges. -/
def page_sewing (o : D.Orientation) (s : D.State) : Sewing ((page o).fits s) := by
  let next := D.smooth (planar D s)
  let f := fun u : Stripes D => fun d : D.Dart => arrow o u d
  have hf : ∀ u d, f (u+d) = f u + d ∘ D.edgeOf := by
    intro u d
    funext i
    exact (add_assoc _ _ _).symm
  let S : Sewing (fun x : Paint D.Dart => ∀ d, x d + x (next d) = 1) :=
    Sewing.all (fun d => Sewing.pair d (next d) 1)
  exact (S.along D.edgeOf f hf).congr (fits_dart o s)

theorem start_disk (o : D.Orientation) (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    (chart o).Counts 1 (fun _ => 1) := by
  have : IsEmpty (page o).C := ⟨fun i => by
    have hi : i.val < D.numCrossings := i.isLt
    omega⟩
  apply Chart.start _ (page_sewing o)
  intro s
  have he : D.numCircles (planar D s) = 1 := by
    rw [PD.numCircles, h1]
    have : IsEmpty D.Dart := ⟨fun d => isEmptyElim d.1⟩
    simp [numCycles]
  rw [count_fits o s 0 (fun c => isEmptyElim c),he,pow_one]

end Positive
