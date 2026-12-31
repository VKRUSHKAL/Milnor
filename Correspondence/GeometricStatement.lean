import Correspondence.Seifert
import Canon.Knot.Slice
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Surface.TypeCompact

/-!
# The statement on a parametrized plane curve

This check starts with a regular diagram in the plane. It counts the
circles by following intervals of the curve between successive visits to
double points. The directed smoothing switches to the other visit. The
component set below is defined without a planar code, smoothing states or
a convention for Boolean labels.
-/

set_option autoImplicit false
noncomputable section
open Diagram
open scoped Manifold ContDiff
namespace GeometricCheck

variable {k : ℕ} {D : PlaneDiagram k}

/-- A visit to a double point, with a real lift of its parameter. -/
abbrev Visit (D : PlaneDiagram k) :=
  {p : Fin k × ℝ // D p.1 p.2 ∈ D.crossings}

/-- Identify lifts of a parameter. From a visit go forwards to the next
double point, then continue on the other branch, in its forward direction. -/
def follows (x y : Visit D) : Prop :=
  SameParam x.val.1 y.val.1 x.val.2 y.val.2 ∨
    ∃ b : ℝ, x.val.2 < b ∧
      (∀ t ∈ Set.Ioo x.val.2 b, D x.val.1 t ∉ D.crossings) ∧
      D x.val.1 b = D y.val.1 y.val.2 ∧
      ¬ SameParam x.val.1 y.val.1 b y.val.2

/-- Connected components after oriented smoothing. Include every
component of the diagram that never visits a crossing. -/
def SeifertCircles (D : PlaneDiagram k) :=
  Quotient (Relation.EqvGen.setoid (@follows k D)) ⊕
    {i : Fin k // ∀ t, D i t ∉ D.crossings}

/-- The tangent to the upper branch turns counterclockwise through
less than π to the tangent to the lower branch. -/
def RightHanded (D : PlaneDiagram k) : Prop :=
  ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → D.IsOver i s →
    0 < planeDet (deriv (D i) s) (deriv (D j) t)

section Code
variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}
  (h : P.IsMarking o D comp par) {s : P.State} (hs : SignCheck.IsSeifert o s)

private abbrev CurvePart (D : PlaneDiagram k) :=
  Quotient (Relation.EqvGen.setoid (@follows k D))

private abbrev CodePart (P : PD) (s : P.State) :=
  Quotient (Relation.EqvGen.setoid (fun d e : P.Dart => e = P.edge d ∨ e = P.smooth s d))

private def atDart (d : P.Dart) : Visit D :=
  ⟨(comp d, par d), h.mem_crossings d⟩

private def turnOut (o : P.Orientation) (s : P.State) (d : P.Dart) : P.Dart :=
  if o.out d then d else P.smooth s d

private def codePoint (s : P.State) (d : P.Dart) : CodePart P s :=
  Quotient.mk _ d

private def curvePoint (x : Visit D) : CurvePart D :=
  Quotient.mk _ x

private theorem sameCode {d e : P.Dart} (r : e = P.edge d ∨ e = P.smooth s d) :
    codePoint s d = codePoint s e :=
  Quotient.sound (Relation.EqvGen.rel _ _ r)

private theorem sameCurve {x y : Visit D} (r : follows x y) :
    curvePoint x = curvePoint y :=
  Quotient.sound (Relation.EqvGen.rel _ _ r)

include h in
private theorem otherBranch (s : P.State) (d : P.Dart) :
    D (comp d) (par d) = D (comp (P.smooth s d)) (par (P.smooth s d)) ∧
    ¬ SameParam (comp d) (comp (P.smooth s d)) (par d) (par (P.smooth s d)) := by
  obtain ⟨c,i⟩ := d
  rw [PD.smooth]
  split
  · exact ⟨h.fst_eq_iff.mp rfl, PD.marking_not_sameParam h.1 h.2.1 c i⟩
  · refine ⟨h.fst_eq_iff.mp rfl, fun eq => ?_⟩
    have ne := PD.marking_not_sameParam h.1 h.2.1 c (i - 1)
    rw [sub_add_cancel] at ne
    exact ne eq.symm

include h in
private theorem across (d : P.Dart) (hd : o.out d = true) :
    curvePoint (atDart h (turnOut o s d)) =
      curvePoint (atDart h (turnOut o s (P.edge d))) := by
  obtain ⟨b,hb,hend,hfree⟩ := h.exists_free_of_out hd
  obtain ⟨he,hne⟩ := otherBranch h s (P.edge d)
  simp only [turnOut, hd, o.out_edge, Bool.not_true, if_true, Bool.false_eq_true, if_false]
  exact sameCurve (.inr ⟨b,hb,hfree,(D.apply_eq_of_sameParam hend).symm.trans he,
    fun r => hne (hend.trans r)⟩)

include h hs in
private theorem codeToCurve_rel (d e : P.Dart) (r : e = P.edge d ∨ e = P.smooth s d) :
    curvePoint (atDart h (turnOut o s d)) = curvePoint (atDart h (turnOut o s e)) := by
  rcases r with rfl|rfl
  · by_cases hd : o.out d = true
    · exact across h (s := s) d hd
    · have he : o.out (P.edge d) = true := by simp [o.out_edge,hd]
      simpa only [P.edge_edge] using (across h (s := s) (P.edge d) he).symm
  · unfold turnOut
    rw [hs d, P.smooth_involutive s d]
    cases o.out d <;> rfl

private theorem factor {A B : Type} {r : A → A → Prop} (f : A → B)
    (fr : ∀ x y, r x y → f x = f y) (x y) (h : Relation.EqvGen r x y) : f x = f y := by
  induction h with
  | rel u v huv => exact fr u v huv
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

private def codeToCurve : CodePart P s → CurvePart D :=
  Quotient.lift (fun d => curvePoint (atDart h (turnOut o s d)))
    (factor _ (codeToCurve_rel h hs))

/-- Outgoing dart at the given visit. -/
private def outgoing (x : Visit D) : P.Dart :=
  (h.existsUnique_dart x.property true).choose

private theorem atOutgoing (x : Visit D) :
    SameParam (comp (outgoing h x)) x.val.1 (par (outgoing h x)) x.val.2 ∧
    o.out (outgoing h x) = true :=
  (h.existsUnique_dart x.property true).choose_spec.1

include hs in
private theorem followToCode (x y : Visit D) (r : follows x y) :
    codePoint s (outgoing h x) = codePoint s (outgoing h y) := by
  obtain ⟨hx,ox⟩ := atOutgoing h x
  obtain ⟨hy,oy⟩ := atOutgoing h y
  rcases r with r|⟨b,hb,hfree,he,ne⟩
  · exact congrArg (codePoint s) (h.dart_ext ((hx.trans r).trans hy.symm) (ox.trans oy.symm))
  · have hb' : D x.val.1 b ∈ D.crossings := he.symm ▸ y.property
    obtain ⟨d,⟨hd,od⟩,_⟩ := h.existsUnique_dart hb' false
    have edge := h.edge_eq_of_free hb hx hd ox od hfree
    obtain ⟨eq,diff⟩ := otherBranch h s d
    have sames := D.sameParam_or_sameParam he
      (eq.symm.trans (D.apply_eq_of_sameParam hd)) ne
    have sd : SameParam (comp (P.smooth s d)) y.val.1 (par (P.smooth s d)) y.val.2 := by
      rcases sames with f|f
      · exact (diff (hd.trans f.symm)).elim
      · exact f
    have dart : P.smooth s d = outgoing h y :=
      h.dart_ext (sd.trans hy.symm) (by rw [hs d,od,oy];rfl)
    exact (sameCode (s := s) (.inl edge.symm)).trans (sameCode (.inr dart.symm))

private def curveToCode : CurvePart D → CodePart P s :=
  Quotient.lift (fun x => codePoint s (outgoing h x)) (factor _ (followToCode h hs))

private def equivalence : CodePart P s ≃ CurvePart D where
  toFun := codeToCurve h hs
  invFun := curveToCode h hs
  left_inv := by
    intro q
    obtain ⟨d,rfl⟩ := Quotient.mk_surjective q
    change codePoint s (outgoing h (atDart h (turnOut o s d))) = codePoint s d
    have out : o.out (turnOut o s d) = true := by
      unfold turnOut
      split
      · assumption
      · rename_i e
        simp [hs d,e]
    obtain ⟨a,b⟩ := atOutgoing h (atDart h (turnOut o s d))
    rw [h.dart_ext a (b.trans out.symm)]
    unfold turnOut
    split
    · rfl
    · exact (sameCode (.inr rfl)).symm
  right_inv := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    change curvePoint (atDart h (turnOut o s (outgoing h x))) = curvePoint x
    obtain ⟨a,b⟩ := atOutgoing h x
    rw [turnOut, if_pos b]
    exact sameCurve (.inl a)

/-- For any marking and any oriented smoothing, the circles in the
code are in bijection with the components defined by the plane curve. -/
def circleEquiv : SignCheck.Circles P s ≃ SeifertCircles D := by
  classical
  exact Equiv.sumCongr (equivalence h hs) (Fintype.equivFinOfCardEq (by
    rw [h.loops_eq, Nat.card_eq_fintype_card])).symm

include h hs in
theorem number_of_circles :
    Finite (SeifertCircles D) ∧ Nat.card (SeifertCircles D) = P.numCircles s := by
  let e := circleEquiv h hs
  have : Finite (SignCheck.Circles P s) := by unfold SignCheck.Circles; infer_instance
  exact ⟨Finite.of_surjective e e.surjective, (Nat.card_congr e.symm).trans (SignCheck.count P s)⟩

include h in
theorem positive (hp : RightHanded D) : P.IsPositive o := by
  intro c
  rw [← h.localWrithe_eq]
  have e := h.apply_eq c
  have n := h.not_sameParam c
  by_cases over : D.IsOver (comp (c,1)) (par (c,1))
  · have n' := fun r => n (SameParam.symm r)
    rw [e,D.localWrithe_of_over e.symm n' over,if_pos (hp _ _ _ _ e.symm n' over)]
  · have u := (D.isOver_xor e n).mpr over
    rw [D.localWrithe_of_over e n u,if_pos (hp _ _ _ _ e n u)]

include h in
theorem positive_iff : P.IsPositive o ↔ RightHanded D := by
  refine ⟨?_,positive h⟩
  intro hp i j u v e n a
  have x : D i u ∈ D.crossings := ⟨i,j,u,v,rfl,e.symm,n⟩
  obtain ⟨c,_,hc⟩ := h.bijOn.surjOn x
  have t := (h.localWrithe_eq c).trans (hp c)
  change D (comp (c,0)) (par (c,0)) = D i u at hc
  rw [hc,D.localWrithe_of_over e n a] at t
  split at t
  · assumption
  · contradiction

end Code

abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev R2 := EuclideanSpace ℝ (Fin 2)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : R4) 1) 1} {S : Set R4} {g : ℕ}

/-- Near every point of the surface, the ball and the surface are
simultaneously straightened by a smooth ambient change of coordinates.
The two conditions hold pointwise in the coordinate neighborhood. -/
def Neat (S : Set R4) : Prop :=
  ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph R4 R4,
    p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    ∀ q ∈ φ.source,
      (q ∈ Metric.closedBall (0 : R4) 1 ↔ 0 ≤ φ q 0) ∧
      (q ∈ S ↔ 0 ≤ φ q 0 ∧ φ q 2 = 0 ∧ φ q 3 = 0)

/-- Remove just one open disk from the double of a planar disk with
g holes. This is a condition on the space S, with no Morse data. -/
def OneBoundary (S : Set R4) (g : ℕ) : Prop :=
  ∃ disk : R2 → Surface.standard g, Topology.IsOpenEmbedding disk ∧
    Nonempty (S ≃ₜ ↥(disk '' Metric.ball 0 1)ᶜ)

private theorem straighten (φ : OpenPartialHomeomorph R4 R4) (A B : Set R4) :
    φ '' (φ.source ∩ A) = φ.target ∩ B ↔
      ∀ x ∈ φ.source, (x ∈ A ↔ φ x ∈ B) := by
  constructor
  · intro h x hx
    constructor
    · intro ha
      have y : φ x ∈ φ '' (φ.source ∩ A) := ⟨x,⟨hx,ha⟩,rfl⟩
      rw [h] at y
      exact y.2
    · intro hb
      have y : φ x ∈ φ.target ∩ B := ⟨φ.map_source hx,hb⟩
      rw [←h] at y
      obtain ⟨t,⟨ht,ha⟩,et⟩ := y
      exact (φ.injOn ht hx et) ▸ ha
  · intro h
    ext y
    constructor
    · rintro ⟨x,⟨hx,ha⟩,rfl⟩
      exact ⟨φ.map_source hx,(h x hx).mp ha⟩
    · rintro ⟨hy,hb⟩
      have hx := φ.map_target hy
      exact ⟨φ.symm y,⟨hx,(h _ hx).mpr (by rwa [φ.right_inv hy])⟩,φ.right_inv hy⟩

private theorem single {A : Type} (U : Fin 1 → Set A) : (⋃ i, U i) = U 0 := by
  ext x
  exact Set.mem_iUnion.trans ⟨fun ⟨i,h⟩ => (Subsingleton.elim i 0) ▸ h,
    fun h => ⟨0,h⟩⟩

private theorem homeo_iff : Surface.IsOfType S g 1 0 ↔ OneBoundary S g := by
  constructor
  · rintro ⟨d,p,e,_,_,hp,w⟩
    obtain rfl := Finset.card_eq_zero.mp hp
    refine ⟨d 0,e 0,?_⟩
    obtain ⟨w⟩ := w
    refine ⟨w.trans (Homeomorph.setCongr ?_)⟩
    rw [single,Finset.coe_empty,Set.union_empty]
  · rintro ⟨d,e,w⟩
    refine ⟨fun _ => d,∅,fun _ => e,fun i j h => (h (Subsingleton.elim i j)).elim,
      fun i => by simp,rfl,?_⟩
    obtain ⟨w⟩ := w
    refine ⟨w.trans (Homeomorph.setCongr ?_)⟩
    rw [single,Finset.coe_empty,Set.union_empty]

/-- The three elementary geometric conditions are equivalent to the
single library predicate in the main theorem. -/
theorem filling_iff :
    Knot.IsSliceSurface K S g ↔
      Neat S ∧ S ∩ Metric.sphere 0 1 = Set.range (fun t => (K 0 t).val) ∧ OneBoundary S g := by
  have circle : Subtype.val '' K.carrier = Set.range (fun t => (K 0 t).val) := by
    rw [Knot.Link.carrier,single,←Set.range_comp']
  rw [Knot.IsSliceSurface,circle,homeo_iff]
  apply and_congr_left
  intro _
  constructor
  · intro t p hp
    obtain ⟨φ,hφ,hf,hg,a,b⟩ := t p hp
    exact ⟨φ,hφ,hf,hg,fun x hx =>
      ⟨(straighten φ _ _).mp a x hx,(straighten φ _ _).mp b x hx⟩⟩
  · intro t p hp
    obtain ⟨φ,hφ,hf,hg,u⟩ := t p hp
    exact ⟨φ,hφ,hf,hg,(straighten φ _ _).mpr (fun x hx => (u x hx).1),
      (straighten φ _ _).mpr (fun x hx => (u x hx).2)⟩

theorem consequences (f : Knot.IsSliceSurface K S g) :
    S ⊆ Metric.closedBall (0 : R4) 1 ∧ CompactSpace S ∧ ConnectedSpace S := by
  refine ⟨?_,f.2.2.compactSpace,f.2.2.connectedSpace⟩
  intro p hp
  obtain ⟨_,h,_,_,u⟩ := (filling_iff.mp f).1 p hp
  exact (u p h).1.mpr (((u p h).2.mp hp).1)

/-- At a crossingless knot, the second summand contributes the single
circle and the first summand is empty. -/
theorem crossingless {D : PlaneDiagram 1} (none : D.crossings = ∅) :
    Nat.card (SeifertCircles D) = 1 := by
  have empty : IsEmpty (CurvePart D) := by
    constructor
    intro q
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact Set.nonempty_iff_ne_empty.mp ⟨_,x.property⟩ none
  let e : SeifertCircles D ≃ Fin 1 := {
    toFun := Sum.elim (fun x => isEmptyElim x) Subtype.val
    invFun := fun i => .inr ⟨i, by simp [none]⟩
    left_inv := by
      rintro (x|x)
      · exact isEmptyElim x
      · rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]


end GeometricCheck
