import Positive.Resolution

/-!
# Euler characteristic for a fixed resolution

Keep all interior orientations while gluing. A pair of assignments on
the two sides has a discrepancy on the common circles. Translate the
pair by the difference from a reference pair with the same discrepancy.
This records it injectively by a choice on the circles and an assignment
on the glued surface. The resulting estimate is the counting form of
the Euler characteristic inequality with all components retained.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive
namespace Resolution
variable {X Y : Page} {R : Resolution X} {k δ : ℤ}

theorem Built.fits (h : R.Built k) :
    ∀ ⦃z s w⦄, R.accepts z s w → X.fits s w.2 := by
  cases h with
  | start => exact fun _ _ _ e => e
  | step _ P => exact fun _ _ _ e => (P.fits e.2).2

theorem Built.family (h : R.Built k) : ∀ z s, Family (R.accepts z s) := by
  induction h with
  | start X _ _ => exact fun _ s _ _ _ a b c => X.family s a b c
  | step _ P ih =>
    rintro ⟨z,s⟩ t _ _ _ a b c
    exact ⟨ih z s a.1 b.1 c.1,P.family s t a.2 b.2 c.2⟩

theorem number_attach (h : R.Built k) (P : Layer X Y δ) (z : R.L) (s : X.State) (t : Y.State)
    (w : (R.attach P).Assignment) (hw : (R.attach P).accepts (z,s) t w) :
    number (R.accepts z s) * number (P.rel s t) ≤
      number ((R.attach P).accepts (z,s) t) * number (X.fits s) := by
  let U := R.Assignment × (X.Signs × Y.Signs)
  let both : U → Prop := fun x => R.accepts z s x.1 ∧ P.rel s t x.2
  let a : X.Signs := w.1 ∘ Sum.inr
  let base : U := ((w.1 ∘ Sum.inl,a),a,w.2)
  have hb : both base := hw
  have ha : X.fits s a := h.fits hb.1
  let diff : U → X.Signs := fun x => x.1.2 + x.2.1 + a
  have hd (x) (hx : both x) : X.fits s (diff x) :=
    X.family s (h.fits hx.1) (P.fits hx.2).1 ha
  have reset (x y) (_ : both x) (_ : both y) (e : diff x = diff y) :
      diff (x+y+base) = diff base := by
    have e' := add_right_cancel (show x.1.2 + x.2.1 + a = y.1.2 + y.2.1 + a from e)
    change x.1.2+y.1.2+a+(x.2.1+y.2.1+a)+a = a+a+a
    rw [show x.1.2+y.1.2+a+(x.2.1+y.2.1+a) =
      (x.1.2+x.2.1)+(y.1.2+y.2.1)+(a+a) by ac_rfl,e']
    simp
  let F : U → Prop := fun x => both x ∧ diff x = diff base
  have align (x) (hx : F x) : x.1.2 = x.2.1 := by
    have e : x.1.2 + x.2.1 + a = a+a+a := hx.2
    have e' := add_right_cancel e
    rw [paint_twice] at e'
    simpa using congrArg (· + x.2.1) e'
  let glue : U → (R.attach P).Assignment :=
    fun x => (Sum.elim x.1.1 x.1.2,x.2.2)
  have ok (x) (hx : F x) : (R.attach P).accepts (z,s) t (glue x) := by
    refine ⟨hx.1.1,?_⟩
    change P.rel s t (x.1.2,x.2.2)
    rw [align x hx]
    exact hx.1.2
  have le : number F ≤ number ((R.attach P).accepts (z,s) t) := by
    refine number_inj (fun x => ⟨glue x.val,ok _ x.property⟩) ?_
    intro x y eq
    have e : glue x.val = glue y.val := congrArg Subtype.val eq
    have d : x.val.1 = y.val.1 :=
      congrArg (fun w : (R.attach P).Assignment =>
        Equiv.sumArrowEquivProdArrow R.A X.A Bit w.1) e
    have e₂ : x.val.2.2 = y.val.2.2 := congrArg (fun w : (R.attach P).Assignment => w.2) e
    exact Subtype.ext (Prod.ext d (Prod.ext ((align _ x.property).symm.trans
      ((congrArg Prod.snd d).trans (align _ y.property))) e₂))
  rw [← number_prod,Nat.mul_comm (number ((R.attach P).accepts (z,s) t))]
  exact (number_by_record ((h.family z s).prod (P.family s t)) base hb
    diff (X.fits s) hd reset).trans (Nat.mul_le_mul_left _ le)

/-- With r boundary circles and c independent component reversals,
this says χ + r ≤ 2c. It is imposed only on nonempty assignment sets. -/
theorem Built.euler (h : R.Built k) :
    ∀ ⦃z s w⦄, R.accepts z s w →
      Cost k (number (X.fits s)) (number (R.accepts z s) * number (R.accepts z s)) := by
  induction h with
  | start X S hc =>
    intro z s w _
    have eq : number ((disk X S).accepts z s) = number (X.fits s) := by
      exact number_eq (Equiv.uniqueProd X.Signs (Paint Empty)) (fun _ => Iff.rfl)
    rw [eq]
    exact Cost.one (by rw [hc])
  | step h P ih =>
    rintro ⟨z,s⟩ t w hw
    exact Cost.glue (number_pos (P.fits hw.2).1) (ih hw.1) (P.euler hw.2)
      (number_attach h P z s t w hw)

end Resolution
end Positive
