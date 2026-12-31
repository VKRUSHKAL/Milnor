import Positive.Rim

/-!
# The branch sphere

At a curl the two circles are the inner loop and the circle through
the two ports. A positive branch gives two independent disks. At a
negative branch the annulus forces both circles to change orientation
together. In that case the arrows run through the original crossing.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive
namespace Curl
open Polygon

abbrev next : Equiv.Perm Unit := Equiv.refl Unit
abbrev over (o : Bool) : Unit → Bool := fun _ => o

def sample (a b : Bit) : Ink Unit × Ink Unit :=
  (fun p => four (b+1) b b (b+1) p.2, fun p => four a (a+1) b (b+1) p.2)

theorem sample_ok (o : Bool) (s : Labels Unit) (hs : s () = !o) (a b : Bit) :
    closed next (over o) s (sample a b) := by
  have plus (t : Bit) : t + (t+1) = 1 := by rw [← add_assoc,bit_twice,zero_add]
  have rev (t : Bit) : t + 1 + t = 1 := by rw [add_comm (t+1),plus]
  refine ⟨⟨fun _ => plus b,fun _ => ⟨rev b,plus b⟩⟩,⟨fun _ => rev a,?_⟩,?_⟩
  · intro j
    cases j
    change joins o (s ()) a (a+1) b (b+1)
    rw [hs,joins,if_neg (by cases o <;> decide)]
    exact ⟨plus a,plus b⟩
  · funext ⟨_,k⟩
    cases k <;> rfl

theorem sample_tied (b : Bit) : uncut (sample (b+1) b).2 := by
  intro j
  change b+1+b = 1 ∧ b+1+1+(b+1) = 1
  revert b
  decide

def read (w : Ink Unit × Ink Unit) := (w.2 ((),0),w.2 ((),2))

theorem reconstruct (o : Bool) (s : Labels Unit) (hs : s () = !o)
    (w : Ink Unit × Ink Unit) (h : closed next (over o) s w) :
      sample (read w).1 (read w).2 = w := by
  obtain ⟨x,y⟩ := w
  have e : y ((),1) + y ((),0) = 1 := h.2.1.1 ()
  have g := h.2.1.2 ()
  change joins o (s ()) (y ((),0)) (y ((),1)) (y ((),2)) (y ((),3)) at g
  rw [hs,joins,if_neg (by cases o <;> decide)] at g
  have rev : ∀ a b : Bit, a + b = 1 → b+1 = a := by decide
  have a : (sample (read (x,y)).1 (read (x,y)).2).2 = y := by
    funext ⟨_,i⟩
    have key : ∀ j : Turn, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases key i with rfl|rfl|rfl|rfl
    · rfl
    · exact rev _ _ e
    · rfl
    · exact rev _ _ ((add_comm _ _).trans g.2)
  have h' := sample_ok o s hs (read (x,y)).1 (read (x,y)).2
  exact Prod.ext (ends_inj h'.1.2 h.1.2 (h'.2.2.trans
    ((congrArg ends a).trans h.2.2.symm))) a

theorem closed_card (o : Bool) (s : Labels Unit) (hs : s () = !o) :
    number (closed next (over o) s) = 4 := by
  have ss (p : Bit × Bit) : read (sample p.1 p.2) = p := rfl
  refine Eq.trans ?_ two_bits
  let f := fun p : Bit × Bit => sample p.1 p.2
  apply le_antisymm
  · exact inject_size (fun w : Subtype (closed next (over o) s) => read w.val)
      (fun w z e => Subtype.ext ((reconstruct o s hs _ w.property).symm.trans
        ((congrArg f e).trans (reconstruct o s hs _ z.property))))
  · exact by_disks f (Function.LeftInverse.injective (g := read) ss)
      (fun _ => sample_ok _ _ hs _ _)

def delta (o b : Bool) : ℤ := if (!o) = b then -1 else 1

def tie (o b : Bool) (x : Ink Unit) : Prop := (!o) = b → uncut x

def filling (o b : Bool) : Patch := if (!o) = b then .annulus else .disks 2

theorem counts (o b : Bool) (s : Labels Unit) (hs : s () = !o) :
    (filling o b).Counts (number (closed next (over o) s))
      (number (fun w => closed next (over o) s w ∧ tie o b w.2)) := by
  by_cases he : (!o) = b
  · rw [filling,if_pos he]
    refine ⟨closed_card o s hs,?_⟩
    let p := fun w => closed next (over o) s w ∧ tie o b w.2
    change number p = 2 ^ (1:ℕ)
    rw [pow_one]
    refine Eq.trans ?_ (ZMod.card 2)
    apply le_antisymm
    · refine inject_size (fun w : Subtype p => w.val.2 ((),2)) ?_
      intro w z eq
      have h : w.val.2 ((),0) + w.val.2 ((),2) = 1 := (w.property.2 he ()).1
      have k : z.val.2 ((),0) + z.val.2 ((),2) = 1 := (z.property.2 he ()).1
      change w.val.2 ((),2) = z.val.2 ((),2) at eq
      rw [eq] at h
      have a := add_right_cancel (h.trans k.symm)
      apply Subtype.ext
      rw [← reconstruct o s hs w.val w.property.1,← reconstruct o s hs z.val z.property.1]
      exact congrArg₂ sample a eq
    · exact by_disks (fun a => sample (a+1) a)
        (fun _ _ h => congrArg (fun w => w.2 ((),2)) h)
        (fun a => ⟨sample_ok _ _ hs _ _,fun _ => sample_tied a⟩)
  · have eq : (fun w => closed next (over o) s w ∧ tie o b w.2) = closed next (over o) s :=
      funext fun _ => propext ⟨And.left,fun e => ⟨e,fun h => (he h).elim⟩⟩
    rw [filling,if_neg he,eq]
    exact Patch.disks_count (closed_card o s hs)

def rim (o b : Bool) : Rim next (over o) b (delta o b) where
  allowed s := s () = !o
  guard := tie o b
  sewing := Sewing.conditional ((!o) = b) (Sewing.all (fun j =>
    (Sewing.pair (j,(0 : Turn)) (j,2) 1).both (Sewing.pair (j,1) (j,3) 1)))
  family := fun _ _ _ a c d e => uncut_family (a e) (c e) (d e)
  parity := by
    intro s x y _ g
    rw [changes,Fintype.sum_unique]
    change change b _ () _ s = 0
    unfold change
    split
    · rename_i h
      apply flag_of_not
      intro ha
      rw [toggle_at] at ha
      have hb : (!o) = b := ha.symm.trans
        ((show ∀ u v : Bool, u ≠ v → (!u) = v by decide) _ _ h.2)
      exact Bool.false_ne_true ((g hb ()).fixed.symm.trans h.1)
    · rfl
  patch := filling o b
  balance := by cases o <;> cases b <;> decide
  counts := counts o b
  clean := by
    intro s y h
    obtain ⟨u,e⟩ := active_clean _ _ h
    have hn : fan y () 0 ≠ fan y () 1 :=
      Ne.symm (bit_neq.mp (h.1.1 ()))
    have hs := (e ()).symm
    rw [chosen,if_neg hn] at hs
    exact ⟨hs,fun _ => u⟩

theorem enter_delta (o : Bool) : delta o false = if !o then 1 else -1 := by cases o <;> decide
theorem leave_delta (o : Bool) : delta o true = -(if !o then 1 else -1) := by cases o <;> decide

end Curl
end Positive
