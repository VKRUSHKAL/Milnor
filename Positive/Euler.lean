import Positive.Borders

/-!
# Euler estimate across a disk

A border with 2n ends is counted with correction 2^n. If the local
resolved picture consists of h circles filled by disks, it supplies 2^h
orientations. Its contribution is h−n. Two circles tied by an annulus
lose two units, since the restricted count occurs squared.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Positive
namespace Border
variable {I A B C : Type} [Fintype I]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (X : Border I A) (Y : Border I B) (Z : Border I C)

/-- A triple with the prescribed boundary record yields two simultaneous
assignments. Each keeps one entire side of the triangle. -/
def stitch (d : A × B × C) (p : Triangle A B C) : (A × B × C) × (A × B × C) :=
  ((p.1.1,p.1.2,p.2.1.2 + p.2.2.2 + d.2.2),
   (p.2.1.1,p.1.2 + p.2.2.1 + d.2.1,p.2.1.2))

omit [AddCommGroup A] in
theorem stitch_inj (d : A × B × C) : Function.Injective (stitch d) := by
  rintro ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩ ⟨⟨a',b'⟩,⟨c',e'⟩,f',g'⟩ h
  simp only [stitch,Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl,rfl,hg⟩,rfl,hf,rfl⟩
  rw [add_left_cancel (add_right_cancel hg),add_left_cancel (add_right_cancel hf)]

theorem stitch_ok {d : A × B × C} (hd : X.joint Y (Y.pair Z) d)
    {p : Triangle A B C} (hp : X.independent Y Z p)
    (h : X.record Y p = Y.ends d.2.1) :
    X.joint Y (Y.pair Z) (stitch d p).1 ∧ X.joint Y (Y.pair Z) (stitch d p).2 := by
  have ha : X.ends p.2.1.1 + Y.ends p.2.2.1 + Y.ends d.2.1 = X.ends p.1.1 := by
    rw [← h,record]
    rw [add_assoc (X.ends p.1.1),add_comm (X.ends p.1.1),← add_assoc]
    simp
  have hb : X.ends p.1.1 + Y.ends p.2.2.1 + Y.ends d.2.1 = X.ends p.2.1.1 := by
    rw [← h, record,add_comm (X.ends p.1.1) (X.ends p.2.1.1),
        add_assoc (X.ends p.2.1.1), add_comm (X.ends p.2.1.1),← add_assoc]
    simp
  refine ⟨⟨hp.1.1,⟨hp.1.2.1,Z.family hp.2.1.2.1 hp.2.2.2.1 hd.2.1.2.1,?_⟩,hp.1.2.2⟩,
          ⟨hp.2.1.1,⟨Y.family hp.1.2.1 hp.2.2.1 hd.2.1.1,hp.2.1.2.1,?_⟩,?_⟩⟩
  · dsimp [stitch]
    rw [Z.affine,← hp.2.1.2.2,← hp.2.2.2.2,← hd.2.1.2.2,ha,hp.1.2.2]
  · dsimp [stitch]
    rw [Y.affine,← hp.1.2.2,hb,hp.2.1.2.2]
  · dsimp [stitch]
    rw [Y.affine,← hp.1.2.2,hb]

variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq I]

theorem triangle_count {d : A × B × C} (hd : X.joint Y (Y.pair Z) d)
    {n : ℕ} (hI : Fintype.card I = n+n) :
    number (X.pair Y) * number (X.pair Z) * number (Y.pair Z) ≤
      2^n * (number (X.joint Y (Y.pair Z)) * number (X.joint Y (Y.pair Z))) := by
  let recd := fun p : Triangle A B C => X.record Y p + Y.ends d.2.1
  let im := fun a => ∃ p, X.independent Y Z p ∧ recd p = a
  have hsize : number im ≤ 2^n := by
    apply even_ends _ hI
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact X.even_record Y Z hd hp hq
  have hr := number_by_record (X.independent_family Y Z) _ (X.diag_ok Y Z hd)
    recd im (fun p hp => ⟨p,hp,rfl⟩) (by
      intro p q _ _ h
      have e := add_right_cancel h
      dsimp only [recd]
      rw [X.record_affine,e,paint_twice,zero_add])
  rw [mul_assoc,← number_prod,← number_prod]
  refine hr.trans (Nat.mul_le_mul hsize ?_)
  rw [← number_prod]
  apply number_inj (fun p => ⟨stitch d p.val,?_⟩)
  · exact fun _ _ h => Subtype.ext (stitch_inj d (congrArg Subtype.val h))
  · exact X.stitch_ok Y Z hd p.property.1 ((add_right_cancel p.property.2).trans (X.diag_record Y d))

omit [DecidableEq I] in
theorem restrict_count {r : B × C → Prop}
    (two : ∀ v : B × C, v+v = 0) (hr : Family r) (hsub : ∀ w, r w → Y.pair Z w)
    {d : A × B × C} (hd : X.joint Y r d) :
    number (X.joint Y (Y.pair Z)) * number r ≤
      number (Y.pair Z) * number (X.joint Y r) := by
  have hd' : X.joint Y (Y.pair Z) d := ⟨hd.1,hsub _ hd.2.1,hd.2.2⟩
  let f := fun p : (A × B × C) × (B × C) => p.1.2 + p.2 + d.2
  have key (p) (h : f p = f (d,d.2)) : p.1.2 = p.2 := by
    exact add_right_cancel ((add_right_cancel h).trans ((two d.2).trans (two p.2).symm))
  have h := number_by_record ((X.joint_family Y (Y.pair_family Z)).prod hr)
    (d,d.2) ⟨hd',hd.2.1⟩ f (Y.pair Z) (fun _ hp =>
      Y.pair_family Z hp.1.2.1 (hsub _ hp.2) hd'.2.1) (by
      intro p q _ _ he
      have e := add_right_cancel he
      dsimp only [f,Prod.snd_add,Prod.fst_add]
      rw [add_add_add_comm (p.1.2+q.1.2),add_add_add_comm p.1.2 q.1.2,e,two,zero_add])
  rw [← number_prod]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  apply number_inj (fun p => ⟨p.val.1,?_⟩)
  · intro p q h
    have e := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext e ((key _ p.property.2).symm.trans
      ((congrArg Prod.snd e).trans (key _ q.property.2))))
  · exact ⟨p.property.1.1.1,(key _ p.property.2).symm ▸ p.property.1.2,p.property.1.1.2.2⟩

end Border

theorem Cost.smaller {k : ℤ} {x y z : ℕ} (h : Cost k x y) (h' : z ≤ x) : Cost k z y := by
  obtain ⟨a,b,e,p⟩ := h
  exact ⟨a,b,e,(Nat.mul_le_mul_left _ h').trans p⟩

theorem Cost.shift {k : ℤ} {n x y : ℕ} (h : Cost (k+n) x y) : Cost k (2^n*x) y := by
  obtain ⟨a,b,e,p⟩ := h
  refine ⟨a,b+n,by omega,?_⟩
  rw [pow_add, mul_left_comm (2^a),mul_comm (2^b),mul_assoc]
  exact Nat.mul_le_mul_left _ p

theorem Cost.disk {δ : ℤ} {n a b r d g : ℕ}
    (ha : 0 < a) (loc : Cost (δ+n) a (r*r))
    (tri : b*a ≤ 2^n * (g*g)) (res : g*r ≤ a*d) : Cost δ b (d*d) := by
  apply Cost.cancel (a*a) (Nat.mul_pos ha ha)
  have h := (loc.shift.scale (g*g)).larger (z := (d*d)*(a*a)) (by
    rw [mul_mul_mul_comm, mul_mul_mul_comm d d a a, mul_comm r, mul_comm d]
    exact Nat.mul_le_mul res res)
  apply h.smaller
  rw [mul_comm (2^n),mul_assoc a,← mul_assoc b, mul_comm (b*a)]
  exact Nat.mul_le_mul_left _ tri

theorem Border.euler {I A B C : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Fintype A] [Fintype B] [Fintype C]
    (X : Border I A) (Y : Border I B) (Z : Border I C) {n : ℕ} {δ : ℤ}
    (hI : Fintype.card I = n+n) (two : ∀ v : B × C, v+v = 0)
    {r : B × C → Prop} (hr : Family r) (hsub : ∀ w, r w → Y.pair Z w)
    (loc : Cost (δ+n) (number (Y.pair Z)) (number r * number r))
    {d : A × B × C} (hd : X.joint Y r d) :
    Cost δ (number (X.pair Y) * number (X.pair Z))
      (number (X.joint Y r) * number (X.joint Y r)) := by
  have hd' : X.joint Y (Y.pair Z) d := ⟨hd.1,hsub _ hd.2.1,hd.2.2⟩
  exact Cost.disk (number_pos hd'.2.1) loc (X.triangle_count Y Z hd' hI)
    (X.restrict_count Y Z two hr hsub hd)

end Positive
