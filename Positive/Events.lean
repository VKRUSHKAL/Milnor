import Positive.Frame
import Positive.Birth
import Positive.Touch
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# The three Morse events

Number the new circle by the specified index. At a saddle the curves
are incident if they share an exterior arc or an old loop, or both meet
the saddle disk. No assumption is required about whether circles of
other smoothings merge or split.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD Finset
namespace Positive
namespace Birth

def removeLoop (D : PD) : D.addLoop.Component → Option D.Component :=
  Sum.elim (fun q => some (Sum.inl q)) (Fin.lastCases none (fun i => some (Sum.inr i)))

theorem remove_new (D : PD) :
    removeLoop D (D.addLoop.loopComponent (Fin.last D.loops)) = none := by
  change Fin.lastCases (motive := fun _ => Option D.Component) none
    (fun i => some (Sum.inr i)) (Fin.last D.loops) = none
  rw [Fin.lastCases_last]

theorem remove_old (D : PD) (a : D.Component) :
    removeLoop D (includeComp D a) = some a := by
  rcases a with q|l
  · rfl
  · change Fin.lastCases (motive := fun _ => Option D.Component) none
      (fun i => some (Sum.inr i)) l.castSucc = _
    rw [Fin.lastCases_castSucc]

def unloop (D : PD) : D.addLoop.Component ≃ Option D.Component where
  toFun := removeLoop D
  invFun l := Option.elim l (D.addLoop.loopComponent (Fin.last D.loops)) (includeComp D)
  left_inv := by
    have h (a) := congrArg
      (fun l => Option.elim l (D.addLoop.loopComponent (Fin.last D.loops)) (includeComp D))
      (remove_old D a)
    rintro (q|l)
    · exact h (Sum.inl q)
    · induction l using Fin.lastCases with
      | last =>
        exact congrArg
          (fun l => Option.elim l (D.addLoop.loopComponent (Fin.last D.loops)) (includeComp D))
          (remove_new D)
      | cast i => exact h (Sum.inr i)
  right_inv := by
    rintro (_|q)
    · exact remove_new D
    · exact remove_old D q

theorem unloop_include (D : PD) (a : D.Component) :
    unloop D (includeComp D a) = some a :=
  remove_old D a

variable {n : ℕ} (X : Frame n) (j : Fin (n+1))

def withCircle : Frame (n+1) where
  code := X.code.addLoop
  orient := ⟨X.orient.out,X.orient.out_edge,X.orient.out_opp,fun _ => true⟩
  number := (unloop X.code).trans (X.number.optionCongr.trans (finSuccEquiv' j).symm)

theorem same (a : X.code.Component) :
    (withCircle X j).number (includeComp X.code a) = j.succAbove (X.number a) := by
  change (finSuccEquiv' j).symm (X.number.optionCongr (unloop _ _)) = _
  rw [unloop_include]
  exact finSuccEquiv'_symm_some _ _

theorem arise : X.Motion (withCircle X j) 1 (fun a b => b = j.succAbove a) := by
  have ho : (withCircle X j).orient.out = X.orient.out := rfl
  apply Frame.on_codes X (withCircle X j) _
    (birth (o := X.orient) (q := (withCircle X j).orient) ho)
    (writhe (o := X.orient) (q := (withCircle X j).orient) ho) rfl
  rintro x y h a _ rfl
  obtain ⟨a,rfl⟩ := X.number.surjective a
  exact (congrFun h a).trans (congrArg y (same X j a))

theorem disappear : (withCircle X j).Motion X 1 (fun b a => b = j.succAbove a) := by
  have ho : (withCircle X j).orient.out = X.orient.out := rfl
  apply Frame.on_codes (withCircle X j) X _
    (death (o := X.orient) (q := (withCircle X j).orient) ho)
    (writhe (o := X.orient) (q := (withCircle X j).orient) ho).symm rfl
  rintro y x h _ a rfl
  obtain ⟨a,rfl⟩ := X.number.surjective a
  exact ((congrFun h a).trans (congrArg y (same X j a))).symm

end Birth

namespace Saddle
variable {Q : PD} (c : Q.Crossing)

def Incident (a : (Q.resolve c false).Component) (b : (Q.resolve c true).Component) : Prop :=
  (Meets c false a ∧ Meets c true b) ∨
  (∃ u : (Q.resolve c false).Dart, a = (Q.resolve c false).componentOf u ∧
    b = (Q.resolve c true).componentOf u) ∨
  ∃ l : Fin Q.loops, a = (Q.resolve c false).loopComponent (old c false l) ∧
    b = (Q.resolve c true).loopComponent (old c true l)

theorem keep {x : Color (Q.resolve c false)} {y : Color (Q.resolve c true)}
    (e : related c x y) (i j) (h : Incident c i j) : x i = y j := by
  have k := (agrees_iff c x y).mpr e
  rcases h with ⟨hi,hj⟩|⟨u,rfl,rfl⟩|⟨l,rfl,rfl⟩
  · obtain ⟨z,hx,hy⟩ := k.same
    exact (hx i hi).trans (hy j hj).symm
  · exact k.dart u
  · exact k.loop l

theorem zero : related c 0 0 :=
  (agrees_iff c 0 0).mp ⟨fun _ => rfl,fun _ => rfl,0,fun _ _ => rfl,fun _ _ => rfl⟩

theorem bridge {m n : ℕ} {o : (Q.resolve c false).Orientation}
    {q : (Q.resolve c true).Orientation} (ho : q.out = o.out)
    (e : (Q.resolve c false).Component ≃ Fin m) (f : (Q.resolve c true).Component ≃ Fin n)
    (r : Fin m → Fin n → Prop)
    (hr : ∀ i j, r i j → Incident c (e.symm i) (f.symm j)) :
    Frame.Motion ⟨_,o,e⟩ ⟨_,q,f⟩ (-1) r := by
  apply Frame.on_codes _ _ _ (transfer c ho) (writhe c ho) (zero c)
  intro x y h i j a
  have k := keep c h _ _ (hr i j a)
  change x (e (e.symm i)) = y (f (f.symm j)) at k
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k

end Saddle
end Positive
