import Positive.Rim

/-!
# Six ends of a triple point

The three crossings in cyclic order in the polygon are numbered 0,1,2.
In the manuscript's notation A is 1, B is the top-bottom crossing,
and C is the remaining crossing. The boolean b says that the first
dart of crossing 1 is over. Thus B is 2 when b is true, 0 otherwise.

The six inward end labels are s and !t. There is one label 1 in a pair
precisely when s and t agree there. Row I of the table means that they
agree everywhere and are the oriented smoothing for some orientations
of the three strands. Rows II and III use a double label 1 at B and C,
respectively.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive
namespace Triple
open Polygon

abbrev J := Fin 3
abbrev State := Labels J
abbrev Arrows := Ink J

def tri {α : Type} (a b c : α) : J → α := fun j => if j=0 then a else if j=1 then b else c

abbrev lab := @tri Bool

theorem cases_state (s : State) : ∃ a b c, s = lab a b c := by
  refine ⟨s 0,s 1,s 2,?_⟩
  funext j
  fin_cases j <;> rfl

def next : Equiv.Perm J := ⟨tri 1 2 0,tri 2 0 1,by intro i; fin_cases i <;> rfl,
  by intro i; fin_cases i <;> rfl⟩

def over (b : Bool) := lab true b false

def A : J := 1
def B (b : Bool) : J := if b then 2 else 0
def C (b : Bool) : J := if b then 0 else 2

def table (b : Bool) (s t : State) : Bool :=
  let one := fun i => s i == t i
  let both := fun i => s i && !t i
  let none := fun i => !s i && t i
  let rowI := one 0 && one 1 && one 2 && ((s 0 ^^ s 1 ^^ s 2) == b)
  let rowII := both (B b) && ((one A && none (C b)) || (one (C b) && none A))
  let rowIII := both (C b) && one A && none (B b)
  rowI || rowII || rowIII

/-- Actual arrows, numbered from each of the two triangles toward its
ports. At the seam the two readings of an arrow have the same sign. -/
structure Picture (b : Bool) (s t : State) (x y : Arrows) : Prop where
  low : edges next x
  high : edges next y
  join₁ : ∀ i, x (i,3) = y (next i,2)
  join₂ : ∀ i, x (next i,2) = y (i,3)
  fit₁ : ∀ i, smooths (over b i) (s i) (fan x i)
  fit₂ : ∀ i, smooths (over b i) (t i) (fan y i)

def matched (b : Bool) (s t : State) (p : Arrows × Arrows) : Prop :=
  Picture b s t p.1 p.2

theorem seam_iff (x y : Arrows) :
    ends x = ends (flip next y) ↔
      (∀ i, x (i,3) = y (next i,2)) ∧ ∀ i, x (next i,2) = y (i,3) := by
  constructor
  · intro e
    refine ⟨fun i => congrFun e (i,true), fun i => ?_⟩
    have g := congrFun e (next i,false)
    change x (next i,2) = flip next y (next i,2) at g
    rwa [flip2,Equiv.symm_apply_apply] at g
  · rintro ⟨a,b⟩
    funext ⟨i,d⟩
    cases d
    · change x (i,2) = flip next y (i,2)
      rw [flip2,← b,Equiv.apply_symm_apply]
    · exact a i

abbrev lower (b : Bool) := active next (over b)
abbrev upper (b : Bool) := flipped next (over b)

theorem pair_iff (b : Bool) (s t : State) (x y : Arrows) :
    ((lower b).border s).pair ((upper b).border t) (x,y) ↔ Picture b s t x (flip next y) := by
  have se : ends x = ends y ↔
      (∀ i, x (i,3) = flip next y (next i,2)) ∧ ∀ i, x (next i,2) = flip next y (i,3) := by
    rw [← seam_iff,flip_twice]
  exact ⟨fun h => ⟨h.1.1,h.2.1.1,(se.mp h.2.2).1,(se.mp h.2.2).2,h.1.2,h.2.1.2⟩,
    fun h => ⟨⟨h.low,h.fit₁⟩,⟨h.high,h.fit₂⟩,se.mpr ⟨h.join₁,h.join₂⟩⟩⟩

theorem pair_iff_back (b : Bool) (s t : State) (x y : Arrows) :
    ((upper b).border s).pair ((lower b).border t) (x,y) ↔ Picture b s t (flip next x) y := by
  have se : ends x = ends y ↔ ends (flip next x) = ends (flip next y) := by
    constructor
    · intro h; funext p; rw [ends_flip,ends_flip,h]
    · intro h
      have e : ends (flip next (flip next x)) = ends (flip next (flip next y)) := by
        funext p; rw [ends_flip next (flip next x),ends_flip next (flip next y),h]
      simpa only [flip_twice] using e
  rw [seam_iff] at se
  exact ⟨fun h => ⟨h.1.1,h.2.1.1,(se.mp h.2.2).1,(se.mp h.2.2).2,h.1.2,h.2.1.2⟩,
    fun h => ⟨⟨h.low,h.fit₁⟩,⟨h.high,h.fit₂⟩,se.mpr ⟨h.join₁,h.join₂⟩⟩⟩

theorem oriented_parity (b : Bool) (s : State) (x : Arrows)
    (h : (lower b).toPage.clean s x) : (s 0 ^^ s 1 ^^ s 2) = b := by
  have e := (active_clean _ _ h).2
  have eq (i) : s i = (if x (i,0) = x (next i,0)+1 then over b i else !(over b i)) := by
    have a : x (i,1) = x (next i,0)+1 :=
      (show ∀ u v : Bit, u+v=1 → u=v+1 by decide) _ _ (h.1.1 i)
    rw [← e i]
    simp only [chosen,fan,a]
  rw [eq 0,eq 1,eq 2]
  have k : ∀ (b : Bool) (r s t : Bit),
      ((if r = s+1 then true else false) ^^
       (if s = t+1 then b else !b) ^^ (if t = r+1 then false else true)) = b := by decide
  exact k b (x (0,0)) (x (1,0)) (x (2,0))

theorem chosen_flip (x : Arrows) (h : edges next x) (o : Bool) (i : J) :
    chosen o (fan (flip next x) i) = chosen o (fan x i) := by
  have a := h (next.symm i)
  rw [Equiv.apply_symm_apply] at a
  have e := two_differences a ((add_comm _ _).trans (h i))
  have test : ∀ a b c d : Bit, a+b=c+d → (if a=b then o else !o) =
      (if c=d then o else !o) := by cases o <;> decide
  exact test _ _ _ _ e

theorem clean_table (b : Bool) {s t : State} {x y : Arrows}
    (h : (lower b).toPage.clean s x) (k : (lower b).toPage.clean t y)
    (m : ends x = ends (flip next y)) : table b s t = true := by
  obtain ⟨hx,ax⟩ := active_clean _ _ h
  obtain ⟨hy,ay⟩ := active_clean _ _ k
  have e := ends_inj hx (uncut_flip next hy) m
  have eq : s = t := by
    funext i
    rw [← ax i,← ay i,e,chosen_flip y k.1.1]
  subst t
  simp [table,oriented_parity b s x h]

theorem pair_number (b : Bool) (s t : State) :
    number (((lower b).border s).pair ((upper b).border t)) = number (matched b s t) :=
  number_eq (Equiv.prodCongr (Equiv.refl _) (Function.Involutive.toPerm (flip next) (flip_twice next)))
    (fun p => pair_iff b s t p.1 p.2)

theorem pair_number_back (b : Bool) (s t : State) :
    number (((upper b).border s).pair ((lower b).border t)) = number (matched b s t) :=
  number_eq (Equiv.prodCongr (Function.Involutive.toPerm (flip next) (flip_twice next)) (Equiv.refl _))
    (fun p => pair_iff_back b s t p.1 p.2)

end Triple
end Positive
