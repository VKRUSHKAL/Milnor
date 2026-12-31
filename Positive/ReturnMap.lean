import Positive.TripleSigns

/-!
# The triple sphere cut at a four-point section

There is a section meeting the arcs of the link diagram in four points.
At each of the three stages, a ray numbered 0 or 2 is joined to a ray
numbered 1 or 3. The following old arc leads to ray 0 or 2 of the next
stage. The four points therefore undergo a permutation. Each orbit
gives one circle. Colours propagate by the very same permutation.

The table is characterized by the number of marked ends, the three
circuits and the exclusion of the double A. The possible additions to
an erased label are read on the same section.
-/
set_option autoImplicit false
noncomputable section
open Positive Positive.Polygon Positive.Triple
namespace ReturnMap

abbrev Quad (A : Type) := (A × A) × (A × A)
abbrev Strip := J → Quad Bit

/-- The two half-diagrams have opposite conventions on the common rim.
Record the four colours on the incoming section. -/
def readAt (x y : Arrows) (i : J) : Quad Bit :=
  ((x (i,0),x (i,2)),(y (i,0)+1,y (i,2)+1))

/-- Exchange the two positions of a half-diagram for the pairing
03,12. The two arcs on the rim then change half-diagrams. -/
def step {A : Type} (o s t : Bool) (z : Quad A) : Quad A :=
  let a := if o = s then z.1.swap else z.1
  let c := if o = t then z.2.swap else z.2
  ((a.1,c.2),(c.1,a.2))

def run {A : Type} (b : Bool) (s t : State) (i : J) (z : Quad A) : Quad A :=
  step (over b i) (s i) (t i) z

def back {A : Type} (b : Bool) (s t : State) (z : Quad A) : Quad A :=
  run b s t 2 (run b s t 1 (run b s t 0 z))

def travel {A : Type} (b : Bool) (s t : State) (z : Quad A) : J → Quad A :=
  tri z (run b s t 0 z) (run b s t 1 (run b s t 0 z))

def coherent (b : Bool) (s t : State) (w : Strip) : Prop :=
  ∀ i, run b s t i (w i) = w (next i)

/-- Reconstruct all arrows, including the opposite ends of the old arcs. -/
def below (w : Strip) : Arrows := fun p =>
  if p.2=0 then (w p.1).1.1 else if p.2=1 then (w (next p.1)).1.1 + 1
  else if p.2=2 then (w p.1).1.2 else (w (next p.1)).2.2 + 1

def above (w : Strip) : Arrows := fun p =>
  if p.2=0 then (w p.1).2.1 + 1 else if p.2=1 then (w (next p.1)).2.1
  else if p.2=2 then (w p.1).2.2 + 1 else (w (next p.1)).1.2

private theorem plus (u : Bit) : u+1+1 = u :=
  (show ∀ v : Bit, v+1+1=v by decide) u

private theorem read_draw (w : Strip) : readAt (below w) (above w) = w := by
  funext i
  change (((w i).1.1,(w i).1.2),((w i).2.1+1+1,(w i).2.2+1+1)) = w i
  rw [plus,plus]

private theorem draw_read {b : Bool} {s t : State} {x y : Arrows}
    (h : Picture b s t x y) :
    below (readAt x y) = x ∧ above (readAt x y) = y := by
  have four : ∀ j : Turn, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  have reverse : ∀ u v : Bit, u+v=1 → v+1=u := by decide
  constructor
  · funext ⟨i,j⟩
    rcases four j with rfl|rfl|rfl|rfl
    · rfl
    · exact reverse _ _ (h.low i)
    · rfl
    · exact (plus _).trans (h.join₁ i).symm
  · funext ⟨i,j⟩
    rcases four j with rfl|rfl|rfl|rfl
    · exact plus _
    · exact reverse _ _ (h.high i)
    · exact plus _
    · exact h.join₂ i

private theorem forward {b : Bool} {s t : State} {x y : Arrows}
    (h : Picture b s t x y) : coherent b s t (readAt x y) := by
  have pair : ∀ (o s : Bool) (a b c d u : Bit),
      joins o s a b c d → b+u=1 →
      (if o=s then (c,a) else (a,c)) = (u,d+1) ∧
      (if o=s then (c+1,a+1) else (a+1,c+1)) = (u+1,d) := by decide
  intro i
  have lo := (pair _ _ _ _ _ _ _ (h.fit₁ i) (h.low i)).1
  have hi := (pair _ _ _ _ _ _ _ (h.fit₂ i) (h.high i)).2
  unfold fan at lo hi
  rw [h.join₁ i] at lo
  rw [← h.join₂ i] at hi
  unfold run step readAt
  dsimp only [Prod.swap]
  rw [lo,hi]

private theorem drawn {b : Bool} {s t : State} {w : Strip}
    (h : coherent b s t w) : Picture b s t (below w) (above w) := by
  have ed : ∀ a : Bit, a+1+a=1 ∧ a+(a+1)=1 := by decide
  have pairs : ∀ (o s t : Bool) (a c u v : Bit),
      let z := step o s t ((a,c),(u,v))
      joins o s a (z.1.1+1) c (z.2.2+1) ∧ joins o t (u+1) z.2.1 (v+1) z.1.2 := by
    decide
  have atI (i : J) := pairs (over b i) (s i) (t i) (w i).1.1 (w i).1.2 (w i).2.1 (w i).2.2
  have both (i : J) : smooths (over b i) (s i) (fan (below w) i) ∧
      smooths (over b i) (t i) (fan (above w) i) := by
    have a := atI i
    change (let z := run b s t i (w i)
            joins (over b i) (s i) (w i).1.1 (z.1.1+1) (w i).1.2 (z.2.2+1) ∧
            joins (over b i) (t i) ((w i).2.1+1) z.2.1 ((w i).2.2+1) z.1.2) at a
    rw [h i] at a
    exact a
  exact ⟨fun i => (ed (w (next i)).1.1).1, fun i => (ed (w (next i)).2.1).2,
    fun _ => rfl,fun _ => rfl,fun i => (both i).1,fun i => (both i).2⟩

private theorem propagate {b : Bool} {s t : State} {w : Strip} (h : coherent b s t w) :
    travel b s t (w 0) = w ∧ back b s t (w 0) = w 0 := by
  have h0 : run b s t 0 (w 0) = w 1 := h 0
  have h1 : run b s t 1 (w 1) = w 2 := h 1
  have h2 : run b s t 2 (w 2) = w 0 := h 2
  unfold travel back
  rw [h0,h1,h2]
  refine ⟨?_,rfl⟩
  funext i
  fin_cases i <;> rfl

private theorem coherent_of_fixed {b : Bool} {s t : State} {z : Quad Bit}
    (h : back b s t z = z) : coherent b s t (travel b s t z) := by
  intro i
  fin_cases i
  · rfl
  · rfl
  · exact h

/-- The complete arrow data are equivalent to a colouring of the
four-point section which is unchanged by the first return. -/
def fixedEquiv (b : Bool) (s t : State) :
    Subtype (matched b s t) ≃ {q : Quad Bit // back b s t q = q} where
  toFun p := ⟨readAt p.val.1 p.val.2 0,(propagate (forward p.property)).2⟩
  invFun q :=
    let w := travel b s t q.val
    ⟨(below w,above w),drawn (coherent_of_fixed q.property)⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    change (below (travel b s t (readAt x y 0)),above (travel b s t (readAt x y 0))) = (x,y)
    rw [(propagate (forward h)).1]
    exact Prod.ext (draw_read h).1 (draw_read h).2
  right_inv := by
    rintro ⟨q,h⟩
    apply Subtype.ext
    change readAt (below (travel b s t q)) (above (travel b s t q)) 0 = q
    rw [read_draw]
    rfl

abbrev Slots := Quad (Fin 4)
def initial : Slots := ((0,1),(2,3))

/-- Exactly two of the four positions are interchanged. -/
def IsSwap (w : Slots) : Prop :=
  w = ((1,0),(2,3)) ∨ w = ((2,1),(0,3)) ∨ w = ((3,1),(2,0)) ∨
  w = ((0,2),(1,3)) ∨ w = ((0,3),(2,1)) ∨ w = ((0,1),(3,2))

/-- An upper smoothing is read from the opposite side of its disk. -/
def ones (s t : State) (i : J) : ℕ := (s i).toNat + (!t i).toNat

/-- A permutation of a four-point section has three circuits precisely
when it is a transposition. The last condition excludes both ends of A. -/
def linkRule (b : Bool) (s t : State) : Prop :=
  ones s t 0 + ones s t 1 + ones s t 2 = 3 ∧
  IsSwap (back b s t initial) ∧ ones s t A ≠ 2

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 2500000 in
theorem rule_iff (b : Bool) (s t : State) :
    table b s t = true ↔ linkRule b s t := by
  obtain ⟨a,c,e,rfl⟩ := cases_state s
  obtain ⟨u,v,w,rfl⟩ := cases_state t
  unfold linkRule IsSwap
  cases b <;> cases a <;> revert c e u v w <;> decide

theorem transposition (b : Bool) (s t : State) (ok : table b s t = true) :
    IsSwap (back b s t initial) := ((rule_iff b s t).mp ok).2.1

private def paint {A : Type} (z : Quad A) (j : Fin 4) : A :=
  if j=0 then z.1.1 else if j=1 then z.1.2 else if j=2 then z.2.1 else z.2.2

private def applyPaint (z : Quad Bit) (w : Slots) : Quad Bit :=
  ((paint z w.1.1,paint z w.1.2),(paint z w.2.1,paint z w.2.2))

private theorem through (z : Quad Bit) (o a c : Bool) (w : Slots) :
    step o a c (applyPaint z w) = applyPaint z (step o a c w) := by
  cases o <;> cases a <;> cases c <;> rfl

private theorem back_paint (b : Bool) (s t : State) (z : Quad Bit) :
    back b s t z = applyPaint z (back b s t initial) := by
  unfold back run
  rw [←through,←through,←through]
  rfl

private def both (f : Bit → ℕ) := f 0 + f 1
private def onFour (f : Quad Bit → ℕ) :=
  both fun a => both fun c => both fun u => both fun v => f ((a,c),(u,v))

private theorem sum_bits (f : Bit → ℕ) : ∑ x, f x = both f := by
  rw [show (Finset.univ : Finset Bit) = {0,1} by decide]
  simp [both]

private theorem counts (p : Quad Bit → Prop) [DecidablePred p] :
    number p = onFour (fun z => if p z then 1 else 0) := by
  rw [number,Fintype.card_subtype,← Nat.cast_id (Finset.card _),Finset.natCast_card_filter]
  simp only [Fintype.sum_prod_type,sum_bits,both,onFour]

private theorem swap_count {w : Slots} (ok : IsSwap w) :
    number (fun z : Quad Bit => applyPaint z w = z) = 8 := by
  rw [counts]
  rcases ok with h|h|h|h|h|h <;> rw [h] <;> decide

/-- The other odd permutations of the four-point section are four-cycles. -/
def IsLong (w : Slots) : Prop :=
  w = ((1,2),(3,0)) ∨ w = ((1,3),(0,2)) ∨ w = ((2,0),(3,1)) ∨
  w = ((2,3),(1,0)) ∨ w = ((3,0),(1,2)) ∨ w = ((3,2),(0,1))

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 2500000 in
theorem odd_return (b : Bool) (s t : State)
    (h : ones s t 0 + ones s t 1 + ones s t 2 = 3) :
    IsSwap (back b s t initial) ∨ IsLong (back b s t initial) := by
  obtain ⟨a,c,e,rfl⟩ := cases_state s
  obtain ⟨u,v,w,rfl⟩ := cases_state t
  unfold IsSwap IsLong
  cases b <;> cases a <;> revert c e u v w <;> decide

/-- There is a coherent choice of arrows for every set of smoothings:
use one colour on the entire section and propagate it. -/
theorem inhabited (b : Bool) (s t : State) : 0 < number (matched b s t) := by
  rw [number_equiv (fixedEquiv b s t)]
  let q : Quad Bit := ((0,0),(0,0))
  have const (i : J) : run b s t i q = q := by
    unfold run
    cases over b i <;> cases s i <;> cases t i <;> rfl
  exact number_pos (x := q) (by unfold back; rw [const,const,const])

private theorem long_count {w : Slots} (ok : IsLong w) :
    number (fun z : Quad Bit => applyPaint z w = z) = 2 := by
  rw [counts]
  rcases ok with h|h|h|h|h|h <;> rw [h] <;> decide

theorem swap_of_eight (b : Bool) (s t : State)
    (h : ones s t 0 + ones s t 1 + ones s t 2 = 3)
    (h8 : number (matched b s t) = 8) : IsSwap (back b s t initial) := by
  rcases odd_return b s t h with ok | no
  · exact ok
  · rw [number_equiv (fixedEquiv b s t)] at h8
    simp_rw [back_paint] at h8
    exact absurd ((long_count no).symm.trans h8) (by decide)

/-- Each orbit takes one colour. A transposition on four points has
three orbits and hence eight choices. -/
theorem three_disks (b : Bool) (s t : State) (ok : table b s t = true) :
    number (matched b s t) = 8 := by
  rw [number_equiv (fixedEquiv b s t)]
  simp_rw [back_paint]
  exact swap_count (transposition b s t ok)

/- For the parity check, record which two incoming strands meet at
each candidate for promotion. The labels refer to the four points
of the section, before any smoothing is performed. -/

abbrev Pair := Fin 4 × Fin 4

private def offer (target old allowed : Bool) (e : Pair) : List Pair :=
  if old != target && allowed then [e] else []

private def low (b : Bool) (s t : State) (i : J) : List Pair :=
  offer true (s i) (table b (toggle i s) t) (travel b s t initial i).1

private def high (b : Bool) (s t : State) (i : J) : List Pair :=
  offer false (t i) (table b s (toggle i t)) (travel b s t initial i).2

def candidates (b : Bool) (s t : State) : List Pair :=
  low b s t 0 ++ low b s t 1 ++ low b s t 2 ++
  high b s t 0 ++ high b s t 1 ++ high b s t 2

/-- The exceptional square in the exchange lemma, with the two
possible labellings of the section. -/
def cycle (b : Bool) : List Pair :=
  if b then [(0,1),(0,2),(2,3),(3,1)] else [(1,3),(3,0),(2,0),(2,1)]

def inside (w : Slots) (e : Pair) : Prop :=
  e.2 = paint w e.1 ∨ e.2 = paint w (paint w e.1)

/-- After erasure, exactly the two ends of B are marked. -/
def exceptional (b : Bool) (s t : State) : Bool :=
  ones s t A == 0 && ones s t (B b) == 2 && ones s t (C b) == 0

/-- If E = B, the return is the identity and the possible additions
form a four-cycle. Otherwise, either there is no candidate or both
candidates join strands on a single initial circuit, so split it. -/
def Shape (b : Bool) (s t : State) : Prop :=
  let w := back b s t initial
  let c := candidates b s t
  if exceptional b s t then w=initial ∧ c=cycle b
  else (c.length = 0 ∨ c.length = 2) ∧ ∀ e ∈ c, inside w e

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 1900000 in
theorem shape (b : Bool) (s t : State) : Shape b s t := by
  obtain ⟨a,c,e,rfl⟩ := cases_state s
  obtain ⟨u,v,w,rfl⟩ := cases_state t
  unfold Shape inside
  cases b <;> cases a <;> revert c e u v w <;> decide

private def weight (z : Quad Bit) (e : Pair) : Bit :=
  1 + paint z e.1 + paint z e.2

private theorem see (b : Bool) (s t : State) (z : Quad Bit) (i : J) :
    travel b s t z i = applyPaint z (travel b s t initial i) := by
  fin_cases i
  · rfl
  · change step _ _ _ z = applyPaint z (step (over b 0) (s 0) (t 0) initial)
    rw [← through]
    rfl
  · change run b s t 1 (run b s t 0 z) =
      applyPaint z (run b s t 1 (run b s t 0 initial))
    unfold run
    rw [← through,← through]
    rfl

private theorem low_eq (b : Bool) (s t : State) (z : Quad Bit) (i : J) :
    left b s t (below (travel b s t z)) i = ((low b s t i).map (weight z)).sum := by
  change (if s i != true && table b (toggle i s) t
    then 1 + (travel b s t z i).1.1 + (travel b s t z i).1.2 else (0:Bit)) = _
  rw [see]
  unfold low offer
  split <;> simp [weight,applyPaint]

private theorem high_eq (b : Bool) (s t : State) (z : Quad Bit) (i : J) :
    right b s t (above (travel b s t z)) i = ((high b s t i).map (weight z)).sum := by
  have shift : ∀ x y : Bit, 1 + (x+1) + (y+1) = 1 + x + y := by decide
  change (if t i != false && table b s (toggle i t)
    then 1 + ((travel b s t z i).2.1 + 1) + ((travel b s t z i).2.2 + 1) else (0:Bit)) = _
  rw [shift,see]
  unfold high offer
  split <;> simp [weight,applyPaint]

private theorem score_eq (b : Bool) (s t : State) (z : Quad Bit) :
    score b s t (below (travel b s t z)) (above (travel b s t z)) =
      ((candidates b s t).map (weight z)).sum := by
  simp only [score,candidates,low_eq,high_eq,List.map_append,List.sum_append,add_assoc]

private theorem four_cycle (z : Quad Bit) (b : Bool) :
    ((cycle b).map (weight z)).sum = 0 := by
  obtain ⟨⟨a,c⟩,u,v⟩ := z
  revert a c u v b
  decide

private theorem constant {b : Bool} {s t : State} {z : Quad Bit}
    (h : back b s t z = z) (i : Fin 4) :
    paint z (paint (back b s t initial) i) = paint z i := by
  have eq := congrArg (fun x => paint x i) ((back_paint b s t z).symm.trans h)
  fin_cases i <;> exact eq

private theorem one {b : Bool} {s t : State} {z : Quad Bit}
    (h : back b s t z = z) {e : Pair} (g : inside (back b s t initial) e) :
    weight z e = 1 := by
  unfold weight
  rcases g with p|p
  · rw [p,constant h]
    exact (show ∀ a : Bit, 1+a+a=1 by decide) _
  · rw [p,constant h,constant h]
    exact (show ∀ a : Bit, 1+a+a=1 by decide) _

private theorem check (b : Bool) (s t : State) (z : Quad Bit)
    (h : back b s t z = z) :
    score b s t (below (travel b s t z)) (above (travel b s t z)) = 0 := by
  rw [score_eq]
  have a := shape b s t
  unfold Shape at a
  dsimp only at a
  split at a
  · rw [a.2,four_cycle]
  · rcases a with ⟨no|two,all⟩
    · rw [List.length_eq_zero_iff.mp no];rfl
    · obtain ⟨p,q,hpq⟩ := List.length_eq_two.mp two
      rw [hpq] at all ⊢
      have hp := one h (all p (by simp))
      have hq := one h (all q (by simp))
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hp,hq]
      decide

theorem score_zero (b : Bool) (s t : State) (x y : Arrows)
    (h : Picture b s t x y) : score b s t x y = 0 := by
  obtain ⟨hw,hz⟩ := propagate (forward h)
  have r := check b s t _ hz
  rwa [hw,(draw_read h).1,(draw_read h).2] at r

end ReturnMap

/- The interfaces for the two directions of the movie. -/
namespace Positive.Triple

theorem three_disks (b : Bool) (s t : State) (h : table b s t = true) :
    number (matched b s t) = 8 := ReturnMap.three_disks b s t h

theorem score_zero (b : Bool) (s t : State) (x y : Arrows)
    (h : Picture b s t x y) : score b s t x y = 0 :=
  ReturnMap.score_zero b s t x y h

end Positive.Triple
