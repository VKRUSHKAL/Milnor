import Positive.Rim

/-!
# A double interval with both endpoints on the same side of a cut

At a bigon the two labels must be opposite. The four arrows at the
second crossing are the four arrows at the first read in the reverse
order within each pair and with all directions reversed. Hence either
both ends are free or neither is. If both are free, successful
promotions occur together.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace Positive
namespace Bigon
open Polygon

abbrev next : Equiv.Perm Bool := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩
abbrev over : Bool → Bool := (!·)
def good (s : Labels Bool) : Prop := s false ≠ s true

theorem outer {s : Labels Bool} {x y : Ink Bool} (h : closed next over s (x,y)) (j : Bool) :
    y (j,3) + y (!j,2) = 1 := by
  have h3 : x (j,3) = y (j,3) := congrFun h.2.2 (j,true)
  have h2 : x (!j,2) = y (!j,2) := congrFun h.2.2 (!j,false)
  rw [← h3,← h2]
  exact (two_differences (h.1.2 j).2 (h.1.2 (!j)).1).symm.trans (h.1.1 j)

theorem free_both {s : Labels Bool} {x y : Ink Bool} (h : closed next over s (x,y)) :
    loose (fan y false) = loose (fan y true) := by
  have h₁ : y (false,1) + y (true,0) = 1 := h.2.1.1 false
  have h₂ : y (true,1) + y (false,0) = 1 := h.2.1.1 true
  have h₃ : y (false,3) + y (true,2) = 1 := outer h false
  have h₄ : y (true,3) + y (false,2) = 1 := outer h true
  have inv : ∀ a b : Bit, a+b=1 → b=a+1 := by decide
  have e : ∀ a b c d : Bit, decide (a+b=1 ∧ c=a ∧ d=b) =
      decide ((b+1)+(a+1)=1 ∧ d+1=b+1 ∧ c+1=a+1) := by decide
  simp only [loose,fan,inv _ _ h₁,inv _ _ ((add_comm _ _).trans h₂),inv _ _ h₃,
    inv _ _ ((add_comm _ _).trans h₄)]
  exact e _ _ _ _

theorem odd_pair {s : Labels Bool} {y : Ink Bool} (h : (active next over).toPage.clean s y) :
    good s := by
  obtain ⟨_,e⟩ := active_clean _ _ h
  have h₁ : y (false,1) + y (true,0) = 1 := h.1.1 false
  have h₂ : y (true,1) + y (false,0) = 1 := h.1.1 true
  have k : ∀ a b c d : Bit, b+c=1 → d+a=1 →
      (if a=b then true else false) ≠ (if c=d then false else true) := by decide
  unfold good
  rw [← e false,← e true]
  exact k _ _ _ _ h₁ h₂

theorem parity (b : Bool) {s : Labels Bool} {x y : Ink Bool} (h : closed next over s (x,y)) :
    changes b ((active next over).free y) (fun t => flag (good t)) s = 0 := by
  rw [changes,sum_bool]
  have e := free_both h
  simp only [change,e,good,toggle_at,toggle_off (show false ≠ true by decide),
    toggle_off (show true ≠ false by decide)]
  cases b <;> cases s false <;> cases s true <;> simp [flag]

def both (x : Rays) : Ink Bool := fun p =>
  if p.1 then four (x 1+1) (x 0+1) (x 3+1) (x 2+1) p.2 else x p.2

theorem both_edges (x : Rays) : edges next (both x) := by
  intro j
  cases j
  · change x 1 + (x 1 + 1) = 1
    rw [← add_assoc,bit_twice,zero_add]
  · change x 0 + 1 + x 0 = 1
    rw [add_comm (x 0 + 1),← add_assoc,bit_twice,zero_add]

def sample (l : Bool) (a b : Bit) : Ink Bool × Ink Bool :=
  let r := if l then four a b (b+1) (a+1) else four a (a+1) b (b+1)
  (both (four (r 2+1) (r 3+1) (r 2) (r 3)), both r)

theorem sample_ok (s : Labels Bool) (hs : good s) (a b : Bit) :
    closed next over s (sample (s false) a b) := by
  have ht : s true = !s false := (show ∀ p q : Bool, p ≠ q → q = !p by decide) _ _ hs
  have rev : ∀ t : Bit, t+1+t=1 := by decide
  have rev' : ∀ t : Bit, t+(t+1)=1 := by decide
  refine ⟨⟨both_edges _,?_⟩,⟨both_edges _,?_⟩,?_⟩
  · intro j
    cases j <;> simp [sample,straight,both,fan,rev,rev']
  · intro j
    cases j <;> try simp only [ht]
    all_goals cases s false <;>
      simp [sample,smooths,joins,fan,over,both,rev,rev']
  · funext ⟨j,k⟩
    cases j <;> cases k <;> rfl

theorem sample_inj (l : Bool) : Function.Injective (fun p : Bit × Bit => sample l p.1 p.2) := by
  intro p q h
  cases l
  · exact Prod.ext (congrArg (fun w => w.2 (false,0)) h) (congrArg (fun w => w.2 (false,2)) h)
  · exact Prod.ext (congrArg (fun w => w.2 (false,0)) h) (congrArg (fun w => w.2 (false,1)) h)

/-- On the small sphere either allowed complementary pair gives exactly
two circuits. Read one arrow on each at the first crossing. -/
theorem circuits (s : Labels Bool) (hs : good s) :
    number (closed next over s) = 2 ^ (2 : ℕ) := by
  have t : Fintype.card (Bit × Bit) = 2 ^ (2 : ℕ) := two_bits
  rw [← t]
  apply le_antisymm
  · let get := fun w : Subtype (closed next over s) =>
      (w.val.2 (false,0),w.val.2 (false,if s false then 1 else 2))
    refine inject_size get ?_
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,k⟩ e
    have f : ∀ {a b c d : Bit}, a+b=1 → c+d=1 → a=c → b=d := by decide
    have g : ∀ {a b c d : Bit}, a+b=1 → c+d=1 → b=d → a=c := by decide
    have a : y (false,0) = v (false,0) := congrArg Prod.fst e
    have b : y (false,if s false then 1 else 2) = v (false,if s false then 1 else 2) :=
      congrArg Prod.snd e
    have l : joins true (s false) (y (false,0)) (y (false,1)) (y (false,2)) (y (false,3)) :=
      h.2.1.2 false
    have m : joins true (s false) (v (false,0)) (v (false,1)) (v (false,2)) (v (false,3)) :=
      k.2.1.2 false
    have turns : ∀ j : Turn, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    have base (j : Turn) : y (false,j) = v (false,j) := by
      cases tag : s false
      · simp only [joins,tag] at l m b
        rcases turns j with rfl|rfl|rfl|rfl
        · exact a
        · exact f l.1 m.1 a
        · exact b
        · exact f l.2 m.2 b
      · simp only [joins,tag,if_true] at l m b
        rcases turns j with rfl|rfl|rfl|rfl
        · exact a
        · exact b
        · exact f l.2 m.2 b
        · exact f l.1 m.1 a
    have eq : y = v := by
      funext ⟨i,j⟩
      cases i with
      | false => exact base j
      | true =>
        rcases turns j with rfl|rfl|rfl|rfl
        · exact f (h.2.1.1 false) (k.2.1.1 false) (base 1)
        · exact g (h.2.1.1 true) (k.2.1.1 true) (base 0)
        · exact f (outer h false) (outer k false) (base 3)
        · exact g (outer h true) (outer k true) (base 2)
    exact Subtype.ext (Prod.ext
      (ends_inj h.1.2 k.1.2 (h.2.2.trans ((congrArg ends eq).trans k.2.2.symm))) eq)
  · exact by_disks _ (sample_inj (s false)) (fun _ => sample_ok s hs _ _)

def rim (b : Bool) : Rim next over b 0 where
  allowed := good
  guard _ := True
  sewing := Sewing.fixed True
  family := fun _ _ _ _ _ _ => trivial
  parity := fun _ _ _ h _ => parity b h
  patch := .disks 2
  balance := by simp
  counts := by
    intro s h
    have he : (fun w => closed next over s w ∧ True) = closed next over s :=
      funext fun _ => and_true _
    rw [he]
    exact Patch.disks_count (circuits s h)
  clean := fun _ _ h => ⟨odd_pair h,trivial⟩

end Bigon
end Positive
