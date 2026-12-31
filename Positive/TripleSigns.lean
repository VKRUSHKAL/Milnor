import Positive.Triple

/-!
# Counting promotions from the six end labels

Once the arrows fit, freeness at a vertex is detected by its opposite
darts carrying the same direction. This expresses the number of successful
promotions as a sum in the two-element field, with one term per possible
addition to the table. Each term uses just two opposite rays.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Positive
namespace Triple
open Polygon

def mark (x : Rays) : Bit := 1 + x 0 + x 2

theorem mark_eq {x : Rays} {o s : Bool} (h : smooths o s x) :
    (if loose x then (1 : Bit) else 0) = mark x := by
  have key : ∀ (a b c d : Bit) (o s : Bool), joins o s a b c d →
      (if a+b=1 ∧ c=a ∧ d=b then (1 : Bit) else 0) = 1+a+c := by decide
  simp only [mark,loose,decide_eq_true_eq]
  exact key _ _ _ _ o s h

def selected (target s allowed : Bool) (x : Rays) : Bit :=
  if s != target && allowed then mark x else 0

theorem count_site {x : Arrows} {b target : Bool} {s : State} (f : State → Bool) (i : J)
    (h : smooths (over b i) (s i) (fan x i)) :
    change target ((lower b).free x) i (fun a => flag (f a = true)) s =
      selected target (s i) (f (toggle i s)) (fan x i) := by
  change (if loose (fan x i) = true ∧ s i ≠ target then flag (f (toggle i s) = true) else 0) = _
  unfold selected
  rw [← mark_eq h]
  cases target <;> cases s i <;> cases f (toggle i s) <;> simp [flag]

def left (b : Bool) (s t : State) (x : Arrows) (i : J) :=
  selected true (s i) (table b (toggle i s) t) (fan x i)
def right (b : Bool) (s t : State) (y : Arrows) (i : J) :=
  selected false (t i) (table b s (toggle i t)) (fan y i)

def score (b : Bool) (s t : State) (x y : Arrows) : Bit :=
  (left b s t x 0 + left b s t x 1 + left b s t x 2) +
  (right b s t y 0 + right b s t y 1 + right b s t y 2)

theorem sum_three (f : J → Bit) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset J) = {0,1,2} by decide]
  simp [add_assoc]

theorem parity_of_score {b : Bool} {s t : State} {x y : Arrows}
    (h : Picture b s t x y) (hz : score b s t x y = 0) :
    changes true ((lower b).free x) (fun a => flag (table b a t = true)) s =
    changes false ((lower b).free y) (fun a => flag (table b s a = true)) t := by
  rw [← bit_add_zero,changes,changes,sum_three,sum_three]
  simp only [count_site (fun a => table b a t) _ (h.fit₁ _),
    count_site (fun a => table b s a) _ (h.fit₂ _)]
  exact hz

end Triple
end Positive
