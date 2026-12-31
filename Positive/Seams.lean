import Positive.Families

/-!
# Incidence graphs of resolved pieces

A vertex is an arc at a regular cut. Sew two vertices together when a
smoothing joins the arcs, a strip continues from one level to the next,
or the two rims of a prescribed annulus must reverse together.

For each sewing we prove a two-sided statement. Given one compatible
orientation, reversing a set of arcs still works exactly when it is
constant across every seam. The graph is built from the individual
pairings. It is independent of which compatible orientation is chosen.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Positive
variable {A B I : Type}

def joinSigns (w : Paint A × Paint B) : Paint (A ⊕ B) := Sum.elim w.1 w.2
def asOne (p : Paint A × Paint B → Prop) (u : Paint (A ⊕ B)) : Prop :=
  p (u ∘ Sum.inl,u ∘ Sum.inr)

def ConstantAlong (E : A → A → Prop) (d : Paint A) : Prop :=
  ∀ ⦃i j⦄, E i j → d i = d j

structure Sewing (p : Paint A → Prop) where
  edge : A → A → Prop
  reverse : ∀ ⦃u⦄, p u → ∀ d : Paint A, p (u+d) ↔ ConstantAlong edge d

namespace Sewing
variable {p q : Paint A → Prop}

def congr (S : Sewing p) (h : ∀ x, q x ↔ p x) : Sewing q where
  edge := S.edge
  reverse := fun u hu d => (h _).trans (S.reverse ((h u).mp hu) d)

def fixed (r : Prop) : Sewing (fun _ : Paint A => r) where
  edge _ _ := False
  reverse := fun _ h _ => ⟨fun _ _ _ e => e.elim,fun _ => h⟩

def both (S : Sewing p) (T : Sewing q) : Sewing (fun x => p x ∧ q x) where
  edge i j := S.edge i j ∨ T.edge i j
  reverse := by
    intro u hu d
    rw [S.reverse hu.1,T.reverse hu.2]
    exact ⟨fun h i j e => e.elim (fun a => h.1 a) (fun a => h.2 a),
      fun h => ⟨fun _ _ a => h (.inl a),fun _ _ a => h (.inr a)⟩⟩

def all {r : I → Paint A → Prop} (S : ∀ i, Sewing (r i)) :
    Sewing (fun x => ∀ i, r i x) where
  edge a b := ∃ i, (S i).edge a b
  reverse := by
    intro u hu d
    simp_rw [fun i => (S i).reverse (hu i) d]
    exact ⟨fun h _ _ ⟨i,e⟩ => h i e,fun h i _ _ e => h ⟨i,e⟩⟩

def conditional (r : Prop) (S : Sewing p) : Sewing (fun x => r → p x) where
  edge a b := r ∧ S.edge a b
  reverse := by
    intro u hu d
    exact ⟨fun h _ _ e => (S.reverse (hu e.1) d).mp (h e.1) e.2,
      fun h hr => (S.reverse (hu hr) d).mpr fun _ _ e => h ⟨hr,e⟩⟩

/-- Read an arc, possibly changing its reference direction. -/
def along (S : Sewing p) (f : A → B) (g : Paint B → Paint A)
    (hg : ∀ x d, g (x+d) = g x + d ∘ f) : Sewing (fun x => p (g x)) where
  edge i j := ∃ a b, S.edge a b ∧ f a = i ∧ f b = j
  reverse := by
    intro u hu d
    rw [hg,S.reverse hu]
    constructor
    · rintro h _ _ ⟨a,b,e,rfl,rfl⟩
      exact h e
    · intro h a b e
      exact h ⟨a,b,e,rfl,rfl⟩

def pull (S : Sewing p) (f : A → B) : Sewing (fun x => p (x ∘ f)) :=
  S.along f (fun x => x ∘ f) (fun _ _ => rfl)

/-- A single seam, with either agreement or opposition of the two arrows. -/
def pair (i j : A) (r : Bit) : Sewing (fun u => u i + u j = r : Paint A → Prop) where
  edge a b := a = i ∧ b = j
  reverse := by
    intro u hu d
    rw [Pi.add_apply,Pi.add_apply,add_add_add_comm,hu,add_eq_left]
    rw [show ∀ a b : Bit, a+b = 0 ↔ a = b by decide]
    exact ⟨fun h _ _ ⟨rfl,rfl⟩ => h,fun h => h ⟨rfl,rfl⟩⟩

def tie (i j : A) : Sewing (fun u => u i = u j : Paint A → Prop) :=
  (pair i j 0).congr (fun u => (show ∀ a b : Bit, a = b ↔ a+b = 0 by decide) _ _)

end Sewing

/-- A map of assignments obtained by reading individual arcs.
There is no dependence on any ordering of the arcs. -/
structure Copies (g : Paint A → Paint B) where
  arc : B → A
  read : ∀ u j, g u j = u (arc j)

/-- Values propagated by equalities alone are copied from individual
inputs. Test a column of the full table of assignments for being an
input column. The test gives zero on the inputs and therefore also
on the outputs. This works even if the set of inputs is empty. -/
def Copies.of_equalities (g : Paint A → Paint B)
    (h : ∀ f : (Paint A → Bit) → Bit,
      g (fun i => f (fun x => x i)) = fun j => f (fun x => g x j)) : Copies g := by
  let test : (Paint A → Bit) → Bit :=
    fun c => if ∃ i, ∀ x, c x = x i then 0 else 1
  have hz : g 0 = 0 := h (fun _ => 0)
  have hi : (fun i => test (fun x => x i)) = 0 :=
    funext fun i => if_pos ⟨i,fun _ => rfl⟩
  have e := h test
  rw [hi,hz] at e
  have out (j) : ∃ i, ∀ x, g x j = x i := by
    by_contra hn
    exact bit_zero_ne_one ((congrFun e j).trans (if_neg hn))
  choose a ha using out
  exact ⟨a,fun u j => ha j u⟩

end Positive
