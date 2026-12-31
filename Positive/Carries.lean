import Positive.Stitching

/-!
# Tracking the original components through isotopy

For an isotopy the only propagation of the surviving count is
relabelling. It is convenient to subtract off the current writhe in
the index since only births, deaths and saddles change the Euler
characteristic of the original surface.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Finset

namespace Positive
variable {D Q H : PD} {o : D.Orientation} {q : Q.Orientation} {z : H.Orientation}

def Valid (o : D.Orientation) (k : ℤ) (f : Color D → ℕ) : Prop :=
  (chart o).Counts (k + D.writhe o) f

def Carries (o : D.Orientation) (q : Q.Orientation) (e : D.Component ≃ Q.Component) : Prop :=
  ∀ ⦃k f⦄, Valid o k f → Valid q k (fun b => f (b ∘ e))

structure Both (o : D.Orientation) (q : Q.Orientation) (e : D.Component ≃ Q.Component) : Prop where
  go : Carries o q e
  back : Carries q o e.symm

theorem Carries.trans {e : D.Component ≃ Q.Component} {d : Q.Component ≃ H.Component}
    (a : Carries o q e) (b : Carries q z d) : Carries o z (e.trans d) :=
  fun _ _ h => b (a h)

theorem Both.symm {e : D.Component ≃ Q.Component} (a : Both o q e) : Both q o e.symm :=
  ⟨a.back,a.go⟩

theorem Both.trans {e : D.Component ≃ Q.Component} {d : Q.Component ≃ H.Component}
    (a : Both o q e) (b : Both q z d) : Both o z (e.trans d) :=
  ⟨a.go.trans b.go,b.back.trans a.back⟩

theorem Both.refl (o : D.Orientation) : Both o o (Equiv.refl D.Component) :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem propagate_single {A B : Type} [Fintype A] (g : B → A) (f : A → ℕ) :
    propagate (fun a b => a = g b) f = fun b => f (g b) := by
  funext b
  unfold propagate
  rw [sum_eq_single (g b)]
  · rw [mark_true rfl,mul_one]
  · intro a _ h
    rw [mark_false h,mul_zero]
  · simp

theorem Carries.of_layer {δ : ℤ} (L : Layer (page o) (page q) δ)
    (e : D.Component ≃ Q.Component) (hd : δ = Q.writhe q - D.writhe o)
    (h : ∀ a b, L.rel (oriented o a) (oriented q b) (color a,color b) ↔ a = b ∘ e) :
    Carries o q e := by
  intro k f hf
  have hc := L.transfer (chart o) (chart q) (fun a b => a = b ∘ e) h hf
  rw [propagate_single (fun b => b ∘ e) f,hd,
    show k + D.writhe o + (Q.writhe q - D.writhe o) = k + Q.writhe q by omega] at hc
  exact hc

theorem comp_reverse (e : D.Component ≃ Q.Component) (a : Color D) (b : Color Q) :
    a = b ∘ e ↔ b = a ∘ e.symm := by
  constructor
  · intro h; subst a
    funext y; simp
  · intro h; subst b
    funext x; simp

variable {I : Type} [Fintype I] [DecidableEq I] {O P R : Panel I} {n m : ℕ} {δ ε : ℤ}

theorem Both.of_windows (F : Window (page o) O P) (G : Window (page q) O R)
    {hidden : O.A → Prop} (U : F.Segments hidden) (V : G.Segments hidden)
    (L : Rule P R n δ) (M : Rule R P m ε) (e : D.Component ≃ Q.Component)
    (hO : O.toPage.Stable)
    (hd : δ = Q.writhe q - D.writhe o) (he : ε = -δ)
    (hs : ∀ a b, F.ext (color a) = G.ext (color b) ↔ a = b ∘ e)
    (hl : ∀ b, F.out (oriented o (b ∘ e)) = G.out (oriented q b)) :
    Both o q e := by
  constructor
  · apply Carries.of_layer (L.layer U V hO) _ hd
    intro a b
    change L.disk.whole F G _ _ _ ↔ _
    rw [Disk.whole_clean L.complete F G (clean_color _ _) (clean_color _ _),hs]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hl _,h⟩⟩
  · apply Carries.of_layer (M.layer V U hO) _ (by omega)
    intro b a
    change M.disk.whole G F _ _ _ ↔ _
    rw [Disk.whole_clean M.complete G F (clean_color _ _) (clean_color _ _),← comp_reverse e a b,
      (show G.ext (color b) = F.ext (color a) ↔ F.ext (color a) = G.ext (color b) from eq_comm),hs]
    exact ⟨And.right,fun h => ⟨h.symm ▸ (hl _).symm,h⟩⟩

end Positive
