import Positive.Detach
import Positive.Diagram

/-!
# Passing straight through erased vertices

The pulled-straight diagram records every surviving dart. At a deleted
crossing we restore the original two strands. For a closed strand one
may first use an arbitrary value. The actual value will be fixed by
the component name.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram

namespace Positive
variable {D : PD}

def tied (D : PD) (cs : List D.Crossing) (f : Paint D.Dart) : Prop :=
  ∀ d : D.Dart, d.1 ∈ cs → f (D.opp d) = f d

theorem hold_straight {cs : List D.Crossing} {f : Paint D.Dart}
    (h : Hold D.edge f) (ht : tied D cs f) : Hold (D.straightened cs) f := by
  induction cs with
  | nil => exact h
  | cons c cs ih =>
    have e : Hold (D.straightened cs) f := ih (fun d hd => ht _ (List.mem_cons_of_mem _ hd))
    rw [PD.straightened]
    have a : f (c,0) = f (c,2) := (ht (c,0) (List.mem_cons_self)).symm
    have b : f (c,1) = f (c,3) := (ht (c,1) (List.mem_cons_self)).symm
    exact (e.move a).move b

theorem reopen_many {cs : List D.Crossing} (hn : cs.Nodup)
    {f : Paint D.Dart} (hf : Hold (D.straightened cs) f) :
    ∃ g, Hold D.edge g ∧ tied D cs g ∧ ∀ d : D.Dart, d.1 ∉ cs → g d = f d := by
  induction cs generalizing f with
  | nil => exact ⟨f,hf,fun _ h => (List.not_mem_nil h).elim,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [PD.straightened] at hf
    obtain ⟨f',hf',a,b,off,-,-⟩ := reopen_two
      (D.straightened_straightened cs) (D.straightened_ne cs)
      (PD.mk_ne_mk_of_ne c (show (0 : Turn) ≠ 2 by decide))
      (PD.mk_ne_mk_of_ne c (show (1 : Turn) ≠ 3 by decide))
      (PD.mk_ne_mk_of_ne c (show (1 : Turn) ≠ 0 by decide))
      (PD.mk_ne_mk_of_ne c (show (1 : Turn) ≠ 2 by decide))
      (PD.mk_ne_mk_of_ne c (show (3 : Turn) ≠ 0 by decide))
      (PD.mk_ne_mk_of_ne c (show (3 : Turn) ≠ 2 by decide)) hf 0 0
    obtain ⟨g,hg,tg,eg⟩ := ih hnd hf'
    refine ⟨g,hg,?_,?_⟩
    · rintro ⟨k,i⟩ h
      rcases List.mem_cons.mp h with hk|h'
      · change k = c at hk
        subst k
        rw [eg _ (show c ∉ cs from hnot),eg _ (show c ∉ cs from hnot)]
        have hi : ∀ i : Turn, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
        rcases hi i with rfl|rfl|rfl|rfl
        · exact a.symm
        · exact b.symm
        · exact a
        · exact b
      · exact tg _ h'
    · intro d h
      have hd : d.1 ≠ c := fun e => h (List.mem_cons.mpr (.inl e))
      have ne (i : Turn) : d ≠ (c,i) := fun e => hd (congrArg Prod.fst e)
      exact (eg _ fun e => h (List.mem_cons_of_mem _ e)).trans (off d (ne _) (ne _) (ne _) (ne _))

def atDart (u : Stripes D) : Paint D.Dart := fun d => u (D.edgeOf d)

theorem atDart_hold (u : Stripes D) : Hold D.edge (atDart u) :=
  fun d => congrArg u (edge_same D d)

theorem arc_through (u : Stripes D) (o : D.Orientation) (d : D.Dart) :
    straight (rays o u d) ↔ ∀ i, atDart u (D.opp (d.1,i)) = atDart u (d.1,i) := by
  rw [straight,rays_zero,rays_two,rays_one,rays_three,arrow_opp,arrow_opp]
  constructor
  · rintro ⟨a,b⟩ i
    have hi : ∀ p q : Turn, q = p ∨ q=p+1 ∨ q=p+2 ∨ q=p+1+2 := by decide
    have e (d : D.Dart) (h : atDart u (D.opp d) = atDart u d) :
        atDart u (D.opp (D.opp d)) = atDart u (D.opp d) := by rw [D.opp_opp,h]
    rcases hi d.2 i with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact e d a
    · exact e (D.rot d) b
  · intro h
    exact ⟨h d.2,h (d.2+1)⟩

end Positive
