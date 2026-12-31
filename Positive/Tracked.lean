import Positive.EraseMoves
import Positive.TriangleMove
import Canon.Lemmas.Diagram.TrackedChain

/-!
# From the three local pictures to a chain of tracked moves

A common labelling identifies the components of two diagrams. Its
compatibility with all surviving darts is exactly what is needed by
the erasure and triangle arguments.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram Diagram.PD
namespace Positive
namespace Tracked

variable {ι : Type*} {X Y Z : LabelledCode ι}

def Names (X Y : LabelledCode ι) (e : X.code.Component ≃ Y.code.Component) : Prop :=
  ∀ a, Y.label (e a) = X.label a

theorem names (h : Set.range X.label = Set.range Y.label) :
    ∃ e, Names X Y e := by
  have ex (a) : ∃ b, Y.label b = X.label a := by
    change X.label a ∈ Set.range Y.label
    rw [← h]; exact ⟨a,rfl⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      apply X.label_injective
      rw [← hf,← hf,e]
    · intro b
      have hb : Y.label b ∈ Set.range X.label := by rw [h]; exact ⟨b,rfl⟩
      obtain ⟨a,ha⟩ := hb
      exact ⟨a,Y.label_injective ((hf a).trans ha)⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

theorem Names.symm {e : X.code.Component ≃ Y.code.Component} (h : Names X Y e) :
    Names Y X e.symm := fun a => (h (e.symm a)).symm.trans (by simp)

theorem Names.dart {e : X.code.Component ≃ Y.code.Component} (h : Names X Y e)
    {d : X.code.Dart} {k : Y.code.Dart} (hdk : Y.track k = X.track d) :
    e (X.code.componentOf d) = Y.code.componentOf k :=
  Y.label_injective ((h _).trans (congrArg Prod.snd hdk.symm))

theorem erase {e : X.code.Component ≃ Y.code.Component} (h : Names X Y e)
    {cs : List Y.code.Crossing} (hc : cs.Nodup)
    (he : ErasesCarryingTo Y.code cs X.code Y.track X.track) :
    ∃ E : Erasure X.orient Y.orient, E.comp = e ∧ E.removed = cs := by
  obtain ⟨f,r,a,b⟩ := he
  exact ⟨⟨cs,hc,f,r,a,e,fun c i => congrArg Prod.fst (b c i),
    fun c i => h.dart (b c i)⟩,rfl,rfl⟩

theorem iso {e : X.code.Component ≃ Y.code.Component} (h : Names X Y e)
    (hi : IsoTracking X Y) : Both X.orient Y.orient e := by
  have he : ErasesCarryingTo Y.code [] X.code Y.track X.track := by
    obtain ⟨hl,a,r,hedge,hover,ht⟩ := hi
    refine ⟨a,r,⟨?_,a.injective,?_,?_,hover⟩,ht⟩
    · simp [closedStrands,hl]
    · intro c
      obtain ⟨i,rfl⟩ := a.surjective c
      simp
    · intro c i
      rw [straightened]
      exact hedge c i
  obtain ⟨E,ee,ec⟩ := erase h List.nodup_nil he
  rw [← ee]
  exact E.iso ec

theorem triple {e : X.code.Component ≃ Y.code.Component} (hn : Names X Y e)
    {a b c : X.code.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (ha : X.code.edge (X.code.rot a) = b) (hb : X.code.edge (X.code.rot b) = c)
    (hc : X.code.edge (X.code.rot c) = a) (hoa : X.code.isOver a = true)
    (hoc : X.code.isOver c = false)
    (h : IsoCarryingTo (X.code.flipTriangle a b c) Y.code X.track Y.track) :
    Both X.orient Y.orient e := by
  let R : Region X.code Triple.next :=
    ⟨Triple.tri a b c,by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hab he).elim
      · exact (hac he).elim
      · exact (hab he.symm).elim
      · rfl
      · exact (hbc he).elim
      · exact (hac he.symm).elim
      · exact (hbc he.symm).elim
      · rfl,
     by
      intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc⟩
  obtain ⟨_,f,r,he,ho,ht⟩ := h
  let P : Passages X.orient Y.orient :=
    ⟨f,r,e,fun d => congrArg Prod.fst (ht d.1 d.2),fun d => ho d.1 d.2,
      fun d => hn.dart (ht d.1 d.2)⟩
  have hr : Triple.Realized R P := by
    intro d
    have hh := he d.1 d.2
    rw [PD.flipTriangle_edge hab hbc hac ha hb hc] at hh
    exact hh
  have over : R.over = Triple.over (X.code.isOver b) := by
    funext i
    fin_cases i
    · exact hoa
    · rfl
    · exact hoc
  exact Triple.both R P hr _ over

theorem move {e : X.code.Component ≃ Y.code.Component} (h : Names X Y e)
    {τ} (hm : IsTrackedMove τ X Y) : Both X.orient Y.orient e := by
  rcases τ with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩
  · obtain ⟨d,hd,_,_,he⟩ := hm
    obtain ⟨E,ee,ec⟩ := erase h (by simp) he
    rw [← ee]
    exact E.curl d hd ec
  · obtain ⟨a,b,hab,ha,hb,hoa,hob,_,_,he⟩ := hm
    obtain ⟨E,ee,ec⟩ := erase h (by simp [hab]) he
    rw [← ee]
    exact E.bigon a b hab ha hb hoa hob ec
  · obtain ⟨a,b,c,hab,hbc,hac,ha,hb,hc,hoa,hoc,_,_,_,hi⟩ := hm
    exact triple h hab hbc hac ha hb hc hoa hoc hi

def Related (X Y : LabelledCode ι) : Prop :=
  ∃ e : X.code.Component ≃ Y.code.Component, Names X Y e ∧ Both X.orient Y.orient e

theorem step (h : IsTrackedStep X Y) : Related X Y := by
  obtain ⟨_,_,hr,h⟩ := h
  obtain ⟨e,he⟩ := names hr
  refine ⟨e,he,?_⟩
  rcases h with h|⟨_,h|h⟩
  · exact iso he h
  · exact move he h
  · exact (move he.symm h).symm

theorem chain (h : TrackedChain X Y) : Related X Y := by
  induction h with
  | refl => exact ⟨Equiv.refl _,fun _ => rfl,Both.refl _⟩
  | tail _ hm ih =>
    obtain ⟨e,he,a⟩ := ih
    obtain ⟨d,hd,b⟩ := step hm
    exact ⟨e.trans d,fun i => (hd _).trans (he i),a.trans b⟩

end Tracked
end Positive
