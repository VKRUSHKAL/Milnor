import Positive.Corners
import Canon.Diagram.Positive
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.Component

/-!
# Arc orientations of planar diagrams

The arcs include components meeting no crossing. Values on those loops
are reversal bits just as on every arc between two crossing points.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Diagram
namespace Positive
variable {D H : PD}

abbrev Stripes (D : PD) := Paint D.Edge
abbrev Color (D : PD) := Paint D.Component

def ringArc (D : PD) (l : Fin D.loops) : D.Edge := Sum.inr l

theorem edge_same (D : PD) (d : D.Dart) : D.edgeOf (D.edge d) = D.edgeOf d :=
  (congrArg Sum.inl (Quotient.sound (s := D.edgeSetoid) (a := d) (Or.inr rfl))).symm

theorem edge_iff (D : PD) (d e : D.Dart) :
    D.edgeOf d = D.edgeOf e ↔ e = d ∨ e = D.edge d :=
  ⟨fun h => Quotient.exact (Sum.inl.inj h),fun h => congrArg Sum.inl (Quotient.sound h)⟩

theorem edge_cases (D : PD) (x : D.Edge) :
    (∃ d, x = D.edgeOf d) ∨ ∃ l, x = ringArc D l := by
  cases x with
  | inl q => exact Or.inl (Quotient.inductionOn q fun d => ⟨d,rfl⟩)
  | inr l => exact Or.inr ⟨l,rfl⟩

theorem edge_ext {α : Type} {u v : D.Edge → α}
    (h : ∀ d, u (D.edgeOf d) = v (D.edgeOf d))
    (k : ∀ l, u (ringArc D l) = v (ringArc D l)) : u = v := by
  funext x
  rcases edge_cases D x with ⟨d,rfl⟩|⟨l,rfl⟩
  · exact h d
  · exact k l

def onEdges {α : Type} (f : D.Dart → α) (h : ∀ d, f (D.edge d) = f d)
    (g : Fin D.loops → α) : D.Edge → α :=
  Sum.elim (Quotient.lift f (by
    intro d d' e
    rcases (D.edgeSetoid_iff _ _).mp e with rfl|rfl
    · rfl
    · exact (h _).symm)) g

@[simp] theorem onEdges_edge {α : Type} (f : D.Dart → α) (h : ∀ d, f (D.edge d) = f d)
    (g : Fin D.loops → α) (d : D.Dart) : onEdges f h g (D.edgeOf d) = f d := rfl

@[simp] theorem onEdges_loop {α : Type} (f : D.Dart → α) (h : ∀ d, f (D.edge d) = f d)
    (g : Fin D.loops → α) (l : Fin D.loops) : onEdges f h g (ringArc D l) = g l := rfl

def owner (D : PD) : D.Edge → D.Component :=
  onEdges D.componentOf D.componentOf_edge D.loopComponent

@[simp] theorem owner_edge (D : PD) (d : D.Dart) :
    owner D (D.edgeOf d) = D.componentOf d := rfl

@[simp] theorem owner_loop (D : PD) (l : Fin D.loops) :
    owner D (ringArc D l) = D.loopComponent l := rfl

theorem component_ext {α : Type} {u v : D.Component → α}
    (h : ∀ d, u (D.componentOf d) = v (D.componentOf d))
    (k : ∀ l, u (D.loopComponent l) = v (D.loopComponent l)) : u = v := by
  funext x
  rcases D.exists_eq_componentOf_or_loopComponent x with ⟨d,rfl⟩|⟨l,rfl⟩
  · exact h d
  · exact k l

def color (a : Color D) : Stripes D := fun x => a (owner D x)

theorem color_inj (D : PD) : Function.Injective (color (D := D)) := by
  intro a b h
  exact component_ext (fun d => congrFun h (D.edgeOf d)) (fun l => congrFun h (ringArc D l))

/-- A reversal extends over the original sheets exactly when opposite
darts carry the same reversal. -/
theorem color_iff (u : Stripes D) :
    (∃ a : Color D, color a = u) ↔ ∀ d, u (D.edgeOf (D.opp d)) = u (D.edgeOf d) := by
  constructor
  · rintro ⟨a,rfl⟩ d
    simp [color,D.componentOf_opp]
  · intro h
    let f := fun d => u (D.edgeOf d)
    let a : Color D := Sum.elim (Quotient.lift f (fun d e hde =>
      D.eq_of_componentOf_eq f (fun d => congrArg u (edge_same D d)) h
        ((D.componentOf_eq_iff_rel _ _).mpr hde))) (fun l => u (ringArc D l))
    exact ⟨a,edge_ext (fun _ => rfl) (fun _ => rfl)⟩

def arrow (o : D.Orientation) (u : Stripes D) (d : D.Dart) : Bit :=
  bit (o.out d) + u (D.edgeOf d)

theorem arrow_edge (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    arrow o u (D.edge d) = arrow o u d + 1 := by
  simp only [arrow,edge_same,o.out_edge,bit_not]
  ac_rfl

theorem arrow_affine (o : D.Orientation) : AffineSigns (arrow o) := by
  intro u v w
  funext d
  simp only [arrow,Pi.add_apply]
  rw [add_add_add_comm (bit _) _ (bit _),bit_twice,zero_add]
  ac_rfl

/-- Rays at a crossing, starting at the indicated dart. -/
def rays (o : D.Orientation) (u : Stripes D) (d : D.Dart) : Rays :=
  fun i => arrow o u (d.1,d.2+i)

def view (o : D.Orientation) (u : Stripes D) (c : D.Crossing) : Rays :=
  fun i => arrow o u (c,i)

theorem view_affine (o : D.Orientation) : AffineSigns (view o) :=
  fun u v w => funext fun c => funext fun i => congrFun (arrow_affine o u v w) (c,i)

theorem rays_affine (o : D.Orientation) (d : D.Dart) :
    AffineSigns (fun u => rays o u d) :=
  fun u v w => funext fun i => congrFun (arrow_affine o u v w) (d.1,d.2+i)

@[simp] theorem rays_base (o : D.Orientation) (u : Stripes D) (c : D.Crossing) :
    rays o u (c,0) = view o u c := by
  funext i
  simp [rays,view]

@[simp] theorem rays_zero (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    rays o u d 0 = arrow o u d := by simp [rays]

theorem rays_one (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    rays o u d 1 = arrow o u (D.rot d) := rfl

theorem rays_two (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    rays o u d 2 = arrow o u (D.opp d) := rfl

theorem rays_three (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    rays o u d 3 = arrow o u (D.opp (D.rot d)) := by
  simp [rays,PD.opp,PD.rot,add_assoc,show (1:Turn) + 2 = 3 by decide]

theorem turn_induction (p : Turn → Prop) (h : p 0) (step : ∀ i, p i → p (i+1)) :
    ∀ i, p i := by
  have hc : ∀ i : Turn, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  intro i
  have h1 : p 1 := step 0 h
  have h2 : p 2 := step 1 h1
  rcases hc i with rfl|rfl|rfl|rfl
  · exact h
  · exact h1
  · exact h2
  · exact step 2 h2

theorem smooths_turn (o s : Bool) (x : Rays) :
    smooths (!o) s (fun i => x (1+i)) ↔ smooths o s x := by
  cases o <;> cases s <;> simp [smooths,joins,show (1:Turn)+1 = 2 by decide,
    show (1:Turn)+2 = 3 by decide,show (1:Turn)+3 = 0 by decide,add_comm (x 3),add_comm (x 1) (x 0),and_comm]

theorem smooths_rays (o : D.Orientation) (u : Stripes D) (d : D.Dart) (s : Bool) :
    smooths (D.isOver d) s (rays o u d) ↔ smooths (D.isOver (d.1,0)) s (view o u d.1) := by
  obtain ⟨c,i⟩ := d
  apply turn_induction (fun j => smooths (D.isOver (c,j)) s (rays o u (c,j)) ↔
      smooths (D.isOver (c,0)) s (view o u c)) _ _ i
  · rw [rays_base]
  · intro j ih
    rw [D.isOver_rot,← ih,← smooths_turn (D.isOver (c,j)) s (rays o u (c,j))]
    rw [show rays o u (c,j+1) = (fun k => rays o u (c,j) (1+k)) by
      funext k; simp [rays,add_assoc]]

theorem loose_rays (o : D.Orientation) (u : Stripes D) (d : D.Dart) :
    loose (rays o u d) = loose (view o u d.1) := by
  apply Bool.eq_iff_iff.mpr
  rw [loose_iff (D.isOver d),loose_iff (D.isOver (d.1,0)),smooths_rays,smooths_rays]

end Positive
