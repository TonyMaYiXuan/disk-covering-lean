module

public import DiskCovering.Geometry.FiniteComplex.FiniteIncidenceCycle

@[expose] public section

/-! Restriction of a finite two-by-two incidence system to one complete
face component.  The restricted edges are exactly the original edges
incident to that component.  Both faces at such an edge remain in the
component, so its complete cyclic enumeration loses no transition. -/
namespace DiskCovering.FiniteTwoIncidence.System

open SimpleGraph
open scoped Classical
noncomputable section

variable {F E : Type*} [Fintype F] [DecidableEq F]
  [Fintype E] [DecidableEq E] (S : System F E) (root : F)

abbrev ComponentFace := {f : F // S.graph.Reachable root f}
abbrev ComponentEdge := {e : E // ∃ f : S.ComponentFace root, e∈S.incident f.val}

instance (priority := 1100) componentFaceFintype : Fintype (S.ComponentFace root) :=
  @Subtype.fintype F _ (fun _ => Classical.propDecidable _) _

instance (priority := 1100) componentEdgeFintype : Fintype (S.ComponentEdge root) :=
  @Subtype.fintype E _ (fun _ => Classical.propDecidable _) _

theorem component_edge_reachable (e : S.ComponentEdge root) {g : F}
    (hg : e.val∈S.incident g) : S.graph.Reachable root g := by
  obtain ⟨f,hf⟩ := e.property
  by_cases hfg : f.val=g
  · exact hfg ▸ f.property
  · exact f.property.trans (show S.graph.Adj f.val g from ⟨hfg,e.val,hf,hg⟩).reachable

def componentIncident (f : S.ComponentFace root) : Finset (S.ComponentEdge root) :=
  Finset.univ.filter (fun e => e.val∈S.incident f.val)

@[simp] theorem mem_componentIncident (f : S.ComponentFace root)
    (e : S.ComponentEdge root) :
    e∈S.componentIncident root f ↔ e.val∈S.incident f.val := by
  simp only [componentIncident,Finset.mem_filter,Finset.mem_univ,true_and]

theorem component_face_two (f : S.ComponentFace root) :
    (S.componentIncident root f).card=2 := by
  let eqv : {e : S.ComponentEdge root // e∈S.componentIncident root f} ≃
      {e : E // e∈S.incident f.val} := {
    toFun := fun e => ⟨e.val.val,(S.mem_componentIncident root f e.val).mp e.property⟩
    invFun := fun e => ⟨⟨e.val,⟨f,e.property⟩⟩,
      (S.mem_componentIncident root f _).mpr e.property⟩
    left_inv := by intro e; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro e; apply Subtype.ext; rfl }
  have h := Fintype.card_congr eqv
  simp only [Fintype.card_coe] at h
  exact h.trans (S.face_two f.val)

theorem component_edge_two (e : S.ComponentEdge root) :
    (Finset.univ.filter (fun f : S.ComponentFace root =>
      e∈S.componentIncident root f)).card=2 := by
  let A := Finset.univ.filter (fun f : S.ComponentFace root =>
    e∈S.componentIncident root f)
  let B := Finset.univ.filter (fun f : F => e.val∈S.incident f)
  let eqv : ↥A ≃ ↥B := {
    toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (S.mem_componentIncident root f.val e).mp (Finset.mem_filter.mp f.property).2⟩⟩
    invFun := fun f => ⟨⟨f.val,S.component_edge_reachable root e
      (Finset.mem_filter.mp f.property).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (S.mem_componentIncident root _ e).mpr (Finset.mem_filter.mp f.property).2⟩⟩
    left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro f; apply Subtype.ext; rfl }
  have h := Fintype.card_congr eqv
  simp only [Fintype.card_coe] at h
  exact h.trans (S.edge_two e.val)

def componentSystem : System (S.ComponentFace root) (S.ComponentEdge root) where
  incident := S.componentIncident root
  face_two := S.component_face_two root
  edge_two := S.component_edge_two root
  one_shared := by
    intro f g hfg e hef heg d hdf hdg
    apply Subtype.ext
    exact S.one_shared f.val g.val (fun h => hfg (Subtype.ext h)) e.val
      ((S.mem_componentIncident root f e).mp hef)
      ((S.mem_componentIncident root g e).mp heg) d.val
      ((S.mem_componentIncident root f d).mp hdf)
      ((S.mem_componentIncident root g d).mp hdg)

theorem component_adj (f g : S.ComponentFace root) :
    (S.componentSystem root).graph.Adj f g ↔ S.graph.Adj f.val g.val := by
  constructor
  · rintro ⟨hne,e,hef,heg⟩
    exact ⟨fun h => hne (Subtype.ext h),e.val,
      (S.mem_componentIncident root f e).mp hef,
      (S.mem_componentIncident root g e).mp heg⟩
  · rintro ⟨hne,e,hef,heg⟩
    let ee : S.ComponentEdge root := ⟨e,⟨f,hef⟩⟩
    exact ⟨fun h => hne (congrArg Subtype.val h),ee,
      (S.mem_componentIncident root f ee).mpr hef,
      (S.mem_componentIncident root g ee).mpr heg⟩

theorem component_reachable {a b : F} (p : S.graph.Walk a b) :
    ∀ (ha : S.graph.Reachable root a) (hb : S.graph.Reachable root b),
      (S.componentSystem root).graph.Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil => intro ha hb; exact SimpleGraph.Reachable.rfl
  | @cons a c b hac p ih =>
      intro ha hb
      have hc : S.graph.Reachable root c := ha.trans hac.reachable
      exact ((S.component_adj root ⟨a,ha⟩ ⟨c,hc⟩).mpr hac).reachable.trans (ih hc hb)

theorem component_connected : (S.componentSystem root).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root,SimpleGraph.Reachable.rfl⟩,?_⟩
  intro f
  obtain ⟨p⟩ := f.property
  exact S.component_reachable root p SimpleGraph.Reachable.rfl f.property

def componentCycle : FiniteCyclicList.Enumeration (S.componentSystem root).transpose.graph :=
  Classical.choice ((S.componentSystem root).edge_enumeration (S.component_connected root))

def componentFaceEquiv : Fin (S.componentCycle root).length ≃ S.ComponentFace root :=
  (S.componentSystem root).transitionEquiv (S.componentCycle root)

end
end DiskCovering.FiniteTwoIncidence.System
