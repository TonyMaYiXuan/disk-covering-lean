module

public import DiskCovering.N12.Lower.Classification.BoundaryTopology
public import DiskCovering.N12.Lower.Classification.BoundaryRelabel
public import DiskCovering.N12.Lower.Classification.BoundaryEmpty
public import DiskCovering.N12.Lower.Classification.ComplexEuler
public import DiskCovering.N12.Lower.Classification.Cardinality

@[expose] public section

/-! The actual two children in boundary root-face deletion.  A proper
component is enumerated as a full `LegalDisk`; a two-boundary component is
the proved empty-edge sentinel. No topology conclusion is an input field. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

private def edgeEquivOfRel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ W) (h : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) : G.edgeSet ≃ H.edgeSet where
  toFun d := ⟨Sym2.map e d.val,by
    rcases d with ⟨d,hd⟩
    obtain ⟨u,v⟩ := d
    exact (SimpleGraph.mem_edgeSet H).mpr
      ((h u v).1 ((SimpleGraph.mem_edgeSet G).mp hd))⟩
  invFun d := ⟨Sym2.map e.symm d.val,by
    rcases d with ⟨d,hd⟩
    obtain ⟨u,v⟩ := d
    apply (SimpleGraph.mem_edgeSet G).mpr
    apply (h (e.symm u) (e.symm v)).2
    simpa only [Equiv.apply_symm_apply] using (SimpleGraph.mem_edgeSet H).mp hd⟩
  left_inv d := by
    apply Subtype.ext
    rcases d with ⟨d,hd⟩
    obtain ⟨u,v⟩ := d
    simp
  right_inv d := by
    apply Subtype.ext
    rcases d with ⟨d,hd⟩
    obtain ⟨u,v⟩ := d
    simp

namespace BoundaryRoot
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def childFaceSets (side : Bool) : r.SideFace side →
    Finset (Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) :=
  DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mappedFaces (r.sideLabelEquiv side).symm.toEmbedding (r.sideFaces side)

theorem childFaceSets_card (side : Bool) (f : r.SideFace side) :
    (r.childFaceSets side f).card=3 := by
  rw [childFaceSets,DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_card]
  exact r.sideFaces_card side f

theorem childFaceSets_injective (side : Bool) : Function.Injective (r.childFaceSets side) :=
  DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_injective _ _ (r.sideFaces_injective side)

theorem childFaceSets_mem (side : Bool) (f : r.SideFace side)
    (x : Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) :
    x ∈ r.childFaceSets side f ↔ r.sideLabelEquiv side x ∈ r.sideFaces side f := by
  have h := DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_mem_apply (r.sideLabelEquiv side).symm.toEmbedding
    (r.sideFaces side) f (r.sideLabelEquiv side x)
  simpa only [childFaceSets,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using h

theorem childFaceSets_all (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    ∀ x, DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.Occurs (r.childFaceSets side) x := by
  intro x
  obtain ⟨f,hf⟩ := r.side_all_vertices side hproper (r.sideLabelEquiv side x)
  exact ⟨f,(r.childFaceSets_mem side f x).2 hf⟩

theorem child_pairCount (side : Bool)
    (x y : Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.childFaceSets side) x y =
      DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.sideFaces side)
        (r.sideLabelEquiv side x) (r.sideLabelEquiv side y) := by
  simpa only [childFaceSets,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_pairCount (r.sideLabelEquiv side).symm.toEmbedding
      (r.sideFaces side) (r.sideLabelEquiv side x) (r.sideLabelEquiv side y)

theorem child_siteAdj (side : Bool)
    (x y : Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj (r.childFaceSets side) x y ↔
      DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj (r.sideFaces side)
        (r.sideLabelEquiv side x) (r.sideLabelEquiv side y) := by
  simpa only [childFaceSets,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_siteAdj (r.sideLabelEquiv side).symm.toEmbedding
      (r.sideFaces side) (r.sideLabelEquiv side x) (r.sideLabelEquiv side y)

theorem child_pair_incidence (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (x y : Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) (hxy : x ≠ y) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.pairCount (r.childFaceSets side) x y =
      if boundaryPair (r.sideBoundaryCount side) x.val y.val then 1
      else if DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SiteAdj (r.childFaceSets side) x y then 2 else 0 := by
  rw [r.child_pairCount,r.side_pair_incidence side hproper _ _
    ((r.sideLabelEquiv side).injective.ne hxy)]
  simp only [← r.side_boundary_transport side hproper x y hxy,r.child_siteAdj]

theorem child_faces_connected (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph (r.childFaceSets side)).Connected :=
  DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_faces_connected _ _ (r.proper_side_faces_connected side hproper)

theorem child_links_connected (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (x : Fin (r.sideBoundaryCount side+r.sideInteriorCount side)) :
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph (r.childFaceSets side) x).Connected := by
  have h := DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_link_connected (r.sideLabelEquiv side).symm.toEmbedding
    (r.sideFaces side) (r.sideLabelEquiv side x)
      (r.proper_side_links_connected side hproper (r.sideLabelEquiv side x))
  have hx : (r.sideLabelEquiv side).symm.toEmbedding ((r.sideLabelEquiv side) x) = x :=
    (r.sideLabelEquiv side).symm_apply_apply x
  rw [hx] at h
  simpa only [childFaceSets] using h

theorem child_edge_euler (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    (r.sideBoundaryCount side+r.sideInteriorCount side)+Fintype.card (r.SideFace side) =
      Nat.card (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph (r.childFaceSets side)).edgeSet+1 := by
  let G := DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph (r.sideFaces side)
  let H := DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph (r.childFaceSets side)
  have hrel (u v : r.SideVertex side) : G.Adj u v ↔
      H.Adj ((r.sideLabelEquiv side).symm u) ((r.sideLabelEquiv side).symm v) := by
    exact (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.mapped_siteAdj (r.sideLabelEquiv side).symm.toEmbedding
      (r.sideFaces side) u v).symm
  have hc := Nat.card_congr (edgeEquivOfRel G H (r.sideLabelEquiv side).symm hrel)
  have he := r.side_euler side
  rw [r.side_vertices_card,r.sideGraph_eq_faces side hproper] at he
  rw [hc] at he
  exact he

def childRows (side : Bool) : List Face :=
  DiskCovering.N12.Lower.Classification.ComplexTable.rows (r.childFaceSets side) (r.childFaceSets_card side)

/-- A proper side is a complete legal child disk with its exact original
interior labels and its full face list. -/
theorem child_legal (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    LegalDisk (r.sideBoundaryCount side) (r.sideInteriorCount side) (r.childRows side) := by
  apply DiskCovering.N12.Lower.Classification.ComplexTable.legal (r.childFaceSets side) (r.childFaceSets_card side) hproper
    (r.childFaceSets_injective side) (r.childFaceSets_all side hproper)
    (r.child_pair_incidence side hproper) (r.child_faces_connected side hproper)
    (r.child_links_connected side hproper)
  exact DiskCovering.N12.Lower.Classification.ComplexEuler.face_euler (r.childFaceSets side) (r.childFaceSets_card side) hproper
    (r.child_pair_incidence side hproper) (r.child_edge_euler side hproper)

theorem sideBoundary_ge_two (side : Bool) : 2 ≤ r.sideBoundaryCount side := by
  have hk := r.boundary
  have hB := D.boundary_ge_three
  cases side <;> dsimp [sideBoundaryCount] <;> omega

theorem side_empty (side : Bool) (hsmall : ¬ 3 ≤ r.sideBoundaryCount side) :
    r.sideBoundaryCount side=2 ∧ r.sideInteriorCount side=0 ∧ r.facePartition side=∅ := by
  have htwo : r.sideBoundaryCount side=2 := by have h := r.sideBoundary_ge_two side; omega
  refine ⟨htwo,?_⟩
  cases side
  · have hk : r.vertex.val=1 := by change r.vertex.val+1=2 at htwo; omega
    have he := r.left_empty hk
    exact ⟨by simp [sideInteriorCount,he.2],he.1⟩
  · have hk : r.vertex.val=B-2 := by
      have hb := r.boundary
      change B-r.vertex.val=2 at htwo
      omega
    exact ⟨r.right_empty_card hk,(r.right_empty hk).1⟩

theorem childRows_empty (side : Bool) (hsmall : ¬ 3 ≤ r.sideBoundaryCount side) :
    r.childRows side=[] := by
  have he := (r.side_empty side hsmall).2.2
  have hc : Fintype.card (r.SideFace side)=0 := by
    rw [Fintype.card_coe,he]
    simp
  apply List.length_eq_zero_iff.mp
  rw [childRows,DiskCovering.N12.Lower.Classification.ComplexTable.rows_length,hc]

def emptyChildState (side : Bool) (h : ¬3 ≤ r.sideBoundaryCount side) :
    CountedState (r.sideBoundaryCount side) (r.sideInteriorCount side) :=
  Sum.inl ⟨⟨(r.side_empty side h).1,(r.side_empty side h).2.1⟩⟩

def childState (side : Bool) : CountedState (r.sideBoundaryCount side) (r.sideInteriorCount side) :=
  if h : 3 ≤ r.sideBoundaryCount side then DiskCovering.N12.Lower.Classification.CountedState.ofLegal (r.child_legal side h)
  else r.emptyChildState side h

theorem childState_faces_perm (side : Bool) : (r.childState side).faces.Perm (r.childRows side) := by
  by_cases h : 3 ≤ r.sideBoundaryCount side
  · rw [childState,dite_eq_left h]
    exact DiskCovering.N12.Lower.Classification.CountedState.ofLegal_faces_perm (r.child_legal side h)
  · rw [childState,dite_eq_right h,r.childRows_empty side h]
    exact List.Perm.refl []

end BoundaryRoot
end
end DiskCovering.N12.Lower.Classification
