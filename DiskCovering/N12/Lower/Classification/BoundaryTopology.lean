module

public import DiskCovering.N12.Lower.Classification.BoundaryIncidence
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree

@[expose] public section

/-! The proper root-deletion components have the full topology required
by `LegalDisk`: actual face adjacency and every actual vertex link are
connected. The link conclusion follows from the already proved free-edge
and Euler identities, rather than from an assumed planar embedding. -/

namespace DiskCovering.N12.Lower.Classification.BoundaryRoot
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

theorem sideFaceGraph_eq_complex (side : Bool) :
    r.sideFaceGraph side=DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph (r.sideFaces side) := by
  ext f g
  constructor
  · intro hfg
    obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := D.face_adj_iff.mp hfg
    let a : Fin (B+I) := ⟨u,D.contains_lt f.val u huf⟩
    let b : Fin (B+I) := ⟨v,D.contains_lt f.val v hvf⟩
    have ha : a ∈ (r.sideFaces side f).image (r.sideCollapse side) := by
      rw [r.sideFaces_collapse_image,D.triangle_mem]
      exact huf
    have hb : b ∈ (r.sideFaces side f).image (r.sideCollapse side) := by
      rw [r.sideFaces_collapse_image,D.triangle_mem]
      exact hvf
    obtain ⟨x,hxf,hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hyf,hyb⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := by
      intro he
      have hab : a=b := hxa.symm.trans ((congrArg (r.sideCollapse side) he).trans hyb)
      exact huv (congrArg Fin.val hab)
    have hxg : x ∈ r.sideFaces side g := by
      rw [r.sideFaces_contains,hxa]
      exact hug
    have hyg : y ∈ r.sideFaces side g := by
      rw [r.sideFaces_contains,hyb]
      exact hvg
    exact ⟨fun he => hne (congrArg Subtype.val he),x,y,hxy,hxf,hxg,hyf,hyg⟩
  · rintro ⟨hne,x,y,hxy,hxf,hxg,hyf,hyg⟩
    apply D.face_adj_of_pair (fun he => hne (Subtype.ext he))
      (u := (r.sideCollapse side x).val) (v := (r.sideCollapse side y).val)
    · intro he
      exact hxy ((r.sideCollapse side).injective (Fin.ext he))
    · exact (r.sideFaces_contains side f x).1 hxf
    · exact (r.sideFaces_contains side g x).1 hxg
    · exact (r.sideFaces_contains side f y).1 hyf
    · exact (r.sideFaces_contains side g y).1 hyg

private theorem triangle_pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    (t : Triangle V) (x y : V) (hxy : x ≠ y) :
    s(x,y) ∈ t.edges ↔ x ∈ t.vertices ∧ y ∈ t.vertices := by
  constructor
  · intro h
    exact ⟨t.edge_endpoint_mem h (by simp),t.edge_endpoint_mem h (by simp)⟩
  · rintro ⟨hx,hy⟩
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,Sym2.eq_swap]

theorem side_edgeFaceGraph_eq_complex (side : Bool) :
    DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (r.sideTriangle side f).edges)=
      DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph (r.sideFaces side) := by
  ext f g
  constructor
  · rintro ⟨hne,e,hef,heg⟩
    obtain ⟨x,y⟩ := e
    have hG := ((r.sideTriangle side f).valid_iff_edges_subset _).1
      (r.sideTriangle_valid side f) s(x,y) hef
    have hxy : x ≠ y := (show (r.sideGraph side).Adj x y from hG).ne
    obtain ⟨hxf,hyf⟩ := (triangle_pair_iff _ x y hxy).1 hef
    obtain ⟨hxg,hyg⟩ := (triangle_pair_iff _ x y hxy).1 heg
    exact ⟨hne,x,y,hxy,hxf,hxg,hyf,hyg⟩
  · rintro ⟨hne,x,y,hxy,hxf,hxg,hyf,hyg⟩
    exact ⟨hne,s(x,y),(triangle_pair_iff _ x y hxy).2 ⟨hxf,hyf⟩,
      (triangle_pair_iff _ x y hxy).2 ⟨hxg,hyg⟩⟩

theorem proper_side_nonempty (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    Nonempty (r.SideFace side) := by
  obtain ⟨v⟩ := (r.sideGraph_connected side).nonempty
  obtain ⟨f,hf⟩ := r.side_all_vertices side hproper v
  exact ⟨f⟩

theorem proper_side_faces_connected (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side) :
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph (r.sideFaces side)).Connected := by
  rw [← r.sideFaceGraph_eq_complex]
  exact r.side_faces_connected side (r.proper_side_nonempty side hproper)

theorem side_linkGraph_eq_active (side : Bool) (v : r.SideVertex side) :
    DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph (r.sideFaces side) v =
      activeLinkGraph (r.sideTriangle side) (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph (r.sideFaces side)) v := by
  ext a b
  constructor
  · rintro ⟨hne,f,hv,ha,hb⟩
    exact ⟨fun he => hne (Subtype.ext he),a.property.1.symm,b.property.1.symm,f,hv,ha,hb⟩
  · rintro ⟨hne,_,_,f,hv,ha,hb⟩
    exact ⟨fun he => hne (congrArg Subtype.val he),f,hv,ha,hb⟩

/-- Euler characteristic one and free-edge elimination rule out a
nontrivial split of any vertex link in either proper child. -/
theorem proper_side_links_connected (side : Bool) (hproper : 3 ≤ r.sideBoundaryCount side)
    (v : r.SideVertex side) : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph (r.sideFaces side) v).Connected := by
  let G := DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph (r.sideFaces side)
  have hvalid : ∀ f, (r.sideTriangle side f).Valid G := by
    intro f
    rw [show G=r.sideGraph side from (r.sideGraph_eq_faces side hproper).symm]
    exact r.sideTriangle_valid side f
  have hvertex : ∀ x, ∃ f, x ∈ (r.sideTriangle side f).vertices :=
    r.side_all_vertices side hproper
  have hedge : ∀ x y, G.Adj x y → ∃ f,
      x ∈ (r.sideTriangle side f).vertices ∧ y ∈ (r.sideTriangle side f).vertices := by
    intro x y hxy
    obtain ⟨_,f,hx,hy⟩ := hxy
    exact ⟨f,hx,hy⟩
  have hfaces : (DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph
      (fun f e => e ∈ (r.sideTriangle side f).edges)).Connected := by
    rw [r.side_edgeFaceGraph_eq_complex]
    exact r.proper_side_faces_connected side hproper
  have heuler : Fintype.card (r.SideVertex side)+Fintype.card (r.SideFace side)=
      Nat.card G.edgeSet+1 := by
    rw [show G=r.sideGraph side from (r.sideGraph_eq_faces side hproper).symm]
    exact r.side_euler side
  have hreach := actual_neighbor_link_connected (r.sideTriangle side) G v hvalid
    hvertex hedge (r.side_faces_free side) hfaces heuler
  have hneighbor : ∃ x, G.Adj v x := by
    obtain ⟨f,hf⟩ := hvertex v
    have ht := hvalid f
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨(r.sideTriangle side f).b,ht.1⟩
    · exact ⟨(r.sideTriangle side f).c,ht.2.1⟩
    · exact ⟨(r.sideTriangle side f).a,ht.2.2⟩
  rw [r.side_linkGraph_eq_active]
  exact activeLinkGraph_connected (r.sideTriangle side) G hvalid v hneighbor hreach

end
end DiskCovering.N12.Lower.Classification.BoundaryRoot
