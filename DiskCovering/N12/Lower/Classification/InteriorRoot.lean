module

public import DiskCovering.N12.Lower.Classification.RootFace
public import DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree

@[expose] public section

/-!
# Local connectivity in the interior root-face deletion

This module derives the link degrees from the literal `LegalDisk` face
incidences.  For a root face `(0,B-1,v)` whose third vertex is interior,
the link at `v` remains connected after deleting the opposite edge, and
the links at the two root endpoints remain connected after deleting their
degree-one endpoint.  These are conclusions from `LegalDisk`, not extra
deletion hypotheses.
-/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Geometry.FiniteGraphDeletion

open scoped Classical

noncomputable section

private theorem face_eq_of_sorted_vertices {f g : DiskCovering.N12.Lower.Energy.Metric.Face}
    (hf : f.a < f.b ∧ f.b < f.c) (hg : g.a < g.b ∧ g.b < g.c)
    (heq : faceVertices f = faceVertices g) : f = g := by
  have hfa : f.a ∈ faceVertices g := by rw [← heq]; simp [faceVertices]
  have hfb : f.b ∈ faceVertices g := by rw [← heq]; simp [faceVertices]
  have hfc : f.c ∈ faceVertices g := by rw [← heq]; simp [faceVertices]
  have hga : g.a ∈ faceVertices f := by rw [heq]; simp [faceVertices]
  have hgb : g.b ∈ faceVertices f := by rw [heq]; simp [faceVertices]
  have hgc : g.c ∈ faceVertices f := by rw [heq]; simp [faceVertices]
  simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at hfa hfb hfc hga hgb hgc
  have ha : f.a = g.a := by omega
  have hb : f.b = g.b := by omega
  have hc : f.c = g.c := by omega
  cases f
  cases g
  simp only [DiskCovering.N12.Lower.Energy.Metric.Face.mk.injEq]
  exact ⟨ha,hb,hc⟩

namespace LegalDisk
open DiskCovering.Geometry.Basic (length)

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} (h : LegalDisk B I fs)
include h

def triangle (k : Fin fs.length) : Triangle (Fin (B+I)) :=
  let hk := h.sorted_faces (fs.get k) (List.get_mem fs k)
  ⟨⟨(fs.get k).a, hk.1.trans (hk.2.1.trans hk.2.2)⟩,
    ⟨(fs.get k).b,hk.2.1.trans hk.2.2⟩,⟨(fs.get k).c,hk.2.2⟩⟩

theorem triangle_mem (k : Fin fs.length) (v : Fin (B+I)) :
    v ∈ (h.triangle k).vertices ↔ containsVertex fs k v.val := by
  simp [triangle,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,containsVertex,faceVertices,Fin.ext_iff]

theorem triangle_valid (k : Fin fs.length) : (h.triangle k).Valid (siteGraph (B+I) fs) := by
  have hk := h.sorted_faces (fs.get k) (List.get_mem fs k)
  have hab : (h.triangle k).a ≠ (h.triangle k).b := by
    intro heq
    have hv := congrArg Fin.val heq
    change (fs.get k).a = (fs.get k).b at hv
    omega
  have hbc : (h.triangle k).b ≠ (h.triangle k).c := by
    intro heq
    have hv := congrArg Fin.val heq
    change (fs.get k).b = (fs.get k).c at hv
    omega
  have hca : (h.triangle k).c ≠ (h.triangle k).a := by
    intro heq
    have hv := congrArg Fin.val heq
    change (fs.get k).c = (fs.get k).a at hv
    omega
  exact ⟨⟨hab,k,by simp [containsVertex,faceVertices,triangle],
      by simp [containsVertex,faceVertices,triangle]⟩,
    ⟨hbc,k,by simp [containsVertex,faceVertices,triangle],
      by simp [containsVertex,faceVertices,triangle]⟩,
    ⟨hca,k,by simp [containsVertex,faceVertices,triangle],
      by simp [containsVertex,faceVertices,triangle]⟩⟩

theorem triangle_unique (j k : Fin fs.length)
    (heq : (h.triangle j).vertices = (h.triangle k).vertices) : j = k := by
  have hsame : faceVertices (fs.get j) = faceVertices (fs.get k) := by
    ext v
    by_cases hv : v < B+I
    · have hmem := Finset.ext_iff.mp heq (⟨v,hv⟩ : Fin (B+I))
      simpa only [h.triangle_mem,containsVertex] using hmem
    · have hmem_bound (i : Fin fs.length) (hi : v ∈ faceVertices (fs.get i)) :
          v < B+I := by
        have hi' := h.sorted_faces (fs.get i) (List.get_mem fs i)
        simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton] at hi
        omega
      have hj : v ∉ faceVertices (fs.get j) := fun hj => hv (hmem_bound j hj)
      have hk : v ∉ faceVertices (fs.get k) := fun hk => hv (hmem_bound k hk)
      simp only [hj,hk]
  have hsj := h.sorted_faces (fs.get j) (List.get_mem fs j)
  have hsk := h.sorted_faces (fs.get k) (List.get_mem fs k)
  have hrow := face_eq_of_sorted_vertices ⟨hsj.1,hsj.2.1⟩ ⟨hsk.1,hsk.2.1⟩ hsame
  exact (List.nodup_iff_injective_get.mp h.nodup) hrow

theorem face_vertices_card (k : Fin fs.length) :
    (faceVertices (fs.get k)).card = 3 := h.faceVertices_card (List.get_mem fs k)

theorem face_vertices_injective : Function.Injective (fun k : Fin fs.length =>
    faceVertices (fs.get k)) := by
  intro j k heq
  have hj := h.sorted_faces (fs.get j) (List.get_mem fs j)
  have hk := h.sorted_faces (fs.get k) (List.get_mem fs k)
  exact (List.nodup_iff_injective_get.mp h.nodup)
    (face_eq_of_sorted_vertices ⟨hj.1,hj.2.1⟩ ⟨hk.1,hk.2.1⟩ heq)

theorem contains_lt (k : Fin fs.length) (v : ℕ)
    (hv : containsVertex fs k v) : v < B+I := by
  have hk := h.sorted_faces (fs.get k) (List.get_mem fs k)
  simp only [containsVertex,faceVertices,Finset.mem_insert,Finset.mem_singleton] at hv
  omega

theorem face_adj_of_pair {j k : Fin fs.length} (hjk : j ≠ k)
    {u v : ℕ} (huv : u ≠ v)
    (huj : containsVertex fs j u) (huk : containsVertex fs k u)
    (hvj : containsVertex fs j v) (hvk : containsVertex fs k v) :
    (faceGraph fs).Adj j k := by
  refine ⟨hjk,?_⟩
  have hlo : 1 < (faceVertices (fs.get j) ∩ faceVertices (fs.get k)).card :=
    Finset.one_lt_card.mpr ⟨u,Finset.mem_inter.mpr ⟨huj,huk⟩,
      v,Finset.mem_inter.mpr ⟨hvj,hvk⟩,huv⟩
  have hup : (faceVertices (fs.get j) ∩ faceVertices (fs.get k)).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (h.face_vertices_card j).le
  have hnot : (faceVertices (fs.get j) ∩ faceVertices (fs.get k)).card ≠ 3 := by
    intro heq
    have hj' : faceVertices (fs.get j) ∩ faceVertices (fs.get k) =
        faceVertices (fs.get j) := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [h.face_vertices_card,heq])
    have hk' : faceVertices (fs.get j) ∩ faceVertices (fs.get k) =
        faceVertices (fs.get k) := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [h.face_vertices_card,heq])
    exact hjk (h.face_vertices_injective (hj'.symm.trans hk'))
  omega

theorem face_adj_iff {j k : Fin fs.length} : (faceGraph fs).Adj j k ↔
    j ≠ k ∧ ∃ u v : ℕ, u ≠ v ∧ containsVertex fs j u ∧
      containsVertex fs k u ∧ containsVertex fs j v ∧ containsVertex fs k v := by
  constructor
  · intro hjk
    have hlo : 1 < (faceVertices (fs.get j) ∩ faceVertices (fs.get k)).card := by
      rw [hjk.2]; decide
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hlo
    exact ⟨hjk.1,u,v,huv,(Finset.mem_inter.mp hu).1,(Finset.mem_inter.mp hu).2,
      (Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2⟩
  · rintro ⟨hjk,u,v,huv,huj,huk,hvj,hvk⟩
    exact h.face_adj_of_pair hjk huv huj huk hvj hvk

theorem face_set_eq_of_three {k : Fin fs.length} {u v w : ℕ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : containsVertex fs k u) (hv : containsVertex fs k v)
    (hw : containsVertex fs k w) : faceVertices (fs.get k) = {u,v,w} := by
  have hs : ({u,v,w} : Finset ℕ) ⊆ faceVertices (fs.get k) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply (Finset.eq_of_subset_of_card_le hs ?_).symm
  rw [h.face_vertices_card]
  simp [huv,huw,hvw]

theorem linkGraph_eq_active (v : Fin (B+I)) :
    linkGraph (B+I) fs v = activeLinkGraph h.triangle (siteGraph (B+I) fs) v := by
  ext a b
  change (a ≠ b ∧ ∃ k, containsVertex fs k v.val ∧
      containsVertex fs k a.val.val ∧ containsVertex fs k b.val.val) ↔
    (a.val ≠ b.val ∧ a.val ≠ v ∧ b.val ≠ v ∧ ∃ k,
      v ∈ (h.triangle k).vertices ∧ a.val ∈ (h.triangle k).vertices ∧
      b.val ∈ (h.triangle k).vertices)
  simp only [h.triangle_mem]
  constructor
  · rintro ⟨hne,k,hv,ha,hb⟩
    exact ⟨fun heq => hne (Subtype.ext heq),a.property.1.symm,b.property.1.symm,
      k,hv,ha,hb⟩
  · rintro ⟨hne,_,_,k,hv,ha,hb⟩
    exact ⟨fun heq => hne (congrArg Subtype.val heq),k,hv,ha,hb⟩

/-- Link degrees are the actual face-incidence counts, with no missing
neighbors or triangle multiplicities. -/
theorem link_degree (v : Fin (B+I))
    (a : {u : Fin (B+I) // siteAdj (B+I) fs v u}) :
    (linkGraph (B+I) fs v).degree a = pairFaceCount fs v.val a.val.val := by
  let e : linkGraph (B+I) fs v ≃g
      activeLinkGraph h.triangle (siteGraph (B+I) fs) v :=
    { Equiv.refl _ with
      map_rel_iff' := by
        intro x y
        change (activeLinkGraph h.triangle (siteGraph (B+I) fs) v).Adj x y ↔
          (linkGraph (B+I) fs v).Adj x y
        rw [h.linkGraph_eq_active] }
  have hd := e.degree_eq a
  change (activeLinkGraph h.triangle (siteGraph (B+I) fs) v).degree a =
    (linkGraph (B+I) fs v).degree a at hd
  calc
    _ = (activeLinkGraph h.triangle (siteGraph (B+I) fs) v).degree a := hd.symm
    _ = (triangleLinkGraph h.triangle v).degree a.val :=
      activeLinkGraph_degree h.triangle (siteGraph (B+I) fs) h.triangle_valid v a
    _ = (Finset.univ.filter (fun k => v ∈ (h.triangle k).vertices ∧
        a.val ∈ (h.triangle k).vertices)).card :=
      triangleLink_degree h.triangle (siteGraph (B+I) fs) v a.val a.property.1
        h.triangle_valid h.triangle_unique
    _ = _ := by simp only [pairFaceCount,h.triangle_mem]

theorem interior_link_degree_two (v : Fin (B+I)) (hv : B ≤ v.val)
    (a : {u : Fin (B+I) // siteAdj (B+I) fs v u}) :
    (linkGraph (B+I) fs v).degree a = 2 := by
  rw [h.link_degree,h.pair_incidence v a.val a.property.1]
  have hb : ¬ boundaryPair B v.val a.val.val := by
    intro hb
    exact (not_lt_of_ge hv) hb.1
  simp only [hb,a.property,ite_false,ite_true]

def rootLeft : Fin (B+I) := ⟨0,by have hB := h.boundary_ge_three; omega⟩
def rootRight : Fin (B+I) := ⟨B-1,by have hB := h.boundary_ge_three; omega⟩

theorem root_endpoints_ne : h.rootLeft ≠ h.rootRight := by
  intro heq
  have hv := congrArg Fin.val heq
  change 0 = B-1 at hv
  have hB := h.boundary_ge_three
  omega

theorem root_boundary_pair : boundaryPair B h.rootLeft.val h.rootRight.val := by
  have hB := h.boundary_ge_three
  refine ⟨by dsimp [rootLeft]; omega,by dsimp [rootRight]; omega,Or.inr ?_⟩
  change (B-1+1)%B = 0
  rw [show B-1+1 = B by omega,Nat.mod_self]

theorem root_boundary_pair_rev : boundaryPair B h.rootRight.val h.rootLeft.val := by
  obtain ⟨hl,hr,hp⟩ := h.root_boundary_pair
  exact ⟨hr,hl,Or.comm.mp hp⟩

end LegalDisk

/-- A concrete root face with an interior third site.  The fields describe
the input face, rather than assuming any property of the deletion result. -/
structure InteriorRoot {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} (h : LegalDisk B I fs) where
  vertex : Fin (B+I)
  interior : B ≤ vertex.val
  face : Fin fs.length
  face_eq : fs.get face = ⟨0,B-1,vertex.val⟩

namespace InteriorRoot

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

theorem vertex_ne_left : r.vertex ≠ h.rootLeft := by
  intro heq
  have hv := congrArg Fin.val heq
  have hB := h.boundary_ge_three
  have hi := r.interior
  change r.vertex.val = 0 at hv
  omega

theorem vertex_ne_right : r.vertex ≠ h.rootRight := by
  intro heq
  have hv := congrArg Fin.val heq
  have hB := h.boundary_ge_three
  have hi := r.interior
  change r.vertex.val = B-1 at hv
  omega

theorem root_contains_vertex : containsVertex fs r.face r.vertex.val := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices]

theorem root_contains_left : containsVertex fs r.face h.rootLeft.val := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices,DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft]

theorem root_contains_right : containsVertex fs r.face h.rootRight.val := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices,DiskCovering.N12.Lower.Classification.LegalDisk.rootRight]

def leftAtVertex : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u} :=
  ⟨h.rootLeft,r.vertex_ne_left,r.face,r.root_contains_vertex,r.root_contains_left⟩

def rightAtVertex : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u} :=
  ⟨h.rootRight,r.vertex_ne_right,r.face,r.root_contains_vertex,r.root_contains_right⟩

theorem opposite_link_edge :
    (linkGraph (B+I) fs r.vertex).Adj r.leftAtVertex r.rightAtVertex := by
  refine ⟨fun heq => h.root_endpoints_ne (congrArg Subtype.val heq),r.face,
    r.root_contains_vertex,r.root_contains_left,r.root_contains_right⟩

/-- At the newly exposed boundary vertex, the original complete link
becomes one connected path after removal of the root-face edge. -/
theorem interior_link_delete_connected :
    ((linkGraph (B+I) fs r.vertex).deleteEdges
      {s(r.leftAtVertex,r.rightAtVertex)}).Connected :=
  delete_edge_two_regular_connected (linkGraph (B+I) fs r.vertex)
    (h.links_connected r.vertex) (h.interior_link_degree_two r.vertex r.interior)
    r.leftAtVertex r.rightAtVertex r.opposite_link_edge

def rightAtLeft : {u : Fin (B+I) // siteAdj (B+I) fs h.rootLeft u} :=
  ⟨h.rootRight,h.root_endpoints_ne,r.face,r.root_contains_left,r.root_contains_right⟩

def vertexAtLeft : {u : Fin (B+I) // siteAdj (B+I) fs h.rootLeft u} :=
  ⟨r.vertex,r.vertex_ne_left.symm,r.face,r.root_contains_left,r.root_contains_vertex⟩

theorem rightAtLeft_degree_one :
    (linkGraph (B+I) fs h.rootLeft).degree r.rightAtLeft = 1 := by
  rw [h.link_degree]
  change pairFaceCount fs h.rootLeft.val h.rootRight.val = 1
  rw [h.pair_incidence h.rootLeft h.rootRight h.root_endpoints_ne]
  simp only [h.root_boundary_pair,ite_true]

theorem left_link_root_edge :
    (linkGraph (B+I) fs h.rootLeft).Adj r.rightAtLeft r.vertexAtLeft := by
  refine ⟨fun heq => r.vertex_ne_right (congrArg Subtype.val heq).symm,
    r.face,r.root_contains_left,r.root_contains_right,r.root_contains_vertex⟩

theorem left_link_delete_connected :
    ((linkGraph (B+I) fs h.rootLeft).induce
      {x | x ≠ r.rightAtLeft}).Connected :=
  delete_leaf_connected (linkGraph (B+I) fs h.rootLeft) (h.links_connected h.rootLeft)
    r.rightAtLeft r.vertexAtLeft r.rightAtLeft_degree_one r.left_link_root_edge

def leftAtRight : {u : Fin (B+I) // siteAdj (B+I) fs h.rootRight u} :=
  ⟨h.rootLeft,h.root_endpoints_ne.symm,r.face,r.root_contains_right,r.root_contains_left⟩

def vertexAtRight : {u : Fin (B+I) // siteAdj (B+I) fs h.rootRight u} :=
  ⟨r.vertex,r.vertex_ne_right.symm,r.face,r.root_contains_right,r.root_contains_vertex⟩

theorem leftAtRight_degree_one :
    (linkGraph (B+I) fs h.rootRight).degree r.leftAtRight = 1 := by
  rw [h.link_degree]
  change pairFaceCount fs h.rootRight.val h.rootLeft.val = 1
  rw [h.pair_incidence h.rootRight h.rootLeft h.root_endpoints_ne.symm]
  simp only [h.root_boundary_pair_rev,ite_true]

theorem right_link_root_edge :
    (linkGraph (B+I) fs h.rootRight).Adj r.leftAtRight r.vertexAtRight := by
  refine ⟨fun heq => r.vertex_ne_left (congrArg Subtype.val heq).symm,
    r.face,r.root_contains_right,r.root_contains_left,r.root_contains_vertex⟩

theorem right_link_delete_connected :
    ((linkGraph (B+I) fs h.rootRight).induce
      {x | x ≠ r.leftAtRight}).Connected :=
  delete_leaf_connected (linkGraph (B+I) fs h.rootRight) (h.links_connected h.rootRight)
    r.leftAtRight r.vertexAtRight r.leftAtRight_degree_one r.right_link_root_edge

end InteriorRoot


end
end DiskCovering.N12.Lower.Classification
