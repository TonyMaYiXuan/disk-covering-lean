module

public import DiskCovering.N27.Lower.Classification.FilledLinks

@[expose] public section

/-!
The original central block has connected triangular links at all its
vertices.  The deletion paths remain paths in the ambient nonowner graph;
their actual face fillings turn them into block links, using the already
proved two-neighbor closure only after the fill has excluded owners.
-/

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi ActualFaceGeometry FiniteLinkEuler CentralRootBlock
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def blockLink (v : Fin C.siteCount) : SimpleGraph (Fin C.siteCount) :=
  triangleLinkGraph (fun f : ↥C.blockFaces => f.val.linkTriangle) v

/-- The root-block deletion condition is converted into a path of actual
block triangles, with every label unchanged. -/
theorem blockLink_connected_on_block_neighbors
    (v a b : Fin C.siteCount) (hv : v ∈ C.block) (ha : a ∈ C.block) (hb : b ∈ C.block)
    (hva : (actualLinkSkeleton C.centers).Adj v a)
    (hvb : (actualLinkSkeleton C.centers).Adj v b) : (C.blockLink v).Reachable a b := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  let vi : InteriorVertex C.centers := ⟨v,C.block_subset_nonowners hv⟩
  let ai : InteriorVertex C.centers := ⟨a,C.block_subset_nonowners ha⟩
  let bi : InteriorVertex C.centers := ⟨b,C.block_subset_nonowners hb⟩
  have hvi : vi ≠ ai := fun he => hva.1 (congrArg Subtype.val he)
  have hvb' : vi ≠ bi := fun he => hvb.1 (congrArg Subtype.val he)
  have havoid := C.block_pair_avoids ai bi vi ha hb hvi hvb'
  obtain ⟨F,hlocal⟩ := C.filling_of_avoidingPath vi ai bi hva hvb havoid.2.2
  have hreach := F.link_reachable_of_local_boundary v a b hva hvb hab hlocal
  have hpath := (SimpleGraph.reachable_iff_reflTransGen a b).mp hreach
  have lift : ∀ {x : Fin C.siteCount}, Relation.ReflTransGen (F.link v).Adj a x →
      x ∈ C.block ∧ Relation.ReflTransGen (C.blockLink v).Adj a x := by
    intro x hx
    induction hx with
    | refl => exact ⟨ha,.refl⟩
    | @tail x y hp hxy ih =>
        obtain ⟨hne,hxv,hyv,f,hvf,hxf,hyf⟩ := hxy
        simp only [Face.linkTriangle_vertices] at hvf hxf hyf
        have hyn := F.faces_nonowners f.property hyf
        have hyB := C.block_closed_under_two_neighbors hv ih.1 hxv.symm hyn
          (C.face_adjacency f.val hyf hvf hyv)
          (C.face_adjacency f.val hyf hxf hne.symm)
        have hfB : f.val ∈ C.blockFaces := by
          apply (C.mem_blockFaces f.val).mpr
          rw [f.val.eq_three_members hxv.symm hyv.symm hne hvf hxf hyf]
          intro q hq
          simp only [Finset.mem_insert,Finset.mem_singleton] at hq
          rcases hq with he | he | he
          · exact he.symm ▸ hv
          · exact he.symm ▸ ih.1
          · exact he.symm ▸ hyB
        have hedge : (C.blockLink v).Adj x y := by
          refine ⟨hne,hxv,hyv,⟨f.val,hfB⟩,?_,?_,?_⟩
          · simpa only [Face.linkTriangle_vertices] using hvf
          · simpa only [Face.linkTriangle_vertices] using hxf
          · simpa only [Face.linkTriangle_vertices] using hyf
        exact ⟨hyB,ih.2.tail hedge⟩
  exact (SimpleGraph.reachable_iff_reflTransGen a b).mpr (lift hpath).2

def blockFaceGraph : SimpleGraph ↥C.blockFaces :=
  FiniteLinkGraph.faceGraph (fun f : ↥C.blockFaces => fun e => e ∈ f.val.linkTriangle.edges)

theorem blockFaces_reachable_of_shared_pair (f g : ↥C.blockFaces)
    (v a : Fin C.siteCount) (hva : v ≠ a)
    (hvf : v ∈ f.val.val) (haf : a ∈ f.val.val)
    (hvg : v ∈ g.val.val) (hag : a ∈ g.val.val) :
    C.blockFaceGraph.Reachable f g := by
  by_cases hfg : f = g
  · subst g
    exact SimpleGraph.Reachable.rfl
  exact (show C.blockFaceGraph.Adj f g from
    ⟨hfg,s(v,a),(f.val.linkTriangle_edge v a).mpr ⟨hva,hvf,haf⟩,
      (g.val.linkTriangle_edge v a).mpr ⟨hva,hvg,hag⟩⟩).reachable

/-- A path in the actual block link gives a shared-edge path of its
original block faces. -/
theorem blockFaces_reachable_of_link {v a b : Fin C.siteCount}
    (hva : v ≠ a) (hvb : v ≠ b)
    (hpath : (C.blockLink v).Reachable a b)
    (f g : ↥C.blockFaces)
    (hvf : v ∈ f.val.val) (haf : a ∈ f.val.val)
    (hvg : v ∈ g.val.val) (hbg : b ∈ g.val.val) :
    C.blockFaceGraph.Reachable f g := by
  obtain ⟨walk⟩ := hpath
  induction walk generalizing f with
  | nil => exact C.blockFaces_reachable_of_shared_pair f g v _ hva hvf haf hvg hbg
  | @cons a x b hax walk ih =>
      obtain ⟨_hax,hav,hxv,h,hvh,hah,hxh⟩ := hax
      simp only [Face.linkTriangle_vertices] at hvh hah hxh
      have hfirst := C.blockFaces_reachable_of_shared_pair f h v a hav.symm hvf haf hvh hah
      exact hfirst.trans (ih hxv.symm hvb h hvh hxh hbg)

/-- Two actual block faces sharing even one original vertex are connected
by shared original edges.  This is where the original block's two-vertex
deletion semantics rules out separate face fans at a cut vertex. -/
theorem blockFaces_reachable_of_shared_vertex (f g : ↥C.blockFaces)
    {v : Fin C.siteCount} (hvf : v ∈ f.val.val) (hvg : v ∈ g.val.val) :
    C.blockFaceGraph.Reachable f g := by
  obtain ⟨a,haf,hav,_⟩ := face_exists_third_label f.val v v
  obtain ⟨b,hbg,hbv,_⟩ := face_exists_third_label g.val v v
  have hvB := (C.mem_blockFaces f.val).mp f.property hvf
  have haB := (C.mem_blockFaces f.val).mp f.property haf
  have hbB := (C.mem_blockFaces g.val).mp g.property hbg
  have hlink := C.blockLink_connected_on_block_neighbors v a b hvB haB hbB
    (C.face_adjacency f.val hvf haf hav.symm)
    (C.face_adjacency g.val hvg hbg hbv.symm)
  exact C.blockFaces_reachable_of_link hav.symm hbv.symm hlink f g hvf haf hvg hbg



end
end DiskCovering.N27.Classification.ActualCompetitor
