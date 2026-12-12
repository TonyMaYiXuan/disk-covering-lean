module

public import DiskCovering.N27.Lower.Residual.MixedBoundary

@[expose] public section

/-!
# Every actual mixed component meets the physical shell

A component made only of OOI faces would trap the full link of one shell
vertex among owner labels. The actual link is connected and that vertex
has a genuine block face. Following its original link to a block neighbor
therefore encounters a genuine OII face. Its identity is supplied by the
complete physical boundary theorem from MixedBoundary.
-/
namespace DiskCovering.N27.Lower.Residual.MixedIncidence

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- A shared physical owner/nonowner pair transports mixed-component
membership, including the case that the two named faces coincide. -/
theorem reachable_of_shared_pair (f g : Face C) {o v : Fin C.siteCount}
    (ho : o∈C.owners) (hv : v∉C.owners)
    (hof : o∈f.val.val) (hvf : v∈f.val.val)
    (hog : o∈g.val.val) (hvg : v∈g.val.val) :
    (system C).graph.Reachable f g := by
  by_cases he : f=g
  · subst g
    exact SimpleGraph.Reachable.rfl
  have hne : o≠v := fun he => hv (he ▸ ho)
  let e : Edge C := ⟨(o,v),ho,hv,C.face_adjacency f.val hof hvf hne⟩
  exact (show (system C).graph.Adj f g from
    ⟨he,e,(mem_incident C f e).mpr ⟨hof,hvf⟩,
      (mem_incident C g e).mpr ⟨hog,hvg⟩⟩).reachable

theorem every_component_meets_boundary (ha : C.outsideBlock.card=0) (f : Face C) :
    ∃ i : Fin C.actualBoundary.size, (system C).graph.Reachable f (boundaryFace C i) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨o,ho⟩ := f.property.1
  obtain ⟨v,hv⟩ := f.property.2
  have hof := (Finset.mem_inter.mp ho).1
  have hoO := (Finset.mem_inter.mp ho).2
  have hvf := (Finset.mem_sdiff.mp hv).1
  have hvI := (Finset.mem_sdiff.mp hv).2
  have hvB := nonowner_mem_block C ha hvI
  obtain ⟨g,hgB,hvg⟩ := C.block_vertex_has_face v hvB
  obtain ⟨a,hag,hav,_⟩ := face_exists_third_label g v v
  have haB : a∈C.block := (C.mem_blockFaces g).mp hgB hag
  have haI : a∉C.owners := mem_interiorSites.mp (C.block_subset_nonowners haB)
  have hvo : v≠o := fun he => hvI (he.symm ▸ hoO)
  obtain ⟨path⟩ := C.actualLink_connected v o a
    (C.face_adjacency f.val hvf hof hvo)
    (C.face_adjacency g hvg hag hav.symm)
  have propagate : ∀ {x y : Fin C.siteCount},
      (triangleLinkGraph (fun q : C.Face => q.linkTriangle) v).Walk x y →
      ∀ q : Face C, (system C).graph.Reachable f q →
        v∈q.val.val → x∈q.val.val → x∈C.owners → y∈C.owners := by
    intro x y p
    induction p with
    | nil =>
        intro q hq hvq hxq hx
        exact hx
    | @cons x z y hxz p ih =>
        intro q hq hvq hxq hx
        obtain ⟨_hxz,hxv,hzv,t,hvt,hxt,hzt⟩ := hxz
        simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hvt hxt hzt
        let t' : Face C := ⟨t,
          ⟨x,Finset.mem_inter.mpr ⟨hxt,hx⟩⟩,
          ⟨v,Finset.mem_sdiff.mpr ⟨hvt,hvI⟩⟩⟩
        have ht : (system C).graph.Reachable f t' :=
          hq.trans (reachable_of_shared_pair C q t' hx hvI hxq hvq hxt hvt)
        have hz : z∈C.owners := by
          by_contra hz
          obtain ⟨i,hi,_⟩ := two_nonowners_are_boundary C ha t hzv.symm
            hvt hzt hxt hvI hz hx
          have he : t'=boundaryFace C i := Subtype.ext hi
          exact hnot i (he ▸ ht)
        exact ih t' ht hvt hzt hz
  exact haI (propagate path f SimpleGraph.Reachable.rfl hvf hof hoO)

end
end DiskCovering.N27.Lower.Residual.MixedIncidence
