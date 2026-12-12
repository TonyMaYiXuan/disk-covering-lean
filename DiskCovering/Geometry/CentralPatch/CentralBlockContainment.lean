module

public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Combinatorics.RootBlockClosure

@[expose] public section

/-!
Every actual deep site belongs to a sufficiently large original root
block.  The proof combines its four real Voronoi neighbors with the
two-neighbor closure of deletion-defined root blocks.  No second block,
outer-face walk, or extra planar realization is assumed.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section

theorem originalBlock_card {n : ℕ} {c : Fin n → Point}
    (root : InteriorVertex c) :
    (originalBlock root).card=(Combinatorics.RootBlock.block (adj c) root).card := by
  classical
  unfold originalBlock
  exact Finset.card_image_of_injective _ Subtype.val_injective

theorem interior_vertex_card {n : ℕ} (c : Fin n → Point) :
    Fintype.card (InteriorVertex c)=(interiorSites c).card := by
  classical
  exact Fintype.card_coe _

/-- Restricting to the genuine interior labels changes no neighbor of a
deep site.  Both sides refer to the original center labels. -/
theorem deep_neighbor_card {n : ℕ} {c : Fin n → Point}
    (v : InteriorVertex c) (hv : v.val∉shellSites c) :
    (Finset.univ.filter (adj c v)).card=
      (UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c v.val).card := by
  classical
  let N : Finset (InteriorVertex c) := Finset.univ.filter (adj c v)
  have himage : N.image Subtype.val=UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c v.val := by
    ext j
    constructor
    · intro hj
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hj
      exact UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (Finset.mem_filter.mp hw).2
    · intro hj
      have hadj := UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj
      let w : InteriorVertex c := ⟨j,deep_neighbor_interior v.property hv hadj⟩
      exact Finset.mem_image.mpr
        ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩,rfl⟩
  have hc : (N.image Subtype.val).card=N.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [himage] at hc
  exact hc.symm

/-- If fewer than four interior labels remain outside the original root
block, every deep site is already in it.  Four is the true local degree
bound, proved from the nonredundant actual Voronoi cells. -/
theorem deep_mem_originalBlock_of_count {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hprivate : PrivateWitnesses c r)
    (root : InteriorVertex c)
    (hcount : (interiorSites c).card < (originalBlock root).card+4)
    {i : Fin n} (hi : i∈deepSites c) : i∈originalBlock root := by
  classical
  have hi' := Finset.mem_sdiff.mp hi
  let v : InteriorVertex c := ⟨i,hi'.1⟩
  have hdegree : 4≤(Finset.univ.filter (adj c v)).card := by
    rw [deep_neighbor_card v hi'.2]
    exact UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four h hprivate i
      (mem_interiorSites.mp hi'.1)
  apply (mem_originalBlock root v).mpr
  apply Combinatorics.RootBlock.mem_of_card_add_degree (adj c)
    (fun w hw => hw.1 rfl) (adj_symm c)
  rw [interior_vertex_card, ←originalBlock_card]
  omega

theorem all_deep_in_originalBlock {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hprivate : PrivateWitnesses c r)
    (root : InteriorVertex c)
    (hcount : (interiorSites c).card < (originalBlock root).card+4) :
    deepSites c⊆originalBlock root := by
  intro i hi
  exact deep_mem_originalBlock_of_count h hprivate root hcount hi

/-- All remaining interior sites are shell sites.  This conclusion keeps
the original shell set, so later adjacency quotas apply without transport
to a newly selected graph. -/
theorem outside_originalBlock_shell {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hprivate : PrivateWitnesses c r)
    (root : InteriorVertex c)
    (hcount : (interiorSites c).card < (originalBlock root).card+4)
    {i : Fin n} (hi : i∈interiorSites c) (hout : i∉originalBlock root) :
    i∈shellSites c := by
  by_contra hnot
  exact hout (deep_mem_originalBlock_of_count h hprivate root hcount
    (Finset.mem_sdiff.mpr ⟨hi,hnot⟩))

end
end DiskCovering.Geometry.CentralPatch.CentralRootBlock
