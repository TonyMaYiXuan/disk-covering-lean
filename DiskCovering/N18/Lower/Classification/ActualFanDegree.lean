module

public import DiskCovering.N18.Lower.Classification.ActualFanOwners
public import DiskCovering.N18.Lower.Classification.IrredundantDegree

@[expose] public section

/-!
Every outer neighbour of a circle vertex occurs exactly once in its actual
fan owner word.  Therefore its number of outer neighbours is the number of
BBI faces plus one.  This identifies the physical minimum-degree bound
with the integer degree condition used by the final cap/fan classifier.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem circleSupport_owner_eq (i : Fin L.branch.k) (b : Fin P.boundary.count)
    (hb : P.boundary.owner b∈(L.circleSupport P i).val.val) :
    b=(L.circleSupportDatum P i).guard := by
  obtain ⟨q,hq,hu⟩ := mixed_BII_outer_unique P (L.circleSupport P i)
    (L.circleSupport_BII P i)
  apply P.boundary.owner_injective
  exact (hu _ ⟨hb,(P.boundary.owner_range _).2 ⟨b,rfl⟩⟩).trans
    (hu _ ⟨(L.circleSupportDatum P i).owner_mem,
      (P.boundary.owner_range _).2 ⟨_,rfl⟩⟩).symm

end RawInnerLabeling

namespace ActualMixedFan

variable {L : RawInnerLabeling P} {i : Fin L.branch.k} (A : ActualMixedFan P L i)

theorem ownerPath_covers_outer_member (f : MixedFace P)
    (hv : L.circle.vertex i∈f.val.val) (b : Fin P.boundary.count)
    (hb : P.boundary.owner b∈f.val.val) :
    ∃ j : Fin ((A.bbi P).length+1), A.ownerPath P j=b := by
  have hmem : f∈A.path.map Subtype.val :=
    List.mem_map.mpr ⟨⟨f,hv⟩,A.complete _,rfl⟩
  rw [A.path_faces_decomposition P] at hmem
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hmem
  rcases hmem with he | he | he
  · subst f
    refine ⟨⟨0,by omega⟩,?_⟩
    rw [A.ownerPath_first P]
    exact (L.circleSupport_owner_eq P _ b hb).symm
  · obtain ⟨j,hj⟩ := (List.exists_mem_iff_get
      (p := fun q : MixedFace P => q=f)).mp ⟨f,he,rfl⟩
    have hface := A.bbiFace_vertices P j
    rw [A.bbiFace_eq_get P j,hj] at hface
    rw [hface] at hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with hb | hb | hb
    · have houter : L.circle.vertex i∈P.diagram.toPreparedCover.boundaryOwners := by
        rw [← hb]
        exact (P.boundary.owner_range _).2 ⟨b,rfl⟩
      exact False.elim (L.circle.inner i houter)
    · exact ⟨j.castSucc,(P.boundary.owner_injective hb).symm⟩
    · exact ⟨j.succ,(P.boundary.owner_injective hb).symm⟩
  · subst f
    refine ⟨Fin.last (A.bbi P).length,?_⟩
    rw [A.ownerPath_last P]
    exact (L.circleSupport_owner_eq P i b hb).symm

def outerNeighborOwners (_A : ActualMixedFan P L i) : Finset (Fin P.boundary.count) :=
  Finset.univ.filter (fun b =>
    (graph P).Adj (L.circle.vertex i) (P.boundary.owner b))

theorem outerNeighborOwners_eq_image :
    A.outerNeighborOwners P=Finset.univ.image (A.ownerPath P) := by
  ext b
  constructor
  · intro hb
    have hbi := (Finset.mem_filter.mp hb).2
    obtain ⟨f,hv,hb⟩ := edge_faces_nonempty P hbi
    have hv' : L.circle.vertex i∈f.val := by simpa only [vertices_eq] using hv
    have hb' : P.boundary.owner b∈f.val := by simpa only [vertices_eq] using hb
    let fm : MixedFace P := ⟨f,⟨⟨_,hv',L.circle_vertex_inner P i⟩,
      ⟨_,hb',(P.boundary.owner_range _).2 ⟨b,rfl⟩⟩⟩⟩
    obtain ⟨j,hj⟩ := A.ownerPath_covers_outer_member P fm hv' b hb'
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  · intro hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.ownerPath_neighbor P j⟩

theorem outerNeighborOwners_card :
    (A.outerNeighborOwners P).card=(A.bbi P).length+1 := by
  rw [A.outerNeighborOwners_eq_image P,
    Finset.card_image_of_injective _ (A.ownerPath_injective P),Finset.card_univ,Fintype.card_fin]

theorem outerNeighbor_sites_image :
    (A.outerNeighborOwners P).image P.boundary.owner =
      ((graph P).neighborFinset (L.circle.vertex i)).filter
        (fun v => v∈P.diagram.toPreparedCover.boundaryOwners) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨?_,(P.boundary.owner_range _).2 ⟨b,rfl⟩⟩
    exact ((graph P).mem_neighborFinset _ _).2 (Finset.mem_filter.mp hb).2
  · intro hv
    have hparts := Finset.mem_filter.mp hv
    obtain ⟨b,hb⟩ := (P.boundary.owner_range v).1 hparts.2
    refine Finset.mem_image.mpr ⟨b,?_,hb⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hb]
    exact ((graph P).mem_neighborFinset _ _).1 hparts.1

theorem outer_neighbor_count :
    (((graph P).neighborFinset (L.circle.vertex i)).filter
      (fun v => v∈P.diagram.toPreparedCover.boundaryOwners)).card=(A.bbi P).length+1 := by
  rw [← A.outerNeighbor_sites_image P,
    Finset.card_image_of_injective _ P.boundary.owner_injective,A.outerNeighborOwners_card P]

theorem actual_degree_eq_inner_add_fan :
    (graph P).degree (L.circle.vertex i)=
      (((graph P).neighborFinset (L.circle.vertex i)).filter
        (fun v => v∈P.innerSites)).card+(A.bbi P).length+1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (graph P).neighborFinset (L.circle.vertex i))
    (fun v => v∈P.diagram.toPreparedCover.boundaryOwners)
  have heq : ((graph P).neighborFinset (L.circle.vertex i)).filter
      (fun v => v∉P.diagram.toPreparedCover.boundaryOwners) =
        ((graph P).neighborFinset (L.circle.vertex i)).filter (fun v => v∈P.innerSites) := by
    ext v
    simp only [Finset.mem_filter,inner_iff_not_outer]
  rw [heq,A.outer_neighbor_count P,SimpleGraph.card_neighborFinset_eq_degree] at hpart
  omega

theorem actual_fan_degree_bound :
    4≤(((graph P).neighborFinset (L.circle.vertex i)).filter
      (fun v => v∈P.innerSites)).card+(A.bbi P).length+1 := by
  rw [← A.actual_degree_eq_inner_add_fan P]
  exact inner_degree_ge_four P _ (L.circle.inner i)

end ActualMixedFan

end
end DiskCovering.N18.Lower.Classification.ActualDisk
