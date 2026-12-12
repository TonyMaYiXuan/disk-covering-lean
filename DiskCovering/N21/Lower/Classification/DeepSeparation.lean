module

public import DiskCovering.N21.Lower.Classification.InnerPatch

@[expose] public section

/-!
Every inner label outside the complete III rim is a genuine deep label:
it has no actual adjacency to a boundary owner.  The proof propagates an
F₂ zero coefficient around the real convex-cell frontier.  It uses the
computed complete III boundary, not a Jordan or picture premise.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

local instance (e : Edge D.center) : DecidablePred (fun f : D.Face => touch f e) :=
  fun _ => Classical.propDecidable _

def innerCoefficient (f : D.Face) : ZMod 2 := if f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) then 1 else 0

theorem inner_edge_coefficient (e : Edge D.center) :
    edgeCoefficient D.innerCoefficient e=
      (((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).filter (fun f=>touch f e)).card : ZMod 2) := by
  classical
  calc
    edgeCoefficient D.innerCoefficient e=
        ∑ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),D.innerCoefficient f*faceBoundary f e := by
      unfold edgeCoefficient
      symm
      apply Finset.sum_subset (Finset.subset_univ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D))
      intro f hf hfnot
      simp [innerCoefficient,hfnot]
    _ = ∑ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),if touch f e then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      simp [innerCoefficient,hf,faceBoundary]
    _ = _ := by rw [← Finset.sum_filter]; simp

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R≤(upperRadius : ℝ)) (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)

include C hR hB in
theorem actual_inner_site_has_face {v : Fin D.m} (hv : v∈D.interiorSites) :
    ∃ f : D.Face, f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧ v∈f.val := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  by_cases hcycle : v∈C.vertices
  · obtain ⟨i,rfl⟩ := (C.mem_vertices v).mp hcycle
    exact ⟨(C.support i).inside,(C.support i).insideIII,by
      rw [(C.support i).inside_eq]
      simp⟩
  · let i : Fin C.cycle.length := ⟨0,C.cycle.length_pos⟩
    have hi : C.cycle.vertex i∈D.interiorSites :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩
    have hne : v≠C.cycle.vertex i := by
      intro he
      exact hcycle ((C.mem_vertices v).mpr ⟨i,he.symm⟩)
    obtain ⟨p,hp⟩ := S.connected_walk hsize hv hi
    obtain ⟨a,hva,q,hpq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
    rw [hpq] at hp
    obtain ⟨f,hvf,_,hf⟩ := S.inner_edge_has_face hsize hv (hp a (by simp)) hva
    exact ⟨f,hf,hvf⟩

include hR hB in
theorem off_cycle_incident_coefficient_zero {v : Fin D.m}
    (hoff : v∉C.vertices) (e : Edge D.center) (hve : v∈e.val) :
    edgeCoefficient D.innerCoefficient e=0 := by
  classical
  rw [D.inner_edge_coefficient]
  by_cases heI : e.val⊆D.interiorSites
  · have hsrc : e.src∈D.interiorSites := heI (e.labels_mem 0)
    have hdst : e.dst∈D.interiorSites := heI (e.labels_mem 1)
    obtain ⟨f,hsrcf,hdstf,hf⟩ := C.actual_inner_edge_has_face hR hB hsrc hdst e.adjacent
    have hne : (pairFaces D.center D.interiorSites e.src e.dst).Nonempty :=
      ⟨f,mem_pairFaces.mpr ⟨(D.mem_IIIfaces_iff_subset f).mp hf,hsrcf,hdstf⟩⟩
    have hnot : ¬((e.src,e.dst)∈rim D.center D.interiorSites ∨
        (e.dst,e.src)∈rim D.center D.interiorSites) := by
      intro hh
      have heq : rim D.center D.interiorSites = C.cycle.edges :=
        D.III_boundary_eq_rim.symm.trans (C.inner_patch_complete hR hB)
      have hsub : rim D.center D.interiorSites ⊆ C.cycle.edges := heq.subset
      have endpoints {a b : Fin D.m} (hab : (a,b)∈C.cycle.edges) :
          a∈C.vertices ∧ b∈C.vertices := by
        obtain ⟨i,_,he⟩ := Finset.mem_image.mp hab
        have ha := congrArg Prod.fst he
        have hb := congrArg Prod.snd he
        exact ⟨(C.mem_vertices a).mpr ⟨i,ha⟩,
          (C.mem_vertices b).mpr ⟨finRotate C.cycle.length i,hb⟩⟩
      have hends : e.src∈C.vertices ∧ e.dst∈C.vertices := by
        rcases hh with hh | hh
        · exact endpoints (hsub hh)
        · exact (endpoints (hsub hh)).symm
      rcases (e.mem_iff v).mp hve with rfl | rfl
      · exact hoff hends.1
      · exact hoff hends.2
    have htwo := pair_card D.normalizedCover e.src_ne_dst hne
    rw [ite_eq_right hnot] at htwo
    have hfilter : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).filter (fun f=>touch f e)=
        pairFaces D.center D.interiorSites e.src e.dst := by
      ext f
      simp only [Finset.mem_filter,D.mem_IIIfaces_iff_subset,touch_iff,mem_pairFaces]
    rw [hfilter,htwo]
    exact ZMod.natCast_self 2
  · have hempty : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).filter (fun f=>touch f e)=∅ := by
      ext f
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hf,hfe⟩
        exact (heI (hfe.trans ((D.mem_IIIfaces_iff_subset f).mp hf))).elim
      · intro hf
        simp at hf
    simp [hempty]

include hR hB in
/-- A non-cycle inner site cannot have even one original Voronoi edge to
an original boundary owner. -/
theorem off_cycle_no_boundary_neighbor {v o : Fin D.m}
    (hv : v∈D.interiorSites) (hoff : v∉C.vertices) (ho : o∈D.boundaryOwners) :
    ¬VoronoiAdjacent D.center v o := by
  intro hvo
  obtain ⟨g,hvg,hog⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover
    (Finset.mem_sdiff.mp hv).2 (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hvo)
  have hgnot : g∉(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
    intro hg
    exact ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) g).mp hg o hog ho
  have hg0 : D.innerCoefficient g=0 := by simp [innerCoefficient,hgnot]
  have hall := incident_faces_zero_of_one_zero D.normalizedCover D.innerCoefficient v
    (C.off_cycle_incident_coefficient_zero hR hB hoff) g hvg hg0
  obtain ⟨f,hf,hvf⟩ := C.actual_inner_site_has_face hR hB hv
  have hz := hall f hvf
  simp [innerCoefficient,hf] at hz

include hR hB in
theorem off_cycle_not_shell {v : Fin D.m}
    (hv : v∈D.interiorSites) (hoff : v∉C.vertices) : v∉shellSites D.center := by
  classical
  intro hshell
  obtain ⟨_,o,ho,hvo⟩ := Finset.mem_filter.mp hshell
  exact C.off_cycle_no_boundary_neighbor hR hB hv hoff ho hvo

include hR hB in
theorem off_cycle_deep {v : Fin D.m}
    (hv : v∈D.interiorSites) (hoff : v∉C.vertices) : v∈deepSites D.center :=
  Finset.mem_sdiff.mpr ⟨hv,C.off_cycle_not_shell hR hB hv hoff⟩

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
