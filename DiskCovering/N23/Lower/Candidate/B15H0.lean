module

public import DiskCovering.N23.Lower.Candidate.ActualAnnulus
public import DiskCovering.N23.Lower.Candidate.M7
public import DiskCovering.N23.Lower.Classification.B15CentralConstraints
public import DiskCovering.N23.Lower.Residual.Directory.Checked

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The complete B15 no-outer-cap branch, including all root degrees four,
five, and six. The central disk is extracted from the real diagram by a
root-face cut and Catalan completeness. The 33,240 original canonical
pairs return either an impossible actual degree/chord, a checked original
source row, or the degree-seven candidate branch.
-/
namespace DiskCovering.N23.Lower.Candidate
open Root (boundary)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Candidate.WheelCatalogue DiskCovering.N23.Lower.Candidate.CentralCatalogue
open scoped Classical
noncomputable section

namespace ActualAnnulus.Data
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Candidate.ActualAnnulus.Data D)

theorem rimIndex_previous (i : Fin 7) :
    P.rimIndex ((finRotate 7).symm i)=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary (P.rimIndex i) := by
  apply (finRotate D.centralBoundary.size).injective
  simp only [P.rimIndex_next,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.apply_symm_apply]

theorem four_le_disk_degree_add_fan (i : Fin 7) :
    4≤DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree P.disk (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i)+P.fan i+1 := by
  have h := D.four_le_central_add_fan P.outside (P.rimIndex i)
  have he := P.central.degree_eq_central_neighbors (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i)
  rw [P.central.vertex_rim] at he
  change DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree P.disk (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim i)=(D.centralNeighbors (P.rimIndex i)).card at he
  rw [← he] at h
  exact h

theorem zero_fan_no_disk_chord (i : Fin 7) (hi : P.fan i=0) :
    ¬DiskCovering.N23.Lower.Candidate.CentralCatalogue.adjacent P.disk (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim ((finRotate 7).symm i))
      (DiskCovering.N23.Lower.Candidate.CentralCatalogue.rim (finRotate 7 i)) := by
  intro h
  have ha := P.central.disk_adjacent h
  rw [P.central.vertex_rim,P.central.vertex_rim] at ha
  change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center
    (D.centralBoundary.vertex (P.rimIndex ((finRotate 7).symm i)))
    (D.centralBoundary.vertex (P.rimIndex (finRotate 7 i))) at ha
  rw [P.rimIndex_previous,← P.rimIndex_next] at ha
  exact D.zero_fan_no_central_chord P.outside (P.rimIndex i) hi ha

include P in
theorem radius_le : radius≤D.rho := by
  let f := DiskCovering.N23.Lower.Candidate.CentralPairs.selectedFan P.fan
  let q := DiskCovering.N23.Lower.Candidate.CentralPairs.selectedDisk P.fan P.disk
  have hf : f∈DiskCovering.N23.Lower.Candidate.CanonicalFanInput.words := DiskCovering.N23.Lower.Candidate.CentralPairs.selectedFan_mem P.fan P.fan_admissible
  have hq : q∈catalogue := DiskCovering.N23.Lower.Candidate.CentralPairs.selectedDisk_mem P.fan P.disk P.disk_mem_catalogue
  rcases DiskCovering.N23.Lower.Candidate.CentralPairs.classification f hf q hq with hd | hs | hc | ⟨s,hs,M⟩
  · obtain ⟨i,hi⟩ := hd
    have h := P.four_le_disk_degree_add_fan ((selectSymmetry P.fan).rim i)
    rw [DiskCovering.N23.Lower.Candidate.CentralPairs.selected_degree] at hi
    exact (not_lt_of_ge h hi).elim
  · obtain ⟨i,hi,hchord⟩ := hs
    have h := DiskCovering.N23.Lower.Candidate.CentralPairs.selected_separation P.fan P.disk i hchord
    exact (P.zero_fan_no_disk_chord ((selectSymmetry P.fan).rim i) hi h).elim
  · have he := congrArg (fun t => DiskCovering.N23.Lower.Candidate.CentralCatalogue.degree t root) hc.1
    rw [DiskCovering.N23.Lower.Candidate.CentralPairs.selected_root_degree,DiskCovering.N23.Lower.Candidate.CentralPairs.wheel_degree] at he
    have hr := P.central.root_degree
    have hm : D.rootDegree=7 := hr.symm.trans he
    exact radius_le_of_b15_m7 D P.boundary P.caps hm
  · obtain ⟨record,hchecked,hsource⟩ := Residual.Directory.all_sources_certified s hs
    have binding := DiskCovering.N23.Lower.Candidate.CentralPairs.physicalMatching P.fan_admissible M
    have impossible : False := by
      apply DiskCovering.N23.Lower.Residual.excludes record hchecked D.radius_nonneg D.rho_lt.le
      rw [hsource]
      exact P.sourceGeometry binding
    exact impossible.elim

end ActualAnnulus.Data

/-- The hypotheses are exactly the actual B15/no-outer-cap branch. There
is no central-disk catalogue, low-degree rejection, source geometry,
root-stress, or angle-domain premise in this theorem. -/
theorem radius_le_of_b15_h0 (D : StrictVoronoiCover)
    (hB : D.B=15) (hc : D.capCount=0) : radius≤D.rho := by
  have counts := D.fifteen_owner_central_counts hB
  have hS : D.centralBoundary.size=7 := D.centralBoundary_size.trans counts.1
  exact (ActualAnnulus.Data.mk hB hS counts.2.1 counts.2.2 hc).radius_le

theorem b15_h0_strict_impossible (D : StrictVoronoiCover)
    (hρ : D.rho<radius) (hB : D.B=15) (hc : D.capCount=0) : False :=
  (not_le_of_gt hρ) (radius_le_of_b15_h0 D hB hc)

end
end DiskCovering.N23.Lower.Candidate
