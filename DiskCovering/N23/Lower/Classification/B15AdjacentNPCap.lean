module

public import DiskCovering.N23.Lower.Classification.B15AdjacentPPCap
public import DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice

@[expose] public section

/-! Exclude the actual NP cap placement in the adjacent-patch ring.
Only the cap-side original patch endpoint is strengthened by the
same-shallow two-anchor lens. The normal face, the other patch and all
seven actual charge arcs are retained. Combined with the PP exclusion,
the complete low-degree residue has a non-root-neighbor cap-base shallow
point that is the true ear vertex of one original patch. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.EarJointEnvelope DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

namespace OriginEarStar
variable (S : OriginStar D)

/-- The original paired radial bound and the new lens bound are both
kept at this endpoint. Taking their maximum is a proved radial lower
bound, not a new original responsibility arc. -/
theorem patch_raised_anchor_priced (hz : ShellNeighbors D S)
    (f : Face D S) (j k : Fin 2) (hjk : j≠k)
    (hfar : (1/3 : ℝ)<length (D.center (other f j))) :
    edgeView D S f≤joint eta (max (pairedArc D S hz (f,j)) anchor)
      (pairedArc D S hz (f,k))+eta*edgePhase D S f := by
  have h:=DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice.viewShare_le_raisedChord
    (pairedArc_mem D S hz (f,j)) (pairedArc_mem D S hz (f,k))
    (paired_radius D S hz (f,j)) hfar (paired_radius D S hz (f,k))
    (chord_phase_reorder D S f j k hjk)
  rw [←edgeView_reorder D S f j k hjk] at h
  have he:=commonChord_le_envelope eta_mem
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical
      (pairedArc_mem D S hz (f,j)) anchor_mem)
    (pairedArc_mem D S hz (f,k)) (edgePhase_mem D S f)
  linarith only [h,he]

/-- A full original patch with arbitrary port order, retaining both
paired radii and its single original phase. -/
theorem patch_joint_priced_reorder (hz : ShellNeighbors D S) {η : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (f : Face D S) (j k : Fin 2) (hjk : j≠k) :
    edgeView D S f≤joint η (pairedArc D S hz (f,j))
      (pairedArc D S hz (f,k))+η*edgePhase D S f := by
  have h:=DiskCovering.N23.Lower.Geometry.EarJointGeometry.viewShare_le_commonChord
    (pairedArc_mem D S hz (f,j)) (pairedArc_mem D S hz (f,k))
    (paired_radius D S hz (f,j)) (paired_radius D S hz (f,k))
    (chord_phase_reorder D S f j k hjk)
  rw [←edgeView_reorder D S f j k hjk] at h
  have he:=commonChord_le_envelope hη
    (pairedArc_mem D S hz (f,j)) (pairedArc_mem D S hz (f,k)) (edgePhase_mem D S f)
  linarith only [h,he]

end OriginEarStar

namespace B15Ear
variable {D} (P : D.B15Ear)

/-- Actual NP placement exclusion. The common shallow point is the
incoming endpoint of patch 0 and its mate is the normal face 4.
The normal E term keeps its original arc and phase throughout. -/
theorem unselected_cap_adjacent_np_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (fC : PatchFace D S) (C : CapAdjacentCycle D S fC)
    (hS : other (C.face 0) (C.incoming 0)=P.third 0)
    (hends : P.capEndPair (C.portOwner hz 4 0) (C.portOwner hz 0 (C.incoming 0))) :
    False := by
  have hcard : Fintype.card (Charge D S)=7 := by rw [charge_card,hn,hp]
  have hsize : D.centralBoundary.size=7 :=
    D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1
  have hfull : Fintype.card (Charge D S)=D.centralBoundary.size := hcard.trans hsize.symm
  have hthird:=P.unselected_full_charge_shallow_gt_third S hz hfull hdis
  have h0:=patch_raised_anchor_priced D S hz (C.face 0)
    (C.incoming 0) (C.outgoing 0) (C.ports_ne 0)
    (by rw [hS];exact hthird)
  have h1:=patch_joint_priced_reorder D S hz eta_mem (C.face 1)
    (C.outgoing 1) (C.incoming 1) (C.ports_ne 1).symm
  rw [C.paired_left_np,C.paired_left_pp] at h0
  rw [C.paired_right_np,C.paired_right_pp] at h1
  have hd : 1≤DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice.capacity (C.arcs hz)+
      eta*(∑ i : Fin 5,C.phases i) := by
    rw [DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice.capacity_eq]
    exact C.priced_demand_of_patch_bounds hz eta_mem h0 h1
  have hresource:=P.adjacent_cap_resource S hz hn hp hr hdis fC C
  have hcap : C.arcs hz 2+C.arcs hz 5+(∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤27/100 := by
    have he:=P.capEndPair_arc_sum hends
    change C.arcs hz 2+C.arcs hz 5=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 14)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (P.index 3) at he
    have hfive:=P.unselected_full_charge_five_arc_bound S hz hfull hdis
    linarith only [he,hfive]
  have hb:=DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice.envelope_bound
    DiskCovering.N23.Lower.Classification.CapacityBounds.maxArc_le_gapCap (C.arcs_mem hz)
    hresource hcap P.capOwners_arc.le C.phases_sum
  linarith only [hd,hb]

/-- The complete low-degree, zero-repeat, wholly unselected single-cap
subdomain is reduced to a true nonneighbor ear of one adjacent patch.
The output retains the exact ear vertex and two physical cap end ports.
It does not assert that this final ear placement is impossible. -/
theorem unselected_cap_low_degree_same_patch_ear_residual (S : OriginStar D)
    (hz : ShellNeighbors D S) (hd : D.rootDegree≤6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners) :
    D.rootDegree=5 ∧ Fintype.card (NormalFace D S)=3 ∧
      Fintype.card (PatchFace D S)=2 ∧ patchAdjacent D S ∧
      ¬VoronoiAdjacent D.center S.site (P.third 0) ∧
      ∃ fC : PatchFace D S,∃ C : CapAdjacentCycle D S fC,
        earVertex D S fC=P.third 0 ∧
        P.capEndPair (C.portOwner hz 0 (C.outgoing 0)) (C.portOwner hz 0 (C.incoming 0)) := by
  obtain ⟨hm,hn,hp,hadj⟩:=P.unselected_cap_low_degree_adjacent_residual S hz hd hr hdis
  obtain ⟨fC,C,hpos⟩:=P.unselected_cap_adjacent_position S hz hn hp hr hdis hadj
  rcases hpos with ⟨hnot,hS,hends⟩|⟨_,hS,hends⟩|⟨_,hS,hends⟩
  · exact ⟨hm,hn,hp,hadj,hnot,fC,C,hS,hends⟩
  · exact (P.unselected_cap_adjacent_np_impossible S hz hn hp hr hdis fC C hS hends).elim
  · exact (P.unselected_cap_adjacent_pp_impossible S hz hn hp hr hdis fC C hS hends).elim

/-- In particular no actual root-neighbor cap-base site survives in
this precise low-degree subdomain. -/
theorem unselected_cap_low_degree_root_neighbor_impossible (S : OriginStar D)
    (hz : ShellNeighbors D S) (hd : D.rootDegree≤6)
    (hr : (selectedRepeatedOwners D S hz).card=0)
    (hdis : Disjoint (selectedUsedOwners D S hz) P.capOwners)
    (hnear : VoronoiAdjacent D.center S.site (P.third 0)) : False := by
  obtain ⟨_,_,_,_,hnot,_⟩:=P.unselected_cap_low_degree_same_patch_ear_residual
    S hz hd hr hdis
  exact hnot hnear

end B15Ear
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

