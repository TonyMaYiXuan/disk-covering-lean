module

public import DiskCovering.N14.Lower.Classification.FanArc
public import DiskCovering.N14.Lower.Classification.Fan4Endpoints
public import DiskCovering.N14.Lower.Classification.Fan4Scalar

@[expose] public section

/-! The continuous midpoint obstruction consumes five consecutive actual
owners and their original physical common neighbours. All four endpoint
rods, both owner-to-inner paths, the rotation and the omitted responsibility
sum are produced here from the same prepared cover. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.EndpointMidpoint
noncomputable section
namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem cyclic_owner_endpoint_rods (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (k : Fin D.boundaryCount) :
    let F := D.cyclicMap start
    let o := F.frame D.liftedTurn
      (D.prepared.center (D.cycle.owner (D.cyclicIndex start k.val)))
    sqDist (boundaryPoint (D.cyclicTurn start k.val)) o≤radiusMajorant^2 ∧
      sqDist (boundaryPoint (D.cyclicTurn start (k.val+1))) o≤radiusMajorant^2 := by
  dsimp only
  have hs : ρ^2≤radiusMajorant^2 :=
    pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  constructor
  · rw [← D.cyclic_anchor start k.val,(D.cyclicMap start).frame_sqDist]
    exact (cell_distance_le D.prepared.cover
      (D.cycle.arc_endpoints (D.cyclicIndex start k.val)).1).trans hs
  · rw [← D.cyclic_anchor start (k.val+1),(D.cyclicMap start).frame_sqDist,
      D.cyclicIndex_next,← D.cycle.switch_eq_next_start]
    exact (cell_distance_le D.prepared.cover
      (D.cycle.switch_cells (D.cyclicIndex start k.val)).1).trans hs

/-- Five consecutive real boundary owners cannot all be joined to one
site. This directly implies the bound three on the number of BBI faces in
each B10 fan, without choosing a symmetry of the competing cover. -/
theorem no_five_owner_fan (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=10) (start : Fin D.boundaryCount)
    (inner : Fin D.prepared.m)
    (hlink : ∀k<5,VoronoiAdjacent D.prepared.center inner
      (D.cycle.owner (D.cyclicIndex start k))) : False := by
  let t := D.cyclicTurn start
  let F := D.cyclicMap start
  let oa := F.frame D.liftedTurn
    (D.prepared.center (D.cycle.owner (D.cyclicIndex start 0)))
  let ob := F.frame D.liftedTurn
    (D.prepared.center (D.cycle.owner (D.cyclicIndex start 4)))
  let x := F.frame D.liftedTurn (D.prepared.center inner)
  have ht0 : t 0=0 := D.cyclicTurn_zero start
  have ha := D.cyclic_owner_endpoint_rods hρ start ⟨0,by omega⟩
  have hb := D.cyclic_owner_endpoint_rods hρ start ⟨4,by omega⟩
  have hax : length (vsub oa x)≤2*ρ := by
    dsimp [oa,x,F]
    rw [(D.cyclicMap start).frame_length,length_vsub_swap]
    exact D.adjacent_site_distance (hlink 0 (by omega))
  have hbx : length (vsub ob x)≤2*ρ := by
    dsimp [ob,x,F]
    rw [(D.cyclicMap start).frame_length,length_vsub_swap]
    exact D.adjacent_site_distance (hlink 4 (by omega))
  have hlens := common_lens (t 0) (t 1) (t 4) (t 5)
    radiusMajorant ρ oa ob x ha.1 ha.2 hb.1 hb.2 hax hbx
  have haPhys : DiskCovering.N14.Lower.Classification.CapacityScalar.Physical radiusMajorant (t 1) := by
    have hg := D.cyclicTurn_gap start ⟨0,by omega⟩
    change t 1-t 0=D.responsibility (D.cyclicIndex start 0) at hg
    rw [ht0,sub_zero] at hg
    rw [hg]
    exact D.responsibility_physical_domain hρ _
  have hbPhys : DiskCovering.N14.Lower.Classification.CapacityScalar.Physical radiusMajorant (t 5-t 4) := by
    have hg := D.cyclicTurn_gap start ⟨4,by omega⟩
    change t 5-t 4=D.responsibility (D.cyclicIndex start 4) at hg
    rw [hg]
    exact D.responsibility_physical_domain hρ _
  have hbound := (D.cyclicTurn_bounds hρ start 5 (by omega)).2.2.2
  have hcount : ((D.boundaryCount-5 : ℕ) : ℝ)=5 := by norm_num [hB]
  rw [hcount] at hbound
  have hlo : DiskCovering.N14.Lower.Classification.Fan4Scalar.h0≤t 5 := by
    dsimp [DiskCovering.N14.Lower.Classification.Fan4Scalar.h0,t]
    linarith
  have hhi : t 5≤47/100 := by
    have hshort := D.fan_block_cap hρ start 5 (by omega) (by omega) inner hlink
    have hc : threeRodFootprintCap<(47/100 : ℝ) := by
      norm_num [threeRodFootprintCap,threeRodFootprintCapRat]
    exact (hshort.trans hc).le
  have hgap (k : ℕ) (hk : k<D.boundaryCount) :
      t (k+1)-t k≤responsibilityCap := by
    rw [show t (k+1)-t k=D.responsibility (D.cyclicIndex start k) from
      D.cyclicTurn_gap start ⟨k,hk⟩]
    exact (D.responsibility_lt_cap hρ _).le
  have hmid := DiskCovering.Geometry.FiniteComplex.FiniteRodArc.gap_chain_upper t D.boundaryCount
    responsibilityCap hgap 1 4 (by omega) (by omega)
  norm_num at hmid
  have hp : DiskCovering.N14.Lower.Classification.Fan4Scalar.p0≤(t 1+(t 5-t 4))/2 := by
    dsimp [DiskCovering.N14.Lower.Classification.Fan4Scalar.p0,DiskCovering.N14.Lower.Classification.Fan4Scalar.h0] at *
    linarith
  apply DiskCovering.N14.Lower.Classification.Fan4Scalar.midpoint_lens_impossible 0 (t 1) (t 5-t 4) (t 5)
    haPhys hbPhys ⟨hlo,hhi⟩ hp
  have he : t 5-(t 5-t 4)=t 4 := by ring
  simp only [zero_add,he]
  rw [ht0,sub_zero] at hlens
  have hs : 4*ρ+slack radiusMajorant (t 1)+slack radiusMajorant (t 5-t 4)≤
      4*radiusMajorant+slack radiusMajorant (t 1)+slack radiusMajorant (t 5-t 4) := by
    linarith
  exact hlens.trans hs

theorem fan_owner_count_le_four (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=10) (start : Fin D.boundaryCount)
    (n : ℕ) (inner : Fin D.prepared.m)
    (hlink : ∀k<n,VoronoiAdjacent D.prepared.center inner
      (D.cycle.owner (D.cyclicIndex start k))) : n≤4 := by
  by_contra hn
  exact D.no_five_owner_fan hρ hB start inner (fun k hk => hlink k (by omega))

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
