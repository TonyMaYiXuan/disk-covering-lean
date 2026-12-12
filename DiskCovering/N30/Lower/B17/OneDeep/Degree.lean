module

public import DiskCovering.N30.Lower.B17.OneDeep.EndpointCounts
public import DiskCovering.N30.Lower.B17.OneDeep.Blocks.Block000
public import DiskCovering.N30.Lower.B17.OneDeep.Blocks.Block001

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.N30.Lower.Classification Classification.TwoFanAttached
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {z : Fin M.diagram.m}

private theorem window (hz : deepSites M.diagram.center={z}) :
    0≤45820*length (M.diagram.center z) ∧ 45820*length (M.diagram.center z)≤4200:=by
  have hs (i : Fin M.diagram.m) (hi : i∈originalBlock M.root) (ne : i≠z) : i∈shellSites M.diagram.center:=by
    by_contra hn
    have hit : i∈deepSites M.diagram.center:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root hi,hn⟩
    rw [hz,Finset.mem_singleton] at hit
    exact ne hit
  have maxrad:=eccentricity M hs
  norm_num [upperRadius,upperRadiusQ] at maxrad
  constructor
  · exact mul_nonneg (by norm_num) (length_nonneg _)
  · linarith only [maxrad]

/-- Every lone deep site needs at least five distinct original Voronoi neighbors. -/
theorem five_le (hz : deepSites M.diagram.center={z}) :
    5≤(neighbors M.diagram.center z).card:=
  charged M 0 4200 hz (window M hz) (fun _ h=>Blocks.Block000.prices h)

/-- A five-neighbor source must lie strictly inside this eccentricity threshold. -/
theorem six_le_of_far (hz : deepSites M.diagram.center={z}) (h : 3050≤45820*length (M.diagram.center z)) :
    6≤(neighbors M.diagram.center z).card:=
  charged M 3050 4200 hz ⟨h,(window M hz).2⟩ (fun _ a=>Blocks.Block001.prices a)

end
end DiskCovering.N30.Lower.B17.OneDeep
