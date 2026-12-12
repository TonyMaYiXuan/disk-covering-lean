module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineShortExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineExit
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram

/-- Exclude the genuine nine-shell block with one attached site. The original
oriented faces determine every switch, rod, core payment and shared local price. -/
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=17) (S : Classification.OriginalShape.Shape M P)
    (hk : P.size=9) (three : (deepSites M.diagram.center).card=3) {p x : Fin M.diagram.m}
    (one : Classification.ShortCaps.annex M={x}) (parent : p∈originalBlock M.root) (L : Classification.ShortCaps.PhysicalLeaf D p x) : False:=by
  let A : Leaf M p x:=⟨one,parent,L,hm.le,hb⟩
  have small:=M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨V⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles.original D L hb hm.le small
  obtain ⟨i,ip,_⟩:=parent_index M P A
  obtain ⟨B⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand.original M P A V (k:=8) hk i ip
  obtain ⟨k,r,roles,mask⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit.kinds M P V i B
  let w:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering.word M P V i B
  have widths:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDomain.digit M P V i B k r roles
  have ears:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDomain.masks_actual M P A V i B hk k r roles
  rcases DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePlacement.pick k r w widths ears with ringRows|⟨back,ps,checked⟩
  · exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit.excluded M P V i B hb hk S three k r roles mask ringRows
  let Q : Installation M P A:=⟨hk,V,i,B,k,r,back,ps,roles,mask,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh.decode checked⟩
  by_cases fee : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.taxed Q.pattern=true
  · rcases DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineChart.fromModel M P hm.le hb S hk three one L with ⟨_,_,_,credit⟩|hZ
    · exact Q.excludes hm small (fun _=>credit)
    · obtain ⟨Z⟩ := hZ
      exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineShortExit.excluded Q Z hm small fee
  · exact Q.excludes hm small (fun h=>(fee h).elim)

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineExit
