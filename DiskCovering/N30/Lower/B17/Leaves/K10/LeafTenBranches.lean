module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenBranches
open Root (radius_lt_upperRadius)
open K9.LeafNineBand K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets K9.LeafNineTariff K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram

/-- Every genuine one-leaf ten-shell block selects a complete annulus, a shared
local payment, or a restored original core with the same parent and direction. -/
theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=17) (S : Classification.OriginalShape.Shape M P)
    (hk : P.size=10) (two : (deepSites M.diagram.center).card=2) {p x : Fin M.diagram.m}
    (one : Classification.ShortCaps.annex M={x}) (parent : p∈originalBlock M.root) (L : Classification.ShortCaps.PhysicalLeaf D p x)
    (ring : ∀(k : Fin 4) (v : Word),v∈words 10 k→Mount (ringSource 10 k v)→False)
    (short : ∀(k : Fin 17) (s : Source),s∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.permitted k.val→Mount s→False) : False:=by
  let A : Leaf M p x:=⟨one,parent,L,hm.le,hb⟩
  have small:=M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨V⟩:=K9.LeafNineRoles.original D L hb hm.le small
  obtain ⟨i,ip,_⟩:=parent_index M P A
  obtain ⟨B⟩:=K9.LeafNineBand.original M P A V (k:=9) hk i ip
  obtain ⟨k,r,roles,mask⟩:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRingExit.kinds M P V i B
  let w:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNumbering.word M P V i B
  have widths:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDomain.digit M P V i B k r roles
  have ears:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDomain.masks_actual M P A V i B hk k r roles
  rcases DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement.pick k r w widths ears with rows|⟨back,ps,checked⟩
  · exact DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRingExit.excluded M P V i B hb hk S two k r roles mask rows (ring k)
  let Q : Installation M P A:=⟨hk,V,i,B,k,r,back,ps,roles,mask,DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh.decode checked⟩
  by_cases fee : K9.LeafNinePatterns.taxed Q.pattern=true
  · obtain ⟨z,u,ne,pair,_,split⟩:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTen.physical M P hm.le hb S hk two
    rcases split with ⟨_,_,_,credit⟩|⟨dz,du,twelve,mixed,caps⟩
    · exact Q.excludes hm small (fun _=>by linarith only [credit])
    · let Z:=deepsOf (M:=M) z u ne pair
      have six (j : Fin 2) : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (Z.site j)).card=6:=by
        fin_cases j
        · exact dz
        · exact du
      exact DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortExit.excluded Q Z (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPhysicalDisk.disk Q Z twelve six mixed caps) short hm small fee
  · exact Q.excludes hm small (fun h=>(fee h).elim)

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenBranches
