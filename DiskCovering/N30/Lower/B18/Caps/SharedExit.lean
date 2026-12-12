module

public import DiskCovering.N30.Lower.B18.Caps.SharedBank
public import DiskCovering.N30.Lower.B18.Caps.Mirror

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels

def rows (c : Center) (w : Cut) (back : Bool) :=
  if back then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces (faces c w) else faces c w

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem indexed (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : K10.B18Actual.TenFaceMap.Frame) (c : Center) (w : Cut) (back : Bool) (k : Nat)
    (finite : k<DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.indexed.val.size) (paths : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.supports (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.entry k) (faces c w)=true)
    (actual : K10.B18Actual.TenFaceMap.fits q (rows c w back) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
  have positive:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.valid k finite
  cases back
  · exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes T _ positive paths
  · exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes_measurements (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.measurements T) M.diagram.radius_nonneg
      (M.diagram.rho_lt.trans radius_lt_upperRadius).le _ positive paths

include hb in
theorem matching (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : K10.B18Actual.TenFaceMap.Frame) (c : Center) (w : Cut) (back : Bool)
    (hit : (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.matching (faces c w)).isSome=true)
    (actual : K10.B18Actual.TenFaceMap.fits q (rows c w back) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
  cases hk' : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.matching (faces c w) with
  | none=>simp [hk'] at hit
  | some p=>
    obtain ⟨positive,paths⟩:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.found hk'
    cases back
    · exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes T p positive paths
    · exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes_measurements (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.measurements T) M.diagram.radius_nonneg
        (M.diagram.rho_lt.trans radius_lt_upperRadius).le p positive paths

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit
