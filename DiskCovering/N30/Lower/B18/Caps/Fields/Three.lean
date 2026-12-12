module

public import DiskCovering.N30.Lower.B18.Caps.Fields.ThreeData
meta import DiskCovering.N30.Lower.B18.Caps.Fields.ThreeData

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapFieldThree

theorem count : bank.size=93:=by native_decide

def original (i : Fin 93) := bank[i.cast count.symm]

open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (i : Fin 93) (w : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.Cut) (on : w∈DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.inputs (original i).pattern)
    (center : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core (original i).pattern.center)
    (outer : K10.B18Actual.TenOuter.originalWord M P hk whole=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word w) : False :=
  DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.excluded M P hk whole hb x y hm pair edge _ _ (original i).complete w on center outer

include hb in
theorem at_frame (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (i : Fin 93) (w : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.Cut) (on : w∈DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.inputs (original i).pattern)
    (q : K10.B18Actual.TenFaceMap.Frame) (back : Bool)
    (actual : K10.B18Actual.TenFaceMap.fits q (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows (original i).pattern.center w back)
      (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False :=
  DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.at_frame M P hk whole hb x y hm pair edge _ _ (original i).complete w on q back actual

end
end DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapFieldThree
