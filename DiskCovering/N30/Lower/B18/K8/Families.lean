module

public import DiskCovering.N30.Lower.B18.K8.Shapes
public import DiskCovering.N30.Lower.B18.K8.Path
public import DiskCovering.N30.Lower.B18.Caps.Balanced
meta import DiskCovering.N30.Lower.B18.K8.Shapes
meta import DiskCovering.N30.Lower.B18.K8.Path
meta import DiskCovering.N30.Lower.B18.Caps.Balanced

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K8.B18Actual.EightFamilies

open Caps.B18Actual.CapModels DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def center (m : Fin 20) := shapes.getD m.val default
def list (m : Fin 20) (j : Fin 9) (back : Bool) :=
  let f:=faces (center m) (balanced j)
  if back then Caps.B18Actual.CapMirror.faces f else f

private theorem paid : ∀ (m : Fin 20) (j : Fin 9),DiskCovering.N30.Lower.B18.K8.B18Actual.EightPath.check (list m j false)=true := by native_decide
private theorem mount : ∀ (m : Fin 20) (j : Fin 9),
    K10.B18Actual.TenFaceMap.fits (Caps.B18Actual.CapBalanced.frame j) (list m j false)
      (Caps.B18Actual.CapBalanced.assembled (center m) (Caps.B18Actual.CapBalanced.word j))=true := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem at_frame (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : K10.B18Actual.TenFaceMap.Frame) (m : Fin 20) (j : Fin 9) (b : Bool)
    (hit : K10.B18Actual.TenFaceMap.fits q (list m j b) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ hit
  cases b
  · exact DiskCovering.N30.Lower.B18.K8.B18Actual.EightPath.excluded T (paid m j)
  · exact DiskCovering.N30.Lower.B18.K8.B18Actual.EightPath.excluded_reflected T (paid m j)

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (m : Fin 20) (j : Fin 9) (inside : Caps.B18Actual.CapBalanced.originalCenter M P hk x y=Caps.B18Actual.CapBalanced.core (center m))
    (outside : K10.B18Actual.TenOuter.originalWord M P hk whole=Caps.B18Actual.CapBalanced.word j) : False := by
  apply at_frame M P hk whole hb x y hm pair edge (Caps.B18Actual.CapBalanced.frame j) m j false
  unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
  change K10.B18Actual.TenFaceMap.fits _ _ ((Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ _) ∪ _)=true
  rw [inside,outside]
  exact mount m j

end
end DiskCovering.N30.Lower.B18.K8.B18Actual.EightFamilies
