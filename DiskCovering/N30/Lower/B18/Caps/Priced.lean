module

public import DiskCovering.N30.Lower.B18.Caps.Bank
public import DiskCovering.N30.Lower.B18.Caps.Mirror

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPriced
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

/-- A cut is read in the actual disk: the two cap roots, actual shell offset and
actual owner offset must account for each of the forty original triangles. -/
def Matches (q : K10.B18Actual.TenFaceMap.Frame) (m : Fin 28) (j : Fin 9) :=
  K10.B18Actual.TenFaceMap.fits q (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.faces (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.family m).center (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.balanced j))
    (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : K10.B18Actual.TenFaceMap.Frame) (m : Fin 28) (j : Fin 9) (actual : Matches M P hk whole x y q m j) :
    False := by
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
  have pass:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.all_ears m j
  unfold DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.paid at pass
  obtain ⟨inRange,legs⟩:=Bool.and_eq_true_iff.mp pass
  exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes T _ (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.valid _ (of_decide_eq_true inRange)) legs

include hb in
/-- The exact same packet also pays the other orientation. Its original pin
between owners j and j+1 becomes pin -j-1 of the reflected layout. -/
theorem excluded_reflected (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) (q : K10.B18Actual.TenFaceMap.Frame) (m : Fin 28) (j : Fin 9)
    (actual : K10.B18Actual.TenFaceMap.fits q (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces
        (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.faces (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.family m).center (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.balanced j)))
      (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
  have pass:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.all_ears m j
  unfold DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.paid at pass
  obtain ⟨inRange,legs⟩:=Bool.and_eq_true_iff.mp pass
  exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes_measurements (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.measurements T) M.diagram.radius_nonneg
    (M.diagram.rho_lt.trans radius_lt_upperRadius).le _ (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.valid _ (of_decide_eq_true inRange)) legs

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPriced
