module

public import DiskCovering.N30.Lower.B18.Tail.Bank
public import DiskCovering.N30.Lower.B18.Caps.Mirror

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Tail.B18Actual.TailExit
open Root (radius_lt_upperRadius)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def faces (i : Fin 1122) (back : Bool) :=
  if back then Caps.B18Actual.CapMirror.faces (DiskCovering.N30.Lower.B18.Tail.B18Actual.TailRows.faces i.val) else DiskCovering.N30.Lower.B18.Tail.B18Actual.TailRows.faces i.val

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
/-- An arbitrary terminal is paid by its own positive sparse small price on
the actual original diagram, for either choice of orientation. -/
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (i : Fin 1122) (q : K10.B18Actual.TenFaceMap.Frame) (back : Bool)
    (actual : K10.B18Actual.TenFaceMap.fits q (faces i back) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
  obtain ⟨fee,legs⟩:=DiskCovering.N30.Lower.B18.Tail.B18Actual.TailBank.valid i
  cases back
  · exact Caps.B18Actual.CapRodPrice.excludes T _ fee legs
  · exact Caps.B18Actual.CapRodPrice.excludes_measurements (Caps.B18Actual.CapMirror.measurements T) M.diagram.radius_nonneg
      (M.diagram.rho_lt.trans radius_lt_upperRadius).le _ fee legs

end
end DiskCovering.N30.Lower.B18.Tail.B18Actual.TailExit
