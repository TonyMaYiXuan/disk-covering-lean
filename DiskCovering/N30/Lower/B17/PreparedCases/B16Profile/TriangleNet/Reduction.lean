module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.LastMother
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Exit
public import DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.CoreBands

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile (last_mother)
open DiskCovering.N30.Lower.Classification (StrictModel)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

inductive Mother : Prop where
  | bare (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center) (free : shellTriangles M.diagram=∅)
      (w : Fin M.diagram.m) (marked : w∈t.val) (seven : (neighbors M.diagram.center w).card=7)
      (other : ∀ v∈t.val,v≠w → (neighbors M.diagram.center v).card=6)
  | tipped (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center) (one : (shellTriangles M.diagram).card=1)
      (six : ∀ v∈t.val,(neighbors M.diagram.center v).card=6)

theorem physical_mother (hn : M.diagram.m=29) (hb : M.diagram.B=16) : Mother M := by
  cases last_mother M hn hb with
  | path x y z xz deep xy yz no _ _ =>
    exact (PathNet.Path.Classification.SixteenProfile.path_excluded M hn hb deep xz xy yz no).elim
  | triangle667 t deep free w hw sev rest => exact Mother.bare (M:=M) t deep free w hw sev rest
  | triangle666 t deep one six => exact Mother.tipped (M:=M) t deep one six

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
