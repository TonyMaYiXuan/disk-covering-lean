module

public import DiskCovering.N19.Lower.Residual.EmptyHalfData
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block000
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block001
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block000
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨0, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0000⟩, -- case0000
  ⟨0, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0000⟩, -- case0001
  ⟨1, 1, .bounds ⟨GramData.Hexagon.Block000.half0003, GramData.Hexagon.Block000.half0003Geometry, HalfGeometryData.Hexagon.Block000.half0003, HalfGeometryData.Hexagon.Block000.half0003Plan⟩ ⟨GramData.Hexagon.Block000.half0004, GramData.Hexagon.Block000.half0004Geometry, HalfGeometryData.Hexagon.Block000.half0004, HalfGeometryData.Hexagon.Block000.half0004Plan⟩⟩, -- case0002
  ⟨1, 2, .bounds ⟨GramData.Hexagon.Block000.half0003, GramData.Hexagon.Block000.half0003Geometry, HalfGeometryData.Hexagon.Block000.half0003, HalfGeometryData.Hexagon.Block000.half0003Plan⟩ ⟨GramData.Hexagon.Block000.half0005, GramData.Hexagon.Block000.half0005Geometry, HalfGeometryData.Hexagon.Block000.half0005, HalfGeometryData.Hexagon.Block000.half0005Plan⟩⟩, -- case0003
  ⟨2, 1, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0006⟩, -- case0004
  ⟨2, 2, .empty DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0006⟩, -- case0005
  ⟨3, 1, .bounds ⟨GramData.Hexagon.Block000.half0009, GramData.Hexagon.Block000.half0009Geometry, HalfGeometryData.Hexagon.Block000.half0009, HalfGeometryData.Hexagon.Block000.half0009Plan⟩ ⟨GramData.Hexagon.Block000.half0010, GramData.Hexagon.Block000.half0010Geometry, HalfGeometryData.Hexagon.Block000.half0010, HalfGeometryData.Hexagon.Block000.half0010Plan⟩⟩, -- case0006
  ⟨3, 2, .bounds ⟨GramData.Hexagon.Block000.half0009, GramData.Hexagon.Block000.half0009Geometry, HalfGeometryData.Hexagon.Block000.half0009, HalfGeometryData.Hexagon.Block000.half0009Plan⟩ ⟨GramData.Hexagon.Block000.half0011, GramData.Hexagon.Block000.half0011Geometry, HalfGeometryData.Hexagon.Block000.half0011, HalfGeometryData.Hexagon.Block000.half0011Plan⟩⟩, -- case0007
  ⟨4, 1, .bounds ⟨GramData.Hexagon.Block000.half0012, GramData.Hexagon.Block000.half0012Geometry, HalfGeometryData.Hexagon.Block000.half0012, HalfGeometryData.Hexagon.Block000.half0012Plan⟩ ⟨GramData.Hexagon.Block000.half0013, GramData.Hexagon.Block000.half0013Geometry, HalfGeometryData.Hexagon.Block000.half0013, HalfGeometryData.Hexagon.Block000.half0013Plan⟩⟩, -- case0008
  ⟨4, 2, .bounds ⟨GramData.Hexagon.Block000.half0012, GramData.Hexagon.Block000.half0012Geometry, HalfGeometryData.Hexagon.Block000.half0012, HalfGeometryData.Hexagon.Block000.half0012Plan⟩ ⟨GramData.Hexagon.Block000.half0014, GramData.Hexagon.Block000.half0014Geometry, HalfGeometryData.Hexagon.Block000.half0014, HalfGeometryData.Hexagon.Block000.half0014Plan⟩⟩, -- case0009
  ⟨5, 1, .bounds ⟨GramData.Hexagon.Block000.half0015, GramData.Hexagon.Block000.half0015Geometry, HalfGeometryData.Hexagon.Block000.half0015, HalfGeometryData.Hexagon.Block000.half0015Plan⟩ ⟨GramData.Hexagon.Block000.half0016, GramData.Hexagon.Block000.half0016Geometry, HalfGeometryData.Hexagon.Block000.half0016, HalfGeometryData.Hexagon.Block000.half0016Plan⟩⟩, -- case0010
  ⟨5, 2, .bounds ⟨GramData.Hexagon.Block000.half0015, GramData.Hexagon.Block000.half0015Geometry, HalfGeometryData.Hexagon.Block000.half0015, HalfGeometryData.Hexagon.Block000.half0015Plan⟩ ⟨GramData.Hexagon.Block000.half0017, GramData.Hexagon.Block000.half0017Geometry, HalfGeometryData.Hexagon.Block000.half0017, HalfGeometryData.Hexagon.Block000.half0017Plan⟩⟩, -- case0011
  ⟨6, 1, .bounds ⟨GramData.Hexagon.Block000.half0018, GramData.Hexagon.Block000.half0018Geometry, HalfGeometryData.Hexagon.Block000.half0018, HalfGeometryData.Hexagon.Block000.half0018Plan⟩ ⟨GramData.Hexagon.Block000.half0019, GramData.Hexagon.Block000.half0019Geometry, HalfGeometryData.Hexagon.Block000.half0019, HalfGeometryData.Hexagon.Block000.half0019Plan⟩⟩, -- case0012
  ⟨6, 2, .bounds ⟨GramData.Hexagon.Block000.half0018, GramData.Hexagon.Block000.half0018Geometry, HalfGeometryData.Hexagon.Block000.half0018, HalfGeometryData.Hexagon.Block000.half0018Plan⟩ ⟨GramData.Hexagon.Block000.half0020, GramData.Hexagon.Block000.half0020Geometry, HalfGeometryData.Hexagon.Block000.half0020, HalfGeometryData.Hexagon.Block000.half0020Plan⟩⟩, -- case0013
  ⟨7, 1, .bounds ⟨GramData.Hexagon.Block000.half0021, GramData.Hexagon.Block000.half0021Geometry, HalfGeometryData.Hexagon.Block000.half0021, HalfGeometryData.Hexagon.Block000.half0021Plan⟩ ⟨GramData.Hexagon.Block001.half0022, GramData.Hexagon.Block001.half0022Geometry, HalfGeometryData.Hexagon.Block001.half0022, HalfGeometryData.Hexagon.Block001.half0022Plan⟩⟩, -- case0014
  ⟨7, 2, .bounds ⟨GramData.Hexagon.Block000.half0021, GramData.Hexagon.Block000.half0021Geometry, HalfGeometryData.Hexagon.Block000.half0021, HalfGeometryData.Hexagon.Block000.half0021Plan⟩ ⟨GramData.Hexagon.Block001.half0023, GramData.Hexagon.Block001.half0023Geometry, HalfGeometryData.Hexagon.Block001.half0023, HalfGeometryData.Hexagon.Block001.half0023Plan⟩⟩ -- case0015
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0000_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0000_role_check,
    GramData.Hexagon.Block000.half0003_check, GramData.Hexagon.Block000.half0003_role_check,
    HalfGeometryData.Hexagon.Block000.half0003_check, HalfGeometryData.Hexagon.Block000.half0003_plan_check,
    GramData.Hexagon.Block000.half0004_check, GramData.Hexagon.Block000.half0004_role_check,
    HalfGeometryData.Hexagon.Block000.half0004_check, HalfGeometryData.Hexagon.Block000.half0004_plan_check,
    GramData.Hexagon.Block000.half0005_check, GramData.Hexagon.Block000.half0005_role_check,
    HalfGeometryData.Hexagon.Block000.half0005_check, HalfGeometryData.Hexagon.Block000.half0005_plan_check,
    DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0006_check, DiskCovering.N19.Lower.Residual.Hexagon.EmptyHalfData.empty0006_role_check,
    GramData.Hexagon.Block000.half0009_check, GramData.Hexagon.Block000.half0009_role_check,
    HalfGeometryData.Hexagon.Block000.half0009_check, HalfGeometryData.Hexagon.Block000.half0009_plan_check,
    GramData.Hexagon.Block000.half0010_check, GramData.Hexagon.Block000.half0010_role_check,
    HalfGeometryData.Hexagon.Block000.half0010_check, HalfGeometryData.Hexagon.Block000.half0010_plan_check,
    GramData.Hexagon.Block000.half0011_check, GramData.Hexagon.Block000.half0011_role_check,
    HalfGeometryData.Hexagon.Block000.half0011_check, HalfGeometryData.Hexagon.Block000.half0011_plan_check,
    GramData.Hexagon.Block000.half0012_check, GramData.Hexagon.Block000.half0012_role_check,
    HalfGeometryData.Hexagon.Block000.half0012_check, HalfGeometryData.Hexagon.Block000.half0012_plan_check,
    GramData.Hexagon.Block000.half0013_check, GramData.Hexagon.Block000.half0013_role_check,
    HalfGeometryData.Hexagon.Block000.half0013_check, HalfGeometryData.Hexagon.Block000.half0013_plan_check,
    GramData.Hexagon.Block000.half0014_check, GramData.Hexagon.Block000.half0014_role_check,
    HalfGeometryData.Hexagon.Block000.half0014_check, HalfGeometryData.Hexagon.Block000.half0014_plan_check,
    GramData.Hexagon.Block000.half0015_check, GramData.Hexagon.Block000.half0015_role_check,
    HalfGeometryData.Hexagon.Block000.half0015_check, HalfGeometryData.Hexagon.Block000.half0015_plan_check,
    GramData.Hexagon.Block000.half0016_check, GramData.Hexagon.Block000.half0016_role_check,
    HalfGeometryData.Hexagon.Block000.half0016_check, HalfGeometryData.Hexagon.Block000.half0016_plan_check,
    GramData.Hexagon.Block000.half0017_check, GramData.Hexagon.Block000.half0017_role_check,
    HalfGeometryData.Hexagon.Block000.half0017_check, HalfGeometryData.Hexagon.Block000.half0017_plan_check,
    GramData.Hexagon.Block000.half0018_check, GramData.Hexagon.Block000.half0018_role_check,
    HalfGeometryData.Hexagon.Block000.half0018_check, HalfGeometryData.Hexagon.Block000.half0018_plan_check,
    GramData.Hexagon.Block000.half0019_check, GramData.Hexagon.Block000.half0019_role_check,
    HalfGeometryData.Hexagon.Block000.half0019_check, HalfGeometryData.Hexagon.Block000.half0019_plan_check,
    GramData.Hexagon.Block000.half0020_check, GramData.Hexagon.Block000.half0020_role_check,
    HalfGeometryData.Hexagon.Block000.half0020_check, HalfGeometryData.Hexagon.Block000.half0020_plan_check,
    GramData.Hexagon.Block000.half0021_check, GramData.Hexagon.Block000.half0021_role_check,
    HalfGeometryData.Hexagon.Block000.half0021_check, HalfGeometryData.Hexagon.Block000.half0021_plan_check,
    GramData.Hexagon.Block001.half0022_check, GramData.Hexagon.Block001.half0022_role_check,
    HalfGeometryData.Hexagon.Block001.half0022_check, HalfGeometryData.Hexagon.Block001.half0022_plan_check,
    GramData.Hexagon.Block001.half0023_check, GramData.Hexagon.Block001.half0023_role_check,
    HalfGeometryData.Hexagon.Block001.half0023_check, HalfGeometryData.Hexagon.Block001.half0023_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block000
