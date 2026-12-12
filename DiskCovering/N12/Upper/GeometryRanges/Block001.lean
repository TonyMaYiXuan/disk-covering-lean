module

public import DiskCovering.N12.Upper.GeometryRanges.Block000

@[expose] public section

namespace DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
open DiskCovering.N12.Upper.GeometryBounds
open Root (Params RootBox)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG
noncomputable section

arithmetic_dag_ranges f range b (x : Params) (hx : RootBox x)
  at x inputs [hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6]
  nodes [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]

end
end DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
