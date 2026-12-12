module

public import DiskCovering.N12.Upper.GeometryRanges.Block006

@[expose] public section

namespace DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
open DiskCovering.N12.Upper.GeometryBounds
open Root (Params RootBox)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG
noncomputable section

arithmetic_dag_ranges f range b (x : Params) (hx : RootBox x)
  at x inputs [hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6]
  nodes [448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463]

end
end DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
