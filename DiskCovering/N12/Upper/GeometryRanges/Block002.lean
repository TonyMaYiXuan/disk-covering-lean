module

public import DiskCovering.N12.Upper.GeometryRanges.Block001

@[expose] public section

namespace DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
open DiskCovering.N12.Upper.GeometryBounds
open Root (Params RootBox)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG
noncomputable section

arithmetic_dag_ranges f range b (x : Params) (hx : RootBox x)
  at x inputs [hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6]
  nodes [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191]

end
end DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
