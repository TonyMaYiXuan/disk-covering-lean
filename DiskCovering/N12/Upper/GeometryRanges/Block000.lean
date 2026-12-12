module

public import DiskCovering.N12.Upper.GeometryData

@[expose] public section

namespace DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
open DiskCovering.N12.Upper.GeometryBounds
open Root (Params RootBox)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG
noncomputable section

arithmetic_dag_ranges f range b (x : Params) (hx : RootBox x)
  at x inputs [hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6]
  nodes [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]

end
end DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
