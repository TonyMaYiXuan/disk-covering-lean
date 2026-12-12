module

public import DiskCovering.N12.Upper.GeometryRanges.Block003

@[expose] public section

namespace DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
open DiskCovering.N12.Upper.GeometryBounds
open Root (Params RootBox)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG
noncomputable section

arithmetic_dag_ranges f range b (x : Params) (hx : RootBox x)
  at x inputs [hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6]
  nodes [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319]

end
end DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
