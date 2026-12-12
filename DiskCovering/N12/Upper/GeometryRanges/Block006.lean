module

public import DiskCovering.N12.Upper.GeometryRanges.Block005

@[expose] public section

namespace DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
open DiskCovering.N12.Upper.GeometryBounds
open Root (Params RootBox)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG
noncomputable section

arithmetic_dag_ranges f range b (x : Params) (hx : RootBox x)
  at x inputs [hx 0,hx 1,hx 2,hx 3,hx 4,hx 5,hx 6]
  nodes [384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447]

end
end DiskCovering.N12.Upper.GeometryRanges.GeometryBounds
