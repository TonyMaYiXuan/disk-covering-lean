module

public import DiskCovering.N6.Upper.Circuit.Ranges.Block000

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Upper.Circuit.Ranges.UpperCircuit
open DiskCovering.N6.Upper.Circuit.UpperCircuit
open Root (InRootBox)
open Root (Point3)
open Exact.Interval Root.RootCircuit Root.Derivatives.RootCircuit Root.Ranges.RootCircuit
open scoped Exact.Interval.ArithmeticDAG

arithmetic_dag_ranges u upperRange ub (p : Point3) (hp : InRootBox p) at p inputs [
] nodes [
  160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171,
  172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183,
  184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195,
  196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
  220, 221, 222
]

end DiskCovering.N6.Upper.Circuit.Ranges.UpperCircuit
