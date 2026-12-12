module

public import DiskCovering.N6.Upper.Circuit.Functions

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
  (Exact.Interval.subset (by decide +kernel : CheckSubset b0 ub0) (range0 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b1 ub1) (range1 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b2 ub2) (range2 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b13 ub3) (range13 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b17 ub4) (range17 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b23 ub5) (range23 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b27 ub6) (range27 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b41 ub7) (range41 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b42 ub8) (range42 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b52 ub9) (range52 p hp)),
  (Exact.Interval.subset (by decide +kernel : CheckSubset b56 ub10) (range56 p hp))
] nodes [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
  12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
  36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
  60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
  72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83,
  84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
  96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
  108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
  120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131,
  132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
  144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155,
  156, 157, 158, 159
]

end DiskCovering.N6.Upper.Circuit.Ranges.UpperCircuit
