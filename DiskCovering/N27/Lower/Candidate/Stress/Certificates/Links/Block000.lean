module

public import DiskCovering.N27.Lower.Candidate.Stress.StressCircuit
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block000

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b0 : Interval.Bounds := sb0
theorem range0 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b0 (v0 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 0) b0) (hz 0)

abbrev b1 : Interval.Bounds := sb1
theorem range1 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1 (v1 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 1) b1) (hz 1)

abbrev b2 : Interval.Bounds := sb2
theorem range2 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b2 (v2 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 2) b2) (hz 2)

abbrev b3 : Interval.Bounds := sb3
theorem range3 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b3 (v3 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 3) b3) (hz 3)

abbrev b4 : Interval.Bounds := sb4
theorem range4 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b4 (v4 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 4) b4) (hz 4)

abbrev b5 : Interval.Bounds := sb5
theorem range5 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b5 (v5 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 5) b5) (hz 5)

abbrev b6 : Interval.Bounds := sb6
theorem range6 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b6 (v6 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 6) b6) (hz 6)

abbrev b7 : Interval.Bounds := sb7
theorem range7 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b7 (v7 z) :=
  Interval.subset (by decide +kernel : Interval.CheckSubset (Root.inputBounds 7) b7) (hz 7)

abbrev b8 : Interval.Bounds := sb8
theorem range8 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b8 (v8 z) :=
  Interval.mul (SC000.sound 8) (range0 z hz) (range0 z hz)

abbrev b9 : Interval.Bounds := sb9
theorem range9 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b9 (v9 z) :=
  Interval.add (SC000.sound 9) (range8 z hz) (range0 z hz)

abbrev b10 : Interval.Bounds := sb10
theorem range10 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b10 (v10 z) :=
  Interval.subset (SC000.sound 10) (Interval.constant (1 : ℚ))

abbrev b11 : Interval.Bounds := sb11
theorem range11 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b11 (v11 z) :=
  Interval.add (SC000.sound 11) (range9 z hz) (range10 z hz)

abbrev b12 : Interval.Bounds := sb12
theorem range12 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b12 (v12 z) :=
  Interval.subset (SC000.sound 12) (Interval.constant (3 : ℚ))

abbrev b13 : Interval.Bounds := sb13
theorem range13 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b13 (v13 z) :=
  Interval.mul (SC000.sound 13) (range12 z hz) (range1 z hz)

abbrev b14 : Interval.Bounds := sb14
theorem range14 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b14 (v14 z) :=
  Interval.mul (SC000.sound 14) (range13 z hz) (range1 z hz)

abbrev b15 : Interval.Bounds := sb15
theorem range15 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b15 (v15 z) :=
  Interval.add (SC000.sound 15) (range10 z hz) (range14 z hz)

abbrev b16 : Interval.Bounds := sb16
theorem range16 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b16 (v16 z) :=
  Interval.subset (SC000.sound 16) (Interval.constant (2 : ℚ))

abbrev b17 : Interval.Bounds := sb17
theorem range17 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b17 (v17 z) :=
  Interval.add (SC000.sound 17) (range0 z hz) (range16 z hz)

abbrev b18 : Interval.Bounds := sb18
theorem range18 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b18 (v18 z) :=
  Interval.mul (SC000.sound 18) (range0 z hz) (range17 z hz)

abbrev b19 : Interval.Bounds := sb19
theorem range19 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b19 (v19 z) :=
  Interval.inv (SC000.sound 19) (range11 z hz)

abbrev b20 : Interval.Bounds := sb20
theorem range20 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b20 (v20 z) :=
  Interval.mul (SC000.sound 20) (range18 z hz) (range19 z hz)

abbrev b21 : Interval.Bounds := sb21
theorem range21 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b21 (v21 z) :=
  Interval.mul (SC000.sound 21) (range17 z hz) (range19 z hz)

abbrev b22 : Interval.Bounds := sb22
theorem range22 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b22 (v22 z) :=
  Interval.neg (SC000.sound 22) (range20 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
