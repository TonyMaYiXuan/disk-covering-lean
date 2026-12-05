module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block003

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b70 : Interval.Bounds := sb70
theorem range70 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b70 (v70 z) :=
  Interval.mul (SC003.sound 0) (range68 z hz) (range69 z hz)

abbrev b71 : Interval.Bounds := sb71
theorem range71 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b71 (v71 z) :=
  Interval.add (SC003.sound 1) (range70 z hz) (range31 z hz)

abbrev b72 : Interval.Bounds := sb72
theorem range72 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b72 (v72 z) :=
  Interval.mul (SC003.sound 2) (range67 z hz) (range62 z hz)

abbrev b73 : Interval.Bounds := sb73
theorem range73 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b73 (v73 z) :=
  Interval.mul (SC003.sound 3) (range72 z hz) (range69 z hz)

abbrev b74 : Interval.Bounds := sb74
theorem range74 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b74 (v74 z) :=
  Interval.neg (SC003.sound 4) (range59 z hz)

abbrev b75 : Interval.Bounds := sb75
theorem range75 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b75 (v75 z) :=
  Interval.add (SC003.sound 5) (range30 z hz) (range74 z hz)

abbrev b76 : Interval.Bounds := sb76
theorem range76 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b76 (v76 z) :=
  Interval.mul (SC003.sound 6) (range4 z hz) (range75 z hz)

abbrev b77 : Interval.Bounds := sb77
theorem range77 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b77 (v77 z) :=
  Interval.add (SC003.sound 7) (range71 z hz) (range76 z hz)

abbrev b78 : Interval.Bounds := sb78
theorem range78 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b78 (v78 z) :=
  Interval.neg (SC003.sound 8) (range73 z hz)

abbrev b79 : Interval.Bounds := sb79
theorem range79 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b79 (v79 z) :=
  Interval.neg (SC003.sound 9) (range36 z hz)

abbrev b80 : Interval.Bounds := sb80
theorem range80 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b80 (v80 z) :=
  Interval.add (SC003.sound 10) (range58 z hz) (range79 z hz)

abbrev b81 : Interval.Bounds := sb81
theorem range81 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b81 (v81 z) :=
  Interval.mul (SC003.sound 11) (range4 z hz) (range80 z hz)

abbrev b82 : Interval.Bounds := sb82
theorem range82 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b82 (v82 z) :=
  Interval.add (SC003.sound 12) (range78 z hz) (range81 z hz)

abbrev b83 : Interval.Bounds := sb83
theorem range83 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b83 (v83 z) :=
  Interval.mul (SC003.sound 13) (range4 z hz) (range40 z hz)

abbrev b84 : Interval.Bounds := sb84
theorem range84 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b84 (v84 z) :=
  Interval.mul (SC003.sound 14) (range4 z hz) (range20 z hz)

abbrev b85 : Interval.Bounds := sb85
theorem range85 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b85 (v85 z) :=
  Interval.mul (SC003.sound 15) (range4 z hz) (range30 z hz)

abbrev b86 : Interval.Bounds := sb86
theorem range86 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b86 (v86 z) :=
  Interval.mul (SC003.sound 16) (range4 z hz) (range36 z hz)

abbrev b87 : Interval.Bounds := sb87
theorem range87 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b87 (v87 z) :=
  Interval.mul (SC003.sound 17) (range4 z hz) (range21 z hz)

abbrev b88 : Interval.Bounds := sb88
theorem range88 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b88 (v88 z) :=
  Interval.mul (SC003.sound 18) (range77 z hz) (range71 z hz)

abbrev b89 : Interval.Bounds := sb89
theorem range89 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b89 (v89 z) :=
  Interval.mul (SC003.sound 19) (range12 z hz) (range82 z hz)

abbrev b90 : Interval.Bounds := sb90
theorem range90 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b90 (v90 z) :=
  Interval.mul (SC003.sound 20) (range89 z hz) (range78 z hz)

abbrev b91 : Interval.Bounds := sb91
theorem range91 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b91 (v91 z) :=
  Interval.add (SC003.sound 21) (range88 z hz) (range90 z hz)

abbrev b92 : Interval.Bounds := sb92
theorem range92 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b92 (v92 z) :=
  Interval.mul (SC003.sound 22) (range16 z hz) (range91 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
