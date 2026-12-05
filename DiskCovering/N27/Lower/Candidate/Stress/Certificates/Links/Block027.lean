module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block026
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block014
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block021

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1096 : Interval.Bounds := sb209
theorem range1096 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1096 (v1096 z) :=
  Interval.mul (SC020.sound 14) (range10 z hz) (range877 z hz)

abbrev b1097 : Interval.Bounds := sb209
theorem range1097 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1097 (v1097 z) :=
  Interval.add (SC020.sound 15) (range133 z hz) (range1096 z hz)

abbrev b1100 : Interval.Bounds := sb117
theorem range1100 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1100 (v1100 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range885 z hz)

abbrev b1101 : Interval.Bounds := sb117
theorem range1101 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1101 (v1101 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1100 z hz)

abbrev b1104 : Interval.Bounds := sb213
theorem range1104 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1104 (v1104 z) :=
  Interval.mul (SC020.sound 16) (range10 z hz) (range891 z hz)

abbrev b1105 : Interval.Bounds := sb213
theorem range1105 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1105 (v1105 z) :=
  Interval.add (SC014.sound 10) (range133 z hz) (range1104 z hz)

abbrev b1106 : Interval.Bounds := sb216
theorem range1106 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1106 (v1106 z) :=
  Interval.mul (SC020.sound 17) (range10 z hz) (range895 z hz)

abbrev b1107 : Interval.Bounds := sb216
theorem range1107 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1107 (v1107 z) :=
  Interval.add (SC020.sound 18) (range133 z hz) (range1106 z hz)

abbrev b1110 : Interval.Bounds := sb117
theorem range1110 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1110 (v1110 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range906 z hz)

abbrev b1111 : Interval.Bounds := sb117
theorem range1111 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1111 (v1111 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1110 z hz)

abbrev b1114 : Interval.Bounds := sb222
theorem range1114 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1114 (v1114 z) :=
  Interval.mul (SC020.sound 19) (range10 z hz) (range913 z hz)

abbrev b1115 : Interval.Bounds := sb222
theorem range1115 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1115 (v1115 z) :=
  Interval.add (SC020.sound 20) (range133 z hz) (range1114 z hz)

abbrev b1118 : Interval.Bounds := sb117
theorem range1118 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1118 (v1118 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range919 z hz)

abbrev b1119 : Interval.Bounds := sb117
theorem range1119 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1119 (v1119 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1118 z hz)

abbrev b1120 : Interval.Bounds := sb224
theorem range1120 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1120 (v1120 z) :=
  Interval.mul (SC020.sound 21) (range10 z hz) (range922 z hz)

abbrev b1121 : Interval.Bounds := sb224
theorem range1121 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1121 (v1121 z) :=
  Interval.add (SC020.sound 22) (range133 z hz) (range1120 z hz)

abbrev b1122 : Interval.Bounds := sb225
theorem range1122 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1122 (v1122 z) :=
  Interval.mul (SC021.sound 0) (range10 z hz) (range925 z hz)

abbrev b1123 : Interval.Bounds := sb225
theorem range1123 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1123 (v1123 z) :=
  Interval.add (SC021.sound 1) (range133 z hz) (range1122 z hz)

abbrev b1126 : Interval.Bounds := sb117
theorem range1126 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1126 (v1126 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range936 z hz)

abbrev b1127 : Interval.Bounds := sb117
theorem range1127 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1127 (v1127 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1126 z hz)

abbrev b1128 : Interval.Bounds := sb231
theorem range1128 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1128 (v1128 z) :=
  Interval.mul (SC021.sound 2) (range10 z hz) (range940 z hz)

abbrev b1129 : Interval.Bounds := sb231
theorem range1129 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1129 (v1129 z) :=
  Interval.add (SC021.sound 3) (range133 z hz) (range1128 z hz)

abbrev b1132 : Interval.Bounds := sb117
theorem range1132 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1132 (v1132 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range947 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
