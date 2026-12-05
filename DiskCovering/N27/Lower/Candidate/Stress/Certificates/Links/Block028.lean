module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block027
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block016
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block017
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block019
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block021

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1133 : Interval.Bounds := sb117
theorem range1133 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1133 (v1133 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1132 z hz)

abbrev b1136 : Interval.Bounds := sb235
theorem range1136 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1136 (v1136 z) :=
  Interval.mul (SC021.sound 4) (range10 z hz) (range953 z hz)

abbrev b1137 : Interval.Bounds := sb235
theorem range1137 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1137 (v1137 z) :=
  Interval.add (SC016.sound 9) (range133 z hz) (range1136 z hz)

abbrev b1138 : Interval.Bounds := sb237
theorem range1138 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1138 (v1138 z) :=
  Interval.mul (SC021.sound 5) (range10 z hz) (range957 z hz)

abbrev b1139 : Interval.Bounds := sb237
theorem range1139 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1139 (v1139 z) :=
  Interval.add (SC021.sound 6) (range133 z hz) (range1138 z hz)

abbrev b1142 : Interval.Bounds := sb239
theorem range1142 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1142 (v1142 z) :=
  Interval.mul (SC021.sound 7) (range10 z hz) (range964 z hz)

abbrev b1143 : Interval.Bounds := sb239
theorem range1143 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1143 (v1143 z) :=
  Interval.add (SC021.sound 8) (range133 z hz) (range1142 z hz)

abbrev b1146 : Interval.Bounds := sb117
theorem range1146 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1146 (v1146 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range970 z hz)

abbrev b1147 : Interval.Bounds := sb117
theorem range1147 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1147 (v1147 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1146 z hz)

abbrev b1150 : Interval.Bounds := sb243
theorem range1150 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1150 (v1150 z) :=
  Interval.mul (SC021.sound 9) (range10 z hz) (range981 z hz)

abbrev b1151 : Interval.Bounds := sb243
theorem range1151 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1151 (v1151 z) :=
  Interval.add (SC021.sound 10) (range133 z hz) (range1150 z hz)

abbrev b1154 : Interval.Bounds := sb117
theorem range1154 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1154 (v1154 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range987 z hz)

abbrev b1155 : Interval.Bounds := sb117
theorem range1155 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1155 (v1155 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1154 z hz)

abbrev b1156 : Interval.Bounds := sb245
theorem range1156 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1156 (v1156 z) :=
  Interval.mul (SC021.sound 11) (range10 z hz) (range990 z hz)

abbrev b1157 : Interval.Bounds := sb245
theorem range1157 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1157 (v1157 z) :=
  Interval.add (SC021.sound 12) (range133 z hz) (range1156 z hz)

abbrev b1158 : Interval.Bounds := sb246
theorem range1158 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1158 (v1158 z) :=
  Interval.mul (SC021.sound 13) (range10 z hz) (range993 z hz)

abbrev b1159 : Interval.Bounds := sb246
theorem range1159 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1159 (v1159 z) :=
  Interval.add (SC017.sound 17) (range133 z hz) (range1158 z hz)

abbrev b1162 : Interval.Bounds := sb117
theorem range1162 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1162 (v1162 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range1055 z hz)

abbrev b1163 : Interval.Bounds := sb117
theorem range1163 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1163 (v1163 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1162 z hz)

abbrev b1164 : Interval.Bounds := sb264
theorem range1164 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1164 (v1164 z) :=
  Interval.mul (SC021.sound 14) (range10 z hz) (range1058 z hz)

abbrev b1165 : Interval.Bounds := sb264
theorem range1165 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1165 (v1165 z) :=
  Interval.add (SC021.sound 15) (range133 z hz) (range1164 z hz)

abbrev b1166 : Interval.Bounds := sb265
theorem range1166 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1166 (v1166 z) :=
  Interval.mul (SC021.sound 16) (range10 z hz) (range1061 z hz)

abbrev b1167 : Interval.Bounds := sb265
theorem range1167 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1167 (v1167 z) :=
  Interval.add (SC019.sound 17) (range133 z hz) (range1166 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
