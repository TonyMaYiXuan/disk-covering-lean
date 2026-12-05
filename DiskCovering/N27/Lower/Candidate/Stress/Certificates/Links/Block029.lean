module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block028
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block011
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block012
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block021
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block022

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1168 : Interval.Bounds := sb117
theorem range1168 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1168 (v1168 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range1065 z hz)

abbrev b1169 : Interval.Bounds := sb117
theorem range1169 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1169 (v1169 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1168 z hz)

abbrev b1170 : Interval.Bounds := sb266
theorem range1170 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1170 (v1170 z) :=
  Interval.mul (SC021.sound 17) (range10 z hz) (range1068 z hz)

abbrev b1171 : Interval.Bounds := sb266
theorem range1171 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1171 (v1171 z) :=
  Interval.add (SC021.sound 18) (range133 z hz) (range1170 z hz)

abbrev b1172 : Interval.Bounds := sb267
theorem range1172 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1172 (v1172 z) :=
  Interval.mul (SC021.sound 19) (range10 z hz) (range1071 z hz)

abbrev b1173 : Interval.Bounds := sb267
theorem range1173 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1173 (v1173 z) :=
  Interval.add (SC020.sound 0) (range133 z hz) (range1172 z hz)

abbrev b1174 : Interval.Bounds := sb185
theorem range1174 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1174 (v1174 z) :=
  Interval.mul (SC021.sound 20) (range10 z hz) (range811 z hz)

abbrev b1175 : Interval.Bounds := sb185
theorem range1175 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1175 (v1175 z) :=
  Interval.add (SC021.sound 21) (range133 z hz) (range1174 z hz)

abbrev b1176 : Interval.Bounds := sb117
theorem range1176 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1176 (v1176 z) :=
  Interval.mul (SC021.sound 22) (range735 z hz) (range770 z hz)

abbrev b1177 : Interval.Bounds := sb185
theorem range1177 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1177 (v1177 z) :=
  Interval.add (SC011.sound 22) (range1175 z hz) (range1176 z hz)

abbrev b1181 : Interval.Bounds := sb117
theorem range1181 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1181 (v1181 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range817 z hz)

abbrev b1182 : Interval.Bounds := sb117
theorem range1182 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1182 (v1182 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1181 z hz)

abbrev b1183 : Interval.Bounds := sb117
theorem range1183 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1183 (v1183 z) :=
  Interval.add (SC005.sound 4) (range1182 z hz) (range1176 z hz)

abbrev b1186 : Interval.Bounds := sb176
theorem range1186 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1186 (v1186 z) :=
  Interval.mul (SC021.sound 23) (range735 z hz) (range776 z hz)

abbrev b1187 : Interval.Bounds := sb176
theorem range1187 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1187 (v1187 z) :=
  Interval.add (SC010.sound 22) (range1182 z hz) (range1186 z hz)

abbrev b1188 : Interval.Bounds := sb173
theorem range1188 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1188 (v1188 z) :=
  Interval.mul (SC022.sound 0) (range735 z hz) (range779 z hz)

abbrev b1189 : Interval.Bounds := sb173
theorem range1189 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1189 (v1189 z) :=
  Interval.add (SC022.sound 1) (range1182 z hz) (range1188 z hz)

abbrev b1190 : Interval.Bounds := sb174
theorem range1190 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1190 (v1190 z) :=
  Interval.mul (SC022.sound 2) (range735 z hz) (range782 z hz)

abbrev b1191 : Interval.Bounds := sb174
theorem range1191 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1191 (v1191 z) :=
  Interval.add (SC010.sound 17) (range1182 z hz) (range1190 z hz)

abbrev b1192 : Interval.Bounds := sb187
theorem range1192 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1192 (v1192 z) :=
  Interval.mul (SC022.sound 3) (range10 z hz) (range820 z hz)

abbrev b1193 : Interval.Bounds := sb187
theorem range1193 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1193 (v1193 z) :=
  Interval.add (SC022.sound 4) (range133 z hz) (range1192 z hz)

abbrev b1194 : Interval.Bounds := sb187
theorem range1194 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1194 (v1194 z) :=
  Interval.add (SC012.sound 4) (range1193 z hz) (range1176 z hz)

abbrev b1202 : Interval.Bounds := sb117
theorem range1202 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1202 (v1202 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range830 z hz)

abbrev b1203 : Interval.Bounds := sb117
theorem range1203 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1203 (v1203 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1202 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
