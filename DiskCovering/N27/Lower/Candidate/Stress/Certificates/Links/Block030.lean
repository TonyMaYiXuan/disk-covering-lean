module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block029
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block012
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block018
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block021
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block022

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1204 : Interval.Bounds := sb165
theorem range1204 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1204 (v1204 z) :=
  Interval.mul (SC022.sound 5) (range735 z hz) (range746 z hz)

abbrev b1205 : Interval.Bounds := sb165
theorem range1205 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1205 (v1205 z) :=
  Interval.add (SC022.sound 6) (range1203 z hz) (range1204 z hz)

abbrev b1208 : Interval.Bounds := sb117
theorem range1208 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1208 (v1208 z) :=
  Interval.mul (SC021.sound 22) (range735 z hz) (range753 z hz)

abbrev b1209 : Interval.Bounds := sb117
theorem range1209 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1209 (v1209 z) :=
  Interval.add (SC005.sound 4) (range1203 z hz) (range1208 z hz)

abbrev b1213 : Interval.Bounds := sb192
theorem range1213 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1213 (v1213 z) :=
  Interval.mul (SC022.sound 7) (range10 z hz) (range836 z hz)

abbrev b1214 : Interval.Bounds := sb192
theorem range1214 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1214 (v1214 z) :=
  Interval.add (SC012.sound 15) (range133 z hz) (range1213 z hz)

abbrev b1215 : Interval.Bounds := sb192
theorem range1215 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1215 (v1215 z) :=
  Interval.add (SC012.sound 16) (range1214 z hz) (range1208 z hz)

abbrev b1216 : Interval.Bounds := sb162
theorem range1216 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1216 (v1216 z) :=
  Interval.mul (SC022.sound 8) (range735 z hz) (range756 z hz)

abbrev b1217 : Interval.Bounds := sb162
theorem range1217 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1217 (v1217 z) :=
  Interval.add (SC022.sound 9) (range1203 z hz) (range1216 z hz)

abbrev b1218 : Interval.Bounds := sb164
theorem range1218 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1218 (v1218 z) :=
  Interval.mul (SC022.sound 10) (range735 z hz) (range760 z hz)

abbrev b1219 : Interval.Bounds := sb164
theorem range1219 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1219 (v1219 z) :=
  Interval.add (SC009.sound 22) (range1203 z hz) (range1218 z hz)

abbrev b1220 : Interval.Bounds := sb193
theorem range1220 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1220 (v1220 z) :=
  Interval.mul (SC022.sound 11) (range10 z hz) (range839 z hz)

abbrev b1221 : Interval.Bounds := sb193
theorem range1221 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1221 (v1221 z) :=
  Interval.add (SC022.sound 12) (range133 z hz) (range1220 z hz)

abbrev b1222 : Interval.Bounds := sb193
theorem range1222 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1222 (v1222 z) :=
  Interval.add (SC012.sound 18) (range1221 z hz) (range1208 z hz)

abbrev b1230 : Interval.Bounds := sb117
theorem range1230 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1230 (v1230 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range1000 z hz)

abbrev b1231 : Interval.Bounds := sb117
theorem range1231 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1231 (v1231 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1230 z hz)

abbrev b1232 : Interval.Bounds := sb165
theorem range1232 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1232 (v1232 z) :=
  Interval.add (SC022.sound 6) (range1231 z hz) (range1204 z hz)

abbrev b1234 : Interval.Bounds := sb249
theorem range1234 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1234 (v1234 z) :=
  Interval.mul (SC022.sound 13) (range10 z hz) (range1003 z hz)

abbrev b1235 : Interval.Bounds := sb249
theorem range1235 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1235 (v1235 z) :=
  Interval.add (SC022.sound 14) (range133 z hz) (range1234 z hz)

abbrev b1236 : Interval.Bounds := sb249
theorem range1236 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1236 (v1236 z) :=
  Interval.add (SC018.sound 0) (range1235 z hz) (range1208 z hz)

abbrev b1237 : Interval.Bounds := sb250
theorem range1237 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1237 (v1237 z) :=
  Interval.mul (SC022.sound 15) (range10 z hz) (range1006 z hz)

abbrev b1238 : Interval.Bounds := sb250
theorem range1238 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1238 (v1238 z) :=
  Interval.add (SC018.sound 2) (range133 z hz) (range1237 z hz)

abbrev b1239 : Interval.Bounds := sb250
theorem range1239 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1239 (v1239 z) :=
  Interval.add (SC018.sound 3) (range1238 z hz) (range1208 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
