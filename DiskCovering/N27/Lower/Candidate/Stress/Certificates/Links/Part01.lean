module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Part00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Part00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1240 v1241 v1242 v1243 v1244 v1245 v1249 v1250 v1251 v1253 v1254 v1255 v1256 v1257 v1258 v1259 v1260 v1261 v1262 v1263 v1264 v1265 v1266 v1267)
open Bounds.Upper.StressChart.Circuit (sb117 sb162 sb164 sb165 sb251 sb255 sb256 sb257 sb258)

abbrev b1240 : Exact.Interval.Bounds := sb117
theorem range1240 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1240 (v1240 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1231 z hz) (range1208 z hz)

abbrev b1241 : Exact.Interval.Bounds := sb162
theorem range1241 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1241 (v1241 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 9) (range1231 z hz) (range1216 z hz)

abbrev b1242 : Exact.Interval.Bounds := sb164
theorem range1242 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1242 (v1242 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 22) (range1231 z hz) (range1218 z hz)

abbrev b1243 : Exact.Interval.Bounds := sb251
theorem range1243 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1243 (v1243 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 16) (range10 z hz) (range1009 z hz)

abbrev b1244 : Exact.Interval.Bounds := sb251
theorem range1244 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1244 (v1244 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 17) (range133 z hz) (range1243 z hz)

abbrev b1245 : Exact.Interval.Bounds := sb251
theorem range1245 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1245 (v1245 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 5) (range1244 z hz) (range1208 z hz)

abbrev b1249 : Exact.Interval.Bounds := sb117
theorem range1249 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1249 (v1249 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range1021 z hz)

abbrev b1250 : Exact.Interval.Bounds := sb117
theorem range1250 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1250 (v1250 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1249 z hz)

abbrev b1251 : Exact.Interval.Bounds := sb165
theorem range1251 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1251 (v1251 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 6) (range1250 z hz) (range1204 z hz)

abbrev b1253 : Exact.Interval.Bounds := sb255
theorem range1253 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1253 (v1253 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 18) (range10 z hz) (range1024 z hz)

abbrev b1254 : Exact.Interval.Bounds := sb255
theorem range1254 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1254 (v1254 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 19) (range133 z hz) (range1253 z hz)

abbrev b1255 : Exact.Interval.Bounds := sb255
theorem range1255 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1255 (v1255 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 16) (range1254 z hz) (range1208 z hz)

abbrev b1256 : Exact.Interval.Bounds := sb256
theorem range1256 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1256 (v1256 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 20) (range10 z hz) (range1027 z hz)

abbrev b1257 : Exact.Interval.Bounds := sb256
theorem range1257 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1257 (v1257 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 18) (range133 z hz) (range1256 z hz)

abbrev b1258 : Exact.Interval.Bounds := sb256
theorem range1258 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1258 (v1258 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 19) (range1257 z hz) (range1208 z hz)

abbrev b1259 : Exact.Interval.Bounds := sb117
theorem range1259 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1259 (v1259 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1250 z hz) (range1208 z hz)

abbrev b1260 : Exact.Interval.Bounds := sb162
theorem range1260 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1260 (v1260 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 9) (range1250 z hz) (range1216 z hz)

abbrev b1261 : Exact.Interval.Bounds := sb164
theorem range1261 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1261 (v1261 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 22) (range1250 z hz) (range1218 z hz)

abbrev b1262 : Exact.Interval.Bounds := sb257
theorem range1262 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1262 (v1262 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 21) (range10 z hz) (range1030 z hz)

abbrev b1263 : Exact.Interval.Bounds := sb257
theorem range1263 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1263 (v1263 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 22) (range133 z hz) (range1262 z hz)

abbrev b1264 : Exact.Interval.Bounds := sb257
theorem range1264 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1264 (v1264 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 21) (range1263 z hz) (range1208 z hz)

abbrev b1265 : Exact.Interval.Bounds := sb258
theorem range1265 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1265 (v1265 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 23) (range10 z hz) (range1033 z hz)

abbrev b1266 : Exact.Interval.Bounds := sb258
theorem range1266 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1266 (v1266 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 0) (range133 z hz) (range1265 z hz)

abbrev b1267 : Exact.Interval.Bounds := sb258
theorem range1267 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1267 (v1267 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 1) (range1266 z hz) (range1208 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end
