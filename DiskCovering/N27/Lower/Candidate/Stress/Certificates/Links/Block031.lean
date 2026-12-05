module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block030
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block018
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block019
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block022

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1240 : Interval.Bounds := sb117
theorem range1240 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1240 (v1240 z) :=
  Interval.add (SC005.sound 4) (range1231 z hz) (range1208 z hz)

abbrev b1241 : Interval.Bounds := sb162
theorem range1241 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1241 (v1241 z) :=
  Interval.add (SC022.sound 9) (range1231 z hz) (range1216 z hz)

abbrev b1242 : Interval.Bounds := sb164
theorem range1242 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1242 (v1242 z) :=
  Interval.add (SC009.sound 22) (range1231 z hz) (range1218 z hz)

abbrev b1243 : Interval.Bounds := sb251
theorem range1243 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1243 (v1243 z) :=
  Interval.mul (SC022.sound 16) (range10 z hz) (range1009 z hz)

abbrev b1244 : Interval.Bounds := sb251
theorem range1244 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1244 (v1244 z) :=
  Interval.add (SC022.sound 17) (range133 z hz) (range1243 z hz)

abbrev b1245 : Interval.Bounds := sb251
theorem range1245 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1245 (v1245 z) :=
  Interval.add (SC018.sound 5) (range1244 z hz) (range1208 z hz)

abbrev b1249 : Interval.Bounds := sb117
theorem range1249 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1249 (v1249 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range1021 z hz)

abbrev b1250 : Interval.Bounds := sb117
theorem range1250 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1250 (v1250 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1249 z hz)

abbrev b1251 : Interval.Bounds := sb165
theorem range1251 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1251 (v1251 z) :=
  Interval.add (SC022.sound 6) (range1250 z hz) (range1204 z hz)

abbrev b1253 : Interval.Bounds := sb255
theorem range1253 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1253 (v1253 z) :=
  Interval.mul (SC022.sound 18) (range10 z hz) (range1024 z hz)

abbrev b1254 : Interval.Bounds := sb255
theorem range1254 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1254 (v1254 z) :=
  Interval.add (SC022.sound 19) (range133 z hz) (range1253 z hz)

abbrev b1255 : Interval.Bounds := sb255
theorem range1255 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1255 (v1255 z) :=
  Interval.add (SC018.sound 16) (range1254 z hz) (range1208 z hz)

abbrev b1256 : Interval.Bounds := sb256
theorem range1256 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1256 (v1256 z) :=
  Interval.mul (SC022.sound 20) (range10 z hz) (range1027 z hz)

abbrev b1257 : Interval.Bounds := sb256
theorem range1257 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1257 (v1257 z) :=
  Interval.add (SC018.sound 18) (range133 z hz) (range1256 z hz)

abbrev b1258 : Interval.Bounds := sb256
theorem range1258 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1258 (v1258 z) :=
  Interval.add (SC018.sound 19) (range1257 z hz) (range1208 z hz)

abbrev b1259 : Interval.Bounds := sb117
theorem range1259 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1259 (v1259 z) :=
  Interval.add (SC005.sound 4) (range1250 z hz) (range1208 z hz)

abbrev b1260 : Interval.Bounds := sb162
theorem range1260 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1260 (v1260 z) :=
  Interval.add (SC022.sound 9) (range1250 z hz) (range1216 z hz)

abbrev b1261 : Interval.Bounds := sb164
theorem range1261 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1261 (v1261 z) :=
  Interval.add (SC009.sound 22) (range1250 z hz) (range1218 z hz)

abbrev b1262 : Interval.Bounds := sb257
theorem range1262 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1262 (v1262 z) :=
  Interval.mul (SC022.sound 21) (range10 z hz) (range1030 z hz)

abbrev b1263 : Interval.Bounds := sb257
theorem range1263 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1263 (v1263 z) :=
  Interval.add (SC022.sound 22) (range133 z hz) (range1262 z hz)

abbrev b1264 : Interval.Bounds := sb257
theorem range1264 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1264 (v1264 z) :=
  Interval.add (SC018.sound 21) (range1263 z hz) (range1208 z hz)

abbrev b1265 : Interval.Bounds := sb258
theorem range1265 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1265 (v1265 z) :=
  Interval.mul (SC022.sound 23) (range10 z hz) (range1033 z hz)

abbrev b1266 : Interval.Bounds := sb258
theorem range1266 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1266 (v1266 z) :=
  Interval.add (SC019.sound 0) (range133 z hz) (range1265 z hz)

abbrev b1267 : Interval.Bounds := sb258
theorem range1267 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1267 (v1267 z) :=
  Interval.add (SC019.sound 1) (range1266 z hz) (range1208 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
