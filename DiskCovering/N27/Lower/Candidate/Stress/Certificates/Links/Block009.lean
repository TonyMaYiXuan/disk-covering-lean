module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block006
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b283 : Interval.Bounds := sb117
theorem range283 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b283 (v283 z) :=
  Interval.add (SC005.sound 4) (range281 z hz) (range282 z hz)

abbrev b284 : Interval.Bounds := sb117
theorem range284 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b284 (v284 z) :=
  Interval.add (SC005.sound 4) (range283 z hz) (range133 z hz)

abbrev b285 : Interval.Bounds := sb117
theorem range285 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b285 (v285 z) :=
  Interval.add (SC005.sound 4) (range284 z hz) (range133 z hz)

abbrev b286 : Interval.Bounds := sb117
theorem range286 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b286 (v286 z) :=
  Interval.mul (SC007.sound 11) (range285 z hz) (range19 z hz)

abbrev b287 : Interval.Bounds := sb117
theorem range287 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b287 (v287 z) :=
  Interval.mul (SC007.sound 11) (range286 z hz) (range19 z hz)

abbrev b288 : Interval.Bounds := sb117
theorem range288 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b288 (v288 z) :=
  Interval.neg (SC005.sound 6) (range287 z hz)

abbrev b289 : Interval.Bounds := sb117
theorem range289 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b289 (v289 z) :=
  Interval.mul (SC007.sound 13) (range18 z hz) (range288 z hz)

abbrev b290 : Interval.Bounds := sb117
theorem range290 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b290 (v290 z) :=
  Interval.add (SC005.sound 4) (range280 z hz) (range289 z hz)

abbrev b291 : Interval.Bounds := sb117
theorem range291 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b291 (v291 z) :=
  Interval.neg (SC005.sound 6) (range290 z hz)

abbrev b292 : Interval.Bounds := sb117
theorem range292 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b292 (v292 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range291 z hz)

abbrev b293 : Interval.Bounds := sb117
theorem range293 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b293 (v293 z) :=
  Interval.mul (SC006.sound 22) (range292 z hz) (range24 z hz)

abbrev b294 : Interval.Bounds := sb117
theorem range294 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b294 (v294 z) :=
  Interval.add (SC005.sound 4) (range293 z hz) (range236 z hz)

abbrev b295 : Interval.Bounds := sb12
theorem range295 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b295 (v295 z) :=
  Interval.add (SC005.sound 10) (range238 z hz) (range153 z hz)

abbrev b296 : Interval.Bounds := sb13
theorem range296 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b296 (v296 z) :=
  Interval.mul (SC000.sound 13) (range295 z hz) (range1 z hz)

abbrev b297 : Interval.Bounds := sb13
theorem range297 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b297 (v297 z) :=
  Interval.mul (SC007.sound 14) (range13 z hz) (range10 z hz)

abbrev b298 : Interval.Bounds := sb138
theorem range298 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b298 (v298 z) :=
  Interval.add (SC007.sound 15) (range296 z hz) (range297 z hz)

abbrev b299 : Interval.Bounds := sb139
theorem range299 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b299 (v299 z) :=
  Interval.neg (SC007.sound 16) (range298 z hz)

abbrev b300 : Interval.Bounds := sb139
theorem range300 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b300 (v300 z) :=
  Interval.add (SC007.sound 17) (range133 z hz) (range299 z hz)

abbrev b301 : Interval.Bounds := sb140
theorem range301 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b301 (v301 z) :=
  Interval.mul (SC007.sound 18) (range300 z hz) (range28 z hz)

abbrev b302 : Interval.Bounds := sb138
theorem range302 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b302 (v302 z) :=
  Interval.add (SC007.sound 19) (range133 z hz) (range298 z hz)

abbrev b303 : Interval.Bounds := sb141
theorem range303 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b303 (v303 z) :=
  Interval.mul (SC007.sound 20) (range302 z hz) (range28 z hz)

abbrev b304 : Interval.Bounds := sb142
theorem range304 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b304 (v304 z) :=
  Interval.mul (SC007.sound 21) (range303 z hz) (range28 z hz)

abbrev b305 : Interval.Bounds := sb143
theorem range305 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b305 (v305 z) :=
  Interval.neg (SC007.sound 22) (range304 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
