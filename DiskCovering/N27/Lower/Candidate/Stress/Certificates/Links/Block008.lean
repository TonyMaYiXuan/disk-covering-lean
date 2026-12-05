module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b245 : Interval.Bounds := sb117
theorem range245 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b245 (v245 z) :=
  Interval.mul (SC007.sound 4) (range244 z hz) (range28 z hz)

abbrev b246 : Interval.Bounds := sb117
theorem range246 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b246 (v246 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range242 z hz)

abbrev b247 : Interval.Bounds := sb117
theorem range247 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b247 (v247 z) :=
  Interval.mul (SC007.sound 4) (range246 z hz) (range28 z hz)

abbrev b248 : Interval.Bounds := sb117
theorem range248 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b248 (v248 z) :=
  Interval.mul (SC007.sound 4) (range247 z hz) (range28 z hz)

abbrev b249 : Interval.Bounds := sb117
theorem range249 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b249 (v249 z) :=
  Interval.neg (SC005.sound 6) (range248 z hz)

abbrev b250 : Interval.Bounds := sb117
theorem range250 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b250 (v250 z) :=
  Interval.mul (SC007.sound 5) (range27 z hz) (range249 z hz)

abbrev b251 : Interval.Bounds := sb117
theorem range251 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b251 (v251 z) :=
  Interval.add (SC005.sound 4) (range245 z hz) (range250 z hz)

abbrev b252 : Interval.Bounds := sb137
theorem range252 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b252 (v252 z) :=
  Interval.add (SC007.sound 1) (range237 z hz) (range251 z hz)

abbrev b256 : Interval.Bounds := sb117
theorem range256 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b256 (v256 z) :=
  Interval.mul (SC007.sound 6) (range133 z hz) (range2 z hz)

abbrev b257 : Interval.Bounds := sb117
theorem range257 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b257 (v257 z) :=
  Interval.add (SC005.sound 4) (range256 z hz) (range136 z hz)

abbrev b258 : Interval.Bounds := sb117
theorem range258 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b258 (v258 z) :=
  Interval.mul (SC007.sound 6) (range257 z hz) (range2 z hz)

abbrev b259 : Interval.Bounds := sb117
theorem range259 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b259 (v259 z) :=
  Interval.mul (SC007.sound 7) (range50 z hz) (range133 z hz)

abbrev b260 : Interval.Bounds := sb117
theorem range260 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b260 (v260 z) :=
  Interval.add (SC005.sound 4) (range258 z hz) (range259 z hz)

abbrev b264 : Interval.Bounds := sb117
theorem range264 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b264 (v264 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range260 z hz)

abbrev b265 : Interval.Bounds := sb117
theorem range265 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b265 (v265 z) :=
  Interval.mul (SC007.sound 8) (range264 z hz) (range55 z hz)

abbrev b266 : Interval.Bounds := sb117
theorem range266 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b266 (v266 z) :=
  Interval.mul (SC007.sound 8) (range265 z hz) (range55 z hz)

abbrev b267 : Interval.Bounds := sb117
theorem range267 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b267 (v267 z) :=
  Interval.neg (SC005.sound 6) (range266 z hz)

abbrev b276 : Interval.Bounds := sb117
theorem range276 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b276 (v276 z) :=
  Interval.mul (SC007.sound 9) (range133 z hz) (range17 z hz)

abbrev b277 : Interval.Bounds := sb117
theorem range277 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b277 (v277 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range133 z hz)

abbrev b278 : Interval.Bounds := sb117
theorem range278 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b278 (v278 z) :=
  Interval.mul (SC007.sound 10) (range0 z hz) (range277 z hz)

abbrev b279 : Interval.Bounds := sb117
theorem range279 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b279 (v279 z) :=
  Interval.add (SC005.sound 4) (range276 z hz) (range278 z hz)

abbrev b280 : Interval.Bounds := sb117
theorem range280 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b280 (v280 z) :=
  Interval.mul (SC007.sound 11) (range279 z hz) (range19 z hz)

abbrev b281 : Interval.Bounds := sb117
theorem range281 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b281 (v281 z) :=
  Interval.mul (SC007.sound 12) (range133 z hz) (range0 z hz)

abbrev b282 : Interval.Bounds := sb117
theorem range282 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b282 (v282 z) :=
  Interval.mul (SC007.sound 10) (range0 z hz) (range133 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
