module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block009
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block002
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block007
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block008

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b306 : Interval.Bounds := sb144
theorem range306 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b306 (v306 z) :=
  Interval.mul (SC007.sound 23) (range27 z hz) (range305 z hz)

abbrev b307 : Interval.Bounds := sb145
theorem range307 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b307 (v307 z) :=
  Interval.add (SC008.sound 0) (range301 z hz) (range306 z hz)

abbrev b308 : Interval.Bounds := sb145
theorem range308 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b308 (v308 z) :=
  Interval.add (SC008.sound 1) (range294 z hz) (range307 z hz)

abbrev b318 : Interval.Bounds := sb117
theorem range318 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b318 (v318 z) :=
  Interval.add (SC005.sound 4) (range294 z hz) (range251 z hz)

abbrev b319 : Interval.Bounds := sb12
theorem range319 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b319 (v319 z) :=
  Interval.add (SC005.sound 10) (range256 z hz) (range153 z hz)

abbrev b320 : Interval.Bounds := sb50
theorem range320 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b320 (v320 z) :=
  Interval.mul (SC002.sound 3) (range319 z hz) (range2 z hz)

abbrev b321 : Interval.Bounds := sb50
theorem range321 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b321 (v321 z) :=
  Interval.mul (SC008.sound 4) (range50 z hz) (range10 z hz)

abbrev b322 : Interval.Bounds := sb147
theorem range322 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b322 (v322 z) :=
  Interval.add (SC008.sound 5) (range320 z hz) (range321 z hz)

abbrev b326 : Interval.Bounds := sb147
theorem range326 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b326 (v326 z) :=
  Interval.add (SC008.sound 6) (range133 z hz) (range322 z hz)

abbrev b327 : Interval.Bounds := sb148
theorem range327 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b327 (v327 z) :=
  Interval.mul (SC008.sound 7) (range326 z hz) (range55 z hz)

abbrev b328 : Interval.Bounds := sb149
theorem range328 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b328 (v328 z) :=
  Interval.mul (SC008.sound 8) (range327 z hz) (range55 z hz)

abbrev b329 : Interval.Bounds := sb150
theorem range329 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b329 (v329 z) :=
  Interval.neg (SC008.sound 9) (range328 z hz)

abbrev b395 : Interval.Bounds := sb117
theorem range395 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b395 (v395 z) :=
  Interval.add (SC005.sound 4) (range256 z hz) (range174 z hz)

abbrev b396 : Interval.Bounds := sb117
theorem range396 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b396 (v396 z) :=
  Interval.mul (SC007.sound 8) (range395 z hz) (range55 z hz)

abbrev b397 : Interval.Bounds := sb117
theorem range397 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b397 (v397 z) :=
  Interval.mul (SC008.sound 10) (range57 z hz) (range267 z hz)

abbrev b398 : Interval.Bounds := sb117
theorem range398 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b398 (v398 z) :=
  Interval.add (SC005.sound 4) (range396 z hz) (range397 z hz)

abbrev b426 : Interval.Bounds := sb16
theorem range426 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b426 (v426 z) :=
  Interval.add (SC005.sound 21) (range256 z hz) (range181 z hz)

abbrev b427 : Interval.Bounds := sb152
theorem range427 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b427 (v427 z) :=
  Interval.mul (SC008.sound 13) (range426 z hz) (range55 z hz)

abbrev b428 : Interval.Bounds := sb153
theorem range428 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b428 (v428 z) :=
  Interval.mul (SC008.sound 14) (range57 z hz) (range329 z hz)

abbrev b429 : Interval.Bounds := sb154
theorem range429 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b429 (v429 z) :=
  Interval.add (SC008.sound 15) (range427 z hz) (range428 z hz)

abbrev b482 : Interval.Bounds := sb117
theorem range482 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b482 (v482 z) :=
  Interval.mul (SC008.sound 18) (range133 z hz) (range20 z hz)

abbrev b483 : Interval.Bounds := sb156
theorem range483 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b483 (v483 z) :=
  Interval.mul (SC008.sound 19) (range4 z hz) (range229 z hz)

abbrev b484 : Interval.Bounds := sb156
theorem range484 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b484 (v484 z) :=
  Interval.add (SC008.sound 20) (range482 z hz) (range483 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
