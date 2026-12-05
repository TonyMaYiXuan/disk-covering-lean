module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block008
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block009

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b485 : Interval.Bounds := sb117
theorem range485 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b485 (v485 z) :=
  Interval.mul (SC005.sound 8) (range4 z hz) (range290 z hz)

abbrev b486 : Interval.Bounds := sb117
theorem range486 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b486 (v486 z) :=
  Interval.add (SC005.sound 4) (range482 z hz) (range485 z hz)

abbrev b487 : Interval.Bounds := sb20
theorem range487 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b487 (v487 z) :=
  Interval.mul (SC008.sound 21) (range10 z hz) (range20 z hz)

abbrev b488 : Interval.Bounds := sb20
theorem range488 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b488 (v488 z) :=
  Interval.add (SC008.sound 22) (range487 z hz) (range485 z hz)

abbrev b489 : Interval.Bounds := sb117
theorem range489 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b489 (v489 z) :=
  Interval.mul (SC009.sound 0) (range133 z hz) (range30 z hz)

abbrev b490 : Interval.Bounds := sb151
theorem range490 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b490 (v490 z) :=
  Interval.mul (SC008.sound 11) (range4 z hz) (range252 z hz)

abbrev b491 : Interval.Bounds := sb151
theorem range491 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b491 (v491 z) :=
  Interval.add (SC008.sound 12) (range489 z hz) (range490 z hz)

abbrev b492 : Interval.Bounds := sb146
theorem range492 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b492 (v492 z) :=
  Interval.mul (SC008.sound 2) (range4 z hz) (range308 z hz)

abbrev b493 : Interval.Bounds := sb146
theorem range493 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b493 (v493 z) :=
  Interval.add (SC008.sound 3) (range489 z hz) (range492 z hz)

abbrev b494 : Interval.Bounds := sb117
theorem range494 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b494 (v494 z) :=
  Interval.mul (SC005.sound 8) (range4 z hz) (range318 z hz)

abbrev b495 : Interval.Bounds := sb117
theorem range495 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b495 (v495 z) :=
  Interval.add (SC005.sound 4) (range489 z hz) (range494 z hz)

abbrev b496 : Interval.Bounds := sb30
theorem range496 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b496 (v496 z) :=
  Interval.mul (SC009.sound 1) (range10 z hz) (range30 z hz)

abbrev b497 : Interval.Bounds := sb30
theorem range497 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b497 (v497 z) :=
  Interval.add (SC009.sound 2) (range496 z hz) (range494 z hz)

abbrev b537 : Interval.Bounds := sb117
theorem range537 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b537 (v537 z) :=
  Interval.mul (SC009.sound 3) (range133 z hz) (range58 z hz)

abbrev b538 : Interval.Bounds := sb117
theorem range538 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b538 (v538 z) :=
  Interval.mul (SC005.sound 8) (range4 z hz) (range398 z hz)

abbrev b539 : Interval.Bounds := sb117
theorem range539 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b539 (v539 z) :=
  Interval.add (SC005.sound 4) (range537 z hz) (range538 z hz)

abbrev b545 : Interval.Bounds := sb155
theorem range545 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b545 (v545 z) :=
  Interval.mul (SC008.sound 16) (range4 z hz) (range429 z hz)

abbrev b546 : Interval.Bounds := sb155
theorem range546 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b546 (v546 z) :=
  Interval.add (SC008.sound 17) (range537 z hz) (range545 z hz)

abbrev b552 : Interval.Bounds := sb58
theorem range552 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b552 (v552 z) :=
  Interval.mul (SC009.sound 4) (range10 z hz) (range58 z hz)

abbrev b553 : Interval.Bounds := sb58
theorem range553 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b553 (v553 z) :=
  Interval.add (SC009.sound 5) (range552 z hz) (range538 z hz)

abbrev b733 : Interval.Bounds := sb107
theorem range733 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b733 (v733 z) :=
  Interval.mul (SC009.sound 6) (range10 z hz) (range123 z hz)

abbrev b734 : Interval.Bounds := sb107
theorem range734 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b734 (v734 z) :=
  Interval.add (SC009.sound 7) (range133 z hz) (range733 z hz)

abbrev b735 : Interval.Bounds := sb31
theorem range735 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b735 (v735 z) :=
  Interval.subset (SC009.sound 8) (Interval.constant (-1 : ℚ))

abbrev b736 : Interval.Bounds := sb157
theorem range736 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b736 (v736 z) :=
  Interval.mul (SC009.sound 9) (range735 z hz) (range61 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
