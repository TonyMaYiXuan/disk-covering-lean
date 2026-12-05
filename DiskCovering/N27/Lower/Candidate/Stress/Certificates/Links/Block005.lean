module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block001
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block004
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b131 : Interval.Bounds := sb115
theorem range131 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b131 (v131 z) :=
  Interval.neg (SC004.sound 22) (range84 z hz)

abbrev b132 : Interval.Bounds := sb116
theorem range132 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b132 (v132 z) :=
  Interval.add (SC005.sound 0) (range4 z hz) (range131 z hz)

abbrev b133 : Interval.Bounds := sb117
theorem range133 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b133 (v133 z) :=
  Interval.subset (SC005.sound 1) (Interval.constant (0 : ℚ))

abbrev b135 : Interval.Bounds := sb117
theorem range135 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b135 (v135 z) :=
  Interval.mul (SC005.sound 2) (range133 z hz) (range3 z hz)

abbrev b136 : Interval.Bounds := sb117
theorem range136 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b136 (v136 z) :=
  Interval.mul (SC005.sound 3) (range12 z hz) (range133 z hz)

abbrev b137 : Interval.Bounds := sb117
theorem range137 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b137 (v137 z) :=
  Interval.add (SC005.sound 4) (range135 z hz) (range136 z hz)

abbrev b138 : Interval.Bounds := sb117
theorem range138 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b138 (v138 z) :=
  Interval.mul (SC005.sound 2) (range137 z hz) (range3 z hz)

abbrev b139 : Interval.Bounds := sb117
theorem range139 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b139 (v139 z) :=
  Interval.mul (SC005.sound 5) (range41 z hz) (range133 z hz)

abbrev b140 : Interval.Bounds := sb117
theorem range140 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b140 (v140 z) :=
  Interval.add (SC005.sound 4) (range138 z hz) (range139 z hz)

abbrev b144 : Interval.Bounds := sb117
theorem range144 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b144 (v144 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range140 z hz)

abbrev b145 : Interval.Bounds := sb117
theorem range145 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b145 (v145 z) :=
  Interval.mul (SC005.sound 7) (range144 z hz) (range46 z hz)

abbrev b146 : Interval.Bounds := sb117
theorem range146 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b146 (v146 z) :=
  Interval.mul (SC005.sound 7) (range145 z hz) (range46 z hz)

abbrev b147 : Interval.Bounds := sb117
theorem range147 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b147 (v147 z) :=
  Interval.neg (SC005.sound 6) (range146 z hz)

abbrev b153 : Interval.Bounds := sb12
theorem range153 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b153 (v153 z) :=
  Interval.mul (SC005.sound 9) (range12 z hz) (range10 z hz)

abbrev b154 : Interval.Bounds := sb12
theorem range154 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b154 (v154 z) :=
  Interval.add (SC005.sound 10) (range135 z hz) (range153 z hz)

abbrev b155 : Interval.Bounds := sb41
theorem range155 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b155 (v155 z) :=
  Interval.mul (SC001.sound 18) (range154 z hz) (range3 z hz)

abbrev b156 : Interval.Bounds := sb41
theorem range156 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b156 (v156 z) :=
  Interval.mul (SC005.sound 11) (range41 z hz) (range10 z hz)

abbrev b157 : Interval.Bounds := sb118
theorem range157 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b157 (v157 z) :=
  Interval.add (SC005.sound 12) (range155 z hz) (range156 z hz)

abbrev b161 : Interval.Bounds := sb118
theorem range161 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b161 (v161 z) :=
  Interval.add (SC005.sound 13) (range133 z hz) (range157 z hz)

abbrev b162 : Interval.Bounds := sb119
theorem range162 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b162 (v162 z) :=
  Interval.mul (SC005.sound 14) (range161 z hz) (range46 z hz)

abbrev b163 : Interval.Bounds := sb120
theorem range163 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b163 (v163 z) :=
  Interval.mul (SC005.sound 15) (range162 z hz) (range46 z hz)

abbrev b164 : Interval.Bounds := sb121
theorem range164 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b164 (v164 z) :=
  Interval.neg (SC005.sound 16) (range163 z hz)

abbrev b173 : Interval.Bounds := sb117
theorem range173 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b173 (v173 z) :=
  Interval.mul (SC005.sound 17) (range133 z hz) (range49 z hz)

abbrev b174 : Interval.Bounds := sb117
theorem range174 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b174 (v174 z) :=
  Interval.mul (SC005.sound 18) (range16 z hz) (range133 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
