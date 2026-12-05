module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block006

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b175 : Interval.Bounds := sb117
theorem range175 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b175 (v175 z) :=
  Interval.add (SC005.sound 4) (range135 z hz) (range174 z hz)

abbrev b176 : Interval.Bounds := sb117
theorem range176 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b176 (v176 z) :=
  Interval.mul (SC005.sound 7) (range175 z hz) (range46 z hz)

abbrev b177 : Interval.Bounds := sb117
theorem range177 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b177 (v177 z) :=
  Interval.mul (SC005.sound 19) (range48 z hz) (range147 z hz)

abbrev b178 : Interval.Bounds := sb117
theorem range178 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b178 (v178 z) :=
  Interval.add (SC005.sound 4) (range176 z hz) (range177 z hz)

abbrev b179 : Interval.Bounds := sb117
theorem range179 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b179 (v179 z) :=
  Interval.mul (SC005.sound 8) (range4 z hz) (range178 z hz)

abbrev b180 : Interval.Bounds := sb117
theorem range180 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b180 (v180 z) :=
  Interval.add (SC005.sound 4) (range173 z hz) (range179 z hz)

abbrev b181 : Interval.Bounds := sb16
theorem range181 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b181 (v181 z) :=
  Interval.mul (SC005.sound 20) (range16 z hz) (range10 z hz)

abbrev b182 : Interval.Bounds := sb16
theorem range182 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b182 (v182 z) :=
  Interval.add (SC005.sound 21) (range135 z hz) (range181 z hz)

abbrev b183 : Interval.Bounds := sb122
theorem range183 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b183 (v183 z) :=
  Interval.mul (SC005.sound 22) (range182 z hz) (range46 z hz)

abbrev b184 : Interval.Bounds := sb123
theorem range184 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b184 (v184 z) :=
  Interval.mul (SC005.sound 23) (range48 z hz) (range164 z hz)

abbrev b185 : Interval.Bounds := sb124
theorem range185 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b185 (v185 z) :=
  Interval.add (SC006.sound 0) (range183 z hz) (range184 z hz)

abbrev b186 : Interval.Bounds := sb125
theorem range186 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b186 (v186 z) :=
  Interval.mul (SC006.sound 1) (range4 z hz) (range185 z hz)

abbrev b187 : Interval.Bounds := sb125
theorem range187 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b187 (v187 z) :=
  Interval.add (SC006.sound 2) (range173 z hz) (range186 z hz)

abbrev b188 : Interval.Bounds := sb49
theorem range188 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b188 (v188 z) :=
  Interval.mul (SC006.sound 3) (range10 z hz) (range49 z hz)

abbrev b189 : Interval.Bounds := sb49
theorem range189 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b189 (v189 z) :=
  Interval.add (SC006.sound 4) (range188 z hz) (range179 z hz)

abbrev b212 : Interval.Bounds := sb117
theorem range212 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b212 (v212 z) :=
  Interval.neg (SC005.sound 6) (range133 z hz)

abbrev b215 : Interval.Bounds := sb17
theorem range215 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b215 (v215 z) :=
  Interval.mul (SC006.sound 5) (range10 z hz) (range17 z hz)

abbrev b216 : Interval.Bounds := sb10
theorem range216 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b216 (v216 z) :=
  Interval.add (SC006.sound 6) (range10 z hz) (range133 z hz)

abbrev b217 : Interval.Bounds := sb126
theorem range217 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b217 (v217 z) :=
  Interval.mul (SC006.sound 7) (range0 z hz) (range216 z hz)

abbrev b218 : Interval.Bounds := sb127
theorem range218 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b218 (v218 z) :=
  Interval.add (SC006.sound 8) (range215 z hz) (range217 z hz)

abbrev b219 : Interval.Bounds := sb128
theorem range219 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b219 (v219 z) :=
  Interval.mul (SC006.sound 9) (range218 z hz) (range19 z hz)

abbrev b220 : Interval.Bounds := sb126
theorem range220 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b220 (v220 z) :=
  Interval.mul (SC006.sound 10) (range10 z hz) (range0 z hz)

abbrev b221 : Interval.Bounds := sb126
theorem range221 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b221 (v221 z) :=
  Interval.mul (SC006.sound 7) (range0 z hz) (range10 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
