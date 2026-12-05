module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block006
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block006
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b222 : Interval.Bounds := sb129
theorem range222 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b222 (v222 z) :=
  Interval.add (SC006.sound 11) (range220 z hz) (range221 z hz)

abbrev b223 : Interval.Bounds := sb130
theorem range223 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b223 (v223 z) :=
  Interval.add (SC006.sound 12) (range222 z hz) (range10 z hz)

abbrev b224 : Interval.Bounds := sb130
theorem range224 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b224 (v224 z) :=
  Interval.add (SC006.sound 13) (range223 z hz) (range133 z hz)

abbrev b225 : Interval.Bounds := sb131
theorem range225 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b225 (v225 z) :=
  Interval.mul (SC006.sound 14) (range224 z hz) (range19 z hz)

abbrev b226 : Interval.Bounds := sb132
theorem range226 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b226 (v226 z) :=
  Interval.mul (SC006.sound 15) (range225 z hz) (range19 z hz)

abbrev b227 : Interval.Bounds := sb133
theorem range227 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b227 (v227 z) :=
  Interval.neg (SC006.sound 16) (range226 z hz)

abbrev b228 : Interval.Bounds := sb134
theorem range228 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b228 (v228 z) :=
  Interval.mul (SC006.sound 17) (range18 z hz) (range227 z hz)

abbrev b229 : Interval.Bounds := sb135
theorem range229 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b229 (v229 z) :=
  Interval.add (SC006.sound 18) (range219 z hz) (range228 z hz)

abbrev b230 : Interval.Bounds := sb136
theorem range230 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b230 (v230 z) :=
  Interval.neg (SC006.sound 19) (range229 z hz)

abbrev b231 : Interval.Bounds := sb136
theorem range231 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b231 (v231 z) :=
  Interval.add (SC006.sound 20) (range133 z hz) (range230 z hz)

abbrev b232 : Interval.Bounds := sb137
theorem range232 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b232 (v232 z) :=
  Interval.mul (SC006.sound 21) (range231 z hz) (range24 z hz)

abbrev b233 : Interval.Bounds := sb117
theorem range233 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b233 (v233 z) :=
  Interval.mul (SC006.sound 22) (range133 z hz) (range24 z hz)

abbrev b234 : Interval.Bounds := sb117
theorem range234 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b234 (v234 z) :=
  Interval.mul (SC006.sound 22) (range233 z hz) (range24 z hz)

abbrev b235 : Interval.Bounds := sb117
theorem range235 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b235 (v235 z) :=
  Interval.neg (SC005.sound 6) (range234 z hz)

abbrev b236 : Interval.Bounds := sb117
theorem range236 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b236 (v236 z) :=
  Interval.mul (SC007.sound 0) (range23 z hz) (range235 z hz)

abbrev b237 : Interval.Bounds := sb137
theorem range237 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b237 (v237 z) :=
  Interval.add (SC007.sound 1) (range232 z hz) (range236 z hz)

abbrev b238 : Interval.Bounds := sb117
theorem range238 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b238 (v238 z) :=
  Interval.mul (SC007.sound 2) (range133 z hz) (range1 z hz)

abbrev b239 : Interval.Bounds := sb117
theorem range239 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b239 (v239 z) :=
  Interval.add (SC005.sound 4) (range238 z hz) (range136 z hz)

abbrev b240 : Interval.Bounds := sb117
theorem range240 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b240 (v240 z) :=
  Interval.mul (SC007.sound 2) (range239 z hz) (range1 z hz)

abbrev b241 : Interval.Bounds := sb117
theorem range241 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b241 (v241 z) :=
  Interval.mul (SC007.sound 3) (range13 z hz) (range133 z hz)

abbrev b242 : Interval.Bounds := sb117
theorem range242 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b242 (v242 z) :=
  Interval.add (SC005.sound 4) (range240 z hz) (range241 z hz)

abbrev b243 : Interval.Bounds := sb117
theorem range243 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b243 (v243 z) :=
  Interval.neg (SC005.sound 6) (range242 z hz)

abbrev b244 : Interval.Bounds := sb117
theorem range244 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b244 (v244 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range243 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
