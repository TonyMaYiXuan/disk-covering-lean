module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block000
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block001

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b23 : Interval.Bounds := sb23
theorem range23 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b23 (v23 z) :=
  Interval.add (SC001.sound 0) (range10 z hz) (range22 z hz)

abbrev b24 : Interval.Bounds := sb24
theorem range24 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b24 (v24 z) :=
  Interval.inv (SC001.sound 1) (range16 z hz)

abbrev b25 : Interval.Bounds := sb25
theorem range25 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b25 (v25 z) :=
  Interval.mul (SC001.sound 2) (range23 z hz) (range24 z hz)

abbrev b26 : Interval.Bounds := sb26
theorem range26 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b26 (v26 z) :=
  Interval.neg (SC001.sound 3) (range14 z hz)

abbrev b27 : Interval.Bounds := sb27
theorem range27 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b27 (v27 z) :=
  Interval.add (SC001.sound 4) (range10 z hz) (range26 z hz)

abbrev b28 : Interval.Bounds := sb28
theorem range28 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b28 (v28 z) :=
  Interval.inv (SC001.sound 5) (range15 z hz)

abbrev b29 : Interval.Bounds := sb29
theorem range29 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b29 (v29 z) :=
  Interval.mul (SC001.sound 6) (range27 z hz) (range28 z hz)

abbrev b30 : Interval.Bounds := sb30
theorem range30 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b30 (v30 z) :=
  Interval.add (SC001.sound 7) (range25 z hz) (range29 z hz)

abbrev b31 : Interval.Bounds := sb31
theorem range31 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b31 (v31 z) :=
  Interval.neg (SC001.sound 8) (range10 z hz)

abbrev b32 : Interval.Bounds := sb32
theorem range32 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b32 (v32 z) :=
  Interval.add (SC001.sound 9) (range20 z hz) (range31 z hz)

abbrev b33 : Interval.Bounds := sb33
theorem range33 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b33 (v33 z) :=
  Interval.mul (SC001.sound 10) (range32 z hz) (range24 z hz)

abbrev b34 : Interval.Bounds := sb34
theorem range34 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b34 (v34 z) :=
  Interval.mul (SC001.sound 11) (range16 z hz) (range1 z hz)

abbrev b35 : Interval.Bounds := sb35
theorem range35 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b35 (v35 z) :=
  Interval.mul (SC001.sound 12) (range34 z hz) (range28 z hz)

abbrev b36 : Interval.Bounds := sb36
theorem range36 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b36 (v36 z) :=
  Interval.add (SC001.sound 13) (range33 z hz) (range35 z hz)

abbrev b37 : Interval.Bounds := sb37
theorem range37 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b37 (v37 z) :=
  Interval.neg (SC001.sound 14) (range30 z hz)

abbrev b38 : Interval.Bounds := sb38
theorem range38 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b38 (v38 z) :=
  Interval.add (SC001.sound 15) (range22 z hz) (range37 z hz)

abbrev b39 : Interval.Bounds := sb39
theorem range39 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b39 (v39 z) :=
  Interval.mul (SC001.sound 16) (range12 z hz) (range36 z hz)

abbrev b40 : Interval.Bounds := sb40
theorem range40 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b40 (v40 z) :=
  Interval.add (SC001.sound 17) (range38 z hz) (range39 z hz)

abbrev b41 : Interval.Bounds := sb41
theorem range41 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b41 (v41 z) :=
  Interval.mul (SC001.sound 18) (range12 z hz) (range3 z hz)

abbrev b42 : Interval.Bounds := sb42
theorem range42 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b42 (v42 z) :=
  Interval.mul (SC001.sound 19) (range41 z hz) (range3 z hz)

abbrev b43 : Interval.Bounds := sb43
theorem range43 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b43 (v43 z) :=
  Interval.neg (SC001.sound 20) (range42 z hz)

abbrev b44 : Interval.Bounds := sb44
theorem range44 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b44 (v44 z) :=
  Interval.add (SC001.sound 21) (range10 z hz) (range43 z hz)

abbrev b45 : Interval.Bounds := sb45
theorem range45 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b45 (v45 z) :=
  Interval.add (SC001.sound 22) (range10 z hz) (range42 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
