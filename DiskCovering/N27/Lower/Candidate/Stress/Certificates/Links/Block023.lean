module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block022
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block017
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block018

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b993 : Interval.Bounds := sb246
theorem range993 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b993 (v993 z) :=
  Interval.add (SC017.sound 18) (range992 z hz) (range212 z hz)

abbrev b994 : Interval.Bounds := sb168
theorem range994 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b994 (v994 z) :=
  Interval.add (SC010.sound 7) (range986 z hz) (range761 z hz)

abbrev b995 : Interval.Bounds := sb247
theorem range995 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b995 (v995 z) :=
  Interval.add (SC017.sound 19) (range973 z hz) (range784 z hz)

abbrev b996 : Interval.Bounds := sb248
theorem range996 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b996 (v996 z) :=
  Interval.add (SC017.sound 20) (range976 z hz) (range786 z hz)

abbrev b997 : Interval.Bounds := sb117
theorem range997 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b997 (v997 z) :=
  Interval.mul (SC017.sound 21) (range133 z hz) (range995 z hz)

abbrev b998 : Interval.Bounds := sb117
theorem range998 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b998 (v998 z) :=
  Interval.mul (SC017.sound 22) (range133 z hz) (range996 z hz)

abbrev b999 : Interval.Bounds := sb117
theorem range999 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b999 (v999 z) :=
  Interval.add (SC005.sound 4) (range997 z hz) (range998 z hz)

abbrev b1000 : Interval.Bounds := sb117
theorem range1000 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1000 (v1000 z) :=
  Interval.add (SC005.sound 4) (range999 z hz) (range212 z hz)

abbrev b1001 : Interval.Bounds := sb249
theorem range1001 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1001 (v1001 z) :=
  Interval.mul (SC017.sound 23) (range742 z hz) (range995 z hz)

abbrev b1002 : Interval.Bounds := sb249
theorem range1002 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1002 (v1002 z) :=
  Interval.add (SC018.sound 0) (range1001 z hz) (range998 z hz)

abbrev b1003 : Interval.Bounds := sb249
theorem range1003 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1003 (v1003 z) :=
  Interval.add (SC018.sound 0) (range1002 z hz) (range212 z hz)

abbrev b1004 : Interval.Bounds := sb250
theorem range1004 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1004 (v1004 z) :=
  Interval.mul (SC018.sound 1) (range757 z hz) (range996 z hz)

abbrev b1005 : Interval.Bounds := sb250
theorem range1005 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1005 (v1005 z) :=
  Interval.add (SC018.sound 2) (range997 z hz) (range1004 z hz)

abbrev b1006 : Interval.Bounds := sb250
theorem range1006 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1006 (v1006 z) :=
  Interval.add (SC018.sound 3) (range1005 z hz) (range212 z hz)

abbrev b1007 : Interval.Bounds := sb251
theorem range1007 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1007 (v1007 z) :=
  Interval.mul (SC018.sound 4) (range16 z hz) (range995 z hz)

abbrev b1008 : Interval.Bounds := sb251
theorem range1008 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1008 (v1008 z) :=
  Interval.add (SC018.sound 5) (range1007 z hz) (range998 z hz)

abbrev b1009 : Interval.Bounds := sb251
theorem range1009 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1009 (v1009 z) :=
  Interval.add (SC018.sound 5) (range1008 z hz) (range212 z hz)

abbrev b1010 : Interval.Bounds := sb168
theorem range1010 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1010 (v1010 z) :=
  Interval.add (SC010.sound 7) (range999 z hz) (range761 z hz)

abbrev b1011 : Interval.Bounds := sb100
theorem range1011 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1011 (v1011 z) :=
  Interval.mul (SC018.sound 6) (range10 z hz) (range100 z hz)

abbrev b1012 : Interval.Bounds := sb100
theorem range1012 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1012 (v1012 z) :=
  Interval.add (SC018.sound 7) (range133 z hz) (range1011 z hz)

abbrev b1013 : Interval.Bounds := sb252
theorem range1013 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1013 (v1013 z) :=
  Interval.add (SC018.sound 8) (range1012 z hz) (range784 z hz)

abbrev b1014 : Interval.Bounds := sb102
theorem range1014 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1014 (v1014 z) :=
  Interval.mul (SC018.sound 9) (range10 z hz) (range103 z hz)

abbrev b1015 : Interval.Bounds := sb102
theorem range1015 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1015 (v1015 z) :=
  Interval.add (SC018.sound 10) (range133 z hz) (range1014 z hz)

abbrev b1016 : Interval.Bounds := sb253
theorem range1016 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1016 (v1016 z) :=
  Interval.mul (SC018.sound 11) (range735 z hz) (range82 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
