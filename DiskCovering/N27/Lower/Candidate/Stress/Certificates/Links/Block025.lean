module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block024
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block019

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1040 : Interval.Bounds := sb117
theorem range1040 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1040 (v1040 z) :=
  Interval.add (SC005.sound 4) (range1039 z hz) (range212 z hz)

abbrev b1041 : Interval.Bounds := sb259
theorem range1041 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1041 (v1041 z) :=
  Interval.mul (SC019.sound 6) (range10 z hz) (range1035 z hz)

abbrev b1042 : Interval.Bounds := sb261
theorem range1042 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1042 (v1042 z) :=
  Interval.mul (SC019.sound 7) (range12 z hz) (range1036 z hz)

abbrev b1043 : Interval.Bounds := sb262
theorem range1043 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1043 (v1043 z) :=
  Interval.add (SC019.sound 8) (range1041 z hz) (range1042 z hz)

abbrev b1044 : Interval.Bounds := sb262
theorem range1044 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1044 (v1044 z) :=
  Interval.add (SC019.sound 9) (range1043 z hz) (range212 z hz)

abbrev b1045 : Interval.Bounds := sb263
theorem range1045 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1045 (v1045 z) :=
  Interval.mul (SC019.sound 10) (range16 z hz) (range1035 z hz)

abbrev b1046 : Interval.Bounds := sb263
theorem range1046 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1046 (v1046 z) :=
  Interval.add (SC019.sound 11) (range1045 z hz) (range1038 z hz)

abbrev b1047 : Interval.Bounds := sb263
theorem range1047 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1047 (v1047 z) :=
  Interval.add (SC019.sound 11) (range1046 z hz) (range212 z hz)

abbrev b1051 : Interval.Bounds := sb168
theorem range1051 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1051 (v1051 z) :=
  Interval.add (SC010.sound 7) (range1039 z hz) (range761 z hz)

abbrev b1052 : Interval.Bounds := sb117
theorem range1052 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1052 (v1052 z) :=
  Interval.mul (SC019.sound 12) (range133 z hz) (range973 z hz)

abbrev b1053 : Interval.Bounds := sb117
theorem range1053 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1053 (v1053 z) :=
  Interval.mul (SC019.sound 13) (range133 z hz) (range976 z hz)

abbrev b1054 : Interval.Bounds := sb117
theorem range1054 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1054 (v1054 z) :=
  Interval.add (SC005.sound 4) (range1052 z hz) (range1053 z hz)

abbrev b1055 : Interval.Bounds := sb117
theorem range1055 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1055 (v1055 z) :=
  Interval.add (SC005.sound 4) (range1054 z hz) (range212 z hz)

abbrev b1056 : Interval.Bounds := sb264
theorem range1056 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1056 (v1056 z) :=
  Interval.mul (SC019.sound 14) (range16 z hz) (range973 z hz)

abbrev b1057 : Interval.Bounds := sb264
theorem range1057 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1057 (v1057 z) :=
  Interval.add (SC019.sound 15) (range1056 z hz) (range1053 z hz)

abbrev b1058 : Interval.Bounds := sb264
theorem range1058 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1058 (v1058 z) :=
  Interval.add (SC019.sound 15) (range1057 z hz) (range212 z hz)

abbrev b1059 : Interval.Bounds := sb265
theorem range1059 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1059 (v1059 z) :=
  Interval.mul (SC019.sound 16) (range757 z hz) (range976 z hz)

abbrev b1060 : Interval.Bounds := sb265
theorem range1060 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1060 (v1060 z) :=
  Interval.add (SC019.sound 17) (range1052 z hz) (range1059 z hz)

abbrev b1061 : Interval.Bounds := sb265
theorem range1061 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1061 (v1061 z) :=
  Interval.add (SC019.sound 18) (range1060 z hz) (range212 z hz)

abbrev b1062 : Interval.Bounds := sb117
theorem range1062 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1062 (v1062 z) :=
  Interval.mul (SC019.sound 19) (range133 z hz) (range1012 z hz)

abbrev b1063 : Interval.Bounds := sb117
theorem range1063 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1063 (v1063 z) :=
  Interval.mul (SC019.sound 20) (range133 z hz) (range1015 z hz)

abbrev b1064 : Interval.Bounds := sb117
theorem range1064 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1064 (v1064 z) :=
  Interval.add (SC005.sound 4) (range1062 z hz) (range1063 z hz)

abbrev b1065 : Interval.Bounds := sb117
theorem range1065 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1065 (v1065 z) :=
  Interval.add (SC005.sound 4) (range1064 z hz) (range212 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
