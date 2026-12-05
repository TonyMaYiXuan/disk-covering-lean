module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block025
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block011
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block019
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block020

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1066 : Interval.Bounds := sb266
theorem range1066 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1066 (v1066 z) :=
  Interval.mul (SC019.sound 21) (range16 z hz) (range1012 z hz)

abbrev b1067 : Interval.Bounds := sb266
theorem range1067 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1067 (v1067 z) :=
  Interval.add (SC019.sound 22) (range1066 z hz) (range1063 z hz)

abbrev b1068 : Interval.Bounds := sb266
theorem range1068 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1068 (v1068 z) :=
  Interval.add (SC019.sound 22) (range1067 z hz) (range212 z hz)

abbrev b1069 : Interval.Bounds := sb267
theorem range1069 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1069 (v1069 z) :=
  Interval.mul (SC019.sound 23) (range757 z hz) (range1015 z hz)

abbrev b1070 : Interval.Bounds := sb267
theorem range1070 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1070 (v1070 z) :=
  Interval.add (SC020.sound 0) (range1062 z hz) (range1069 z hz)

abbrev b1071 : Interval.Bounds := sb267
theorem range1071 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1071 (v1071 z) :=
  Interval.add (SC020.sound 1) (range1070 z hz) (range212 z hz)

abbrev b1072 : Interval.Bounds := sb117
theorem range1072 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1072 (v1072 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range791 z hz)

abbrev b1073 : Interval.Bounds := sb117
theorem range1073 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1073 (v1073 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1072 z hz)

abbrev b1074 : Interval.Bounds := sb180
theorem range1074 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1074 (v1074 z) :=
  Interval.mul (SC020.sound 3) (range10 z hz) (range794 z hz)

abbrev b1075 : Interval.Bounds := sb180
theorem range1075 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1075 (v1075 z) :=
  Interval.add (SC020.sound 4) (range133 z hz) (range1074 z hz)

abbrev b1076 : Interval.Bounds := sb181
theorem range1076 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1076 (v1076 z) :=
  Interval.mul (SC020.sound 5) (range10 z hz) (range797 z hz)

abbrev b1077 : Interval.Bounds := sb181
theorem range1077 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1077 (v1077 z) :=
  Interval.add (SC011.sound 10) (range133 z hz) (range1076 z hz)

abbrev b1078 : Interval.Bounds := sb182
theorem range1078 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1078 (v1078 z) :=
  Interval.mul (SC020.sound 6) (range10 z hz) (range800 z hz)

abbrev b1079 : Interval.Bounds := sb182
theorem range1079 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1079 (v1079 z) :=
  Interval.add (SC020.sound 7) (range133 z hz) (range1078 z hz)

abbrev b1082 : Interval.Bounds := sb117
theorem range1082 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1082 (v1082 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range849 z hz)

abbrev b1083 : Interval.Bounds := sb117
theorem range1083 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1083 (v1083 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1082 z hz)

abbrev b1084 : Interval.Bounds := sb197
theorem range1084 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1084 (v1084 z) :=
  Interval.mul (SC020.sound 8) (range10 z hz) (range852 z hz)

abbrev b1085 : Interval.Bounds := sb197
theorem range1085 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1085 (v1085 z) :=
  Interval.add (SC020.sound 9) (range133 z hz) (range1084 z hz)

abbrev b1086 : Interval.Bounds := sb198
theorem range1086 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1086 (v1086 z) :=
  Interval.mul (SC020.sound 10) (range10 z hz) (range855 z hz)

abbrev b1087 : Interval.Bounds := sb198
theorem range1087 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1087 (v1087 z) :=
  Interval.add (SC020.sound 11) (range133 z hz) (range1086 z hz)

abbrev b1092 : Interval.Bounds := sb117
theorem range1092 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1092 (v1092 z) :=
  Interval.mul (SC020.sound 2) (range10 z hz) (range868 z hz)

abbrev b1093 : Interval.Bounds := sb117
theorem range1093 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1093 (v1093 z) :=
  Interval.add (SC005.sound 4) (range133 z hz) (range1092 z hz)

abbrev b1094 : Interval.Bounds := sb205
theorem range1094 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1094 (v1094 z) :=
  Interval.mul (SC020.sound 12) (range10 z hz) (range872 z hz)

abbrev b1095 : Interval.Bounds := sb205
theorem range1095 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1095 (v1095 z) :=
  Interval.add (SC020.sound 13) (range133 z hz) (range1094 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
