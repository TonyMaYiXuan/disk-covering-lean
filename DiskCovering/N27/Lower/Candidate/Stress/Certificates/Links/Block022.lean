module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block021
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block017

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b970 : Interval.Bounds := sb117
theorem range970 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b970 (v970 z) :=
  Interval.add (SC005.sound 4) (range969 z hz) (range212 z hz)

abbrev b971 : Interval.Bounds := sb168
theorem range971 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b971 (v971 z) :=
  Interval.add (SC010.sound 7) (range969 z hz) (range761 z hz)

abbrev b972 : Interval.Bounds := sb71
theorem range972 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b972 (v972 z) :=
  Interval.mul (SC017.sound 1) (range10 z hz) (range71 z hz)

abbrev b973 : Interval.Bounds := sb71
theorem range973 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b973 (v973 z) :=
  Interval.add (SC017.sound 2) (range133 z hz) (range972 z hz)

abbrev b974 : Interval.Bounds := sb241
theorem range974 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b974 (v974 z) :=
  Interval.add (SC017.sound 3) (range973 z hz) (range736 z hz)

abbrev b975 : Interval.Bounds := sb73
theorem range975 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b975 (v975 z) :=
  Interval.mul (SC017.sound 4) (range10 z hz) (range73 z hz)

abbrev b976 : Interval.Bounds := sb73
theorem range976 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b976 (v976 z) :=
  Interval.add (SC017.sound 5) (range133 z hz) (range975 z hz)

abbrev b977 : Interval.Bounds := sb242
theorem range977 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b977 (v977 z) :=
  Interval.add (SC017.sound 6) (range976 z hz) (range740 z hz)

abbrev b978 : Interval.Bounds := sb243
theorem range978 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b978 (v978 z) :=
  Interval.mul (SC017.sound 7) (range742 z hz) (range974 z hz)

abbrev b979 : Interval.Bounds := sb117
theorem range979 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b979 (v979 z) :=
  Interval.mul (SC017.sound 8) (range133 z hz) (range977 z hz)

abbrev b980 : Interval.Bounds := sb243
theorem range980 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b980 (v980 z) :=
  Interval.add (SC017.sound 9) (range978 z hz) (range979 z hz)

abbrev b981 : Interval.Bounds := sb243
theorem range981 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b981 (v981 z) :=
  Interval.add (SC017.sound 9) (range980 z hz) (range212 z hz)

abbrev b982 : Interval.Bounds := sb117
theorem range982 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b982 (v982 z) :=
  Interval.mul (SC017.sound 10) (range133 z hz) (range974 z hz)

abbrev b983 : Interval.Bounds := sb244
theorem range983 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b983 (v983 z) :=
  Interval.mul (SC017.sound 11) (range748 z hz) (range977 z hz)

abbrev b984 : Interval.Bounds := sb244
theorem range984 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b984 (v984 z) :=
  Interval.add (SC017.sound 12) (range982 z hz) (range983 z hz)

abbrev b985 : Interval.Bounds := sb244
theorem range985 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b985 (v985 z) :=
  Interval.add (SC017.sound 13) (range984 z hz) (range212 z hz)

abbrev b986 : Interval.Bounds := sb117
theorem range986 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b986 (v986 z) :=
  Interval.add (SC005.sound 4) (range982 z hz) (range979 z hz)

abbrev b987 : Interval.Bounds := sb117
theorem range987 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b987 (v987 z) :=
  Interval.add (SC005.sound 4) (range986 z hz) (range212 z hz)

abbrev b988 : Interval.Bounds := sb245
theorem range988 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b988 (v988 z) :=
  Interval.mul (SC017.sound 14) (range16 z hz) (range974 z hz)

abbrev b989 : Interval.Bounds := sb245
theorem range989 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b989 (v989 z) :=
  Interval.add (SC017.sound 15) (range988 z hz) (range979 z hz)

abbrev b990 : Interval.Bounds := sb245
theorem range990 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b990 (v990 z) :=
  Interval.add (SC017.sound 15) (range989 z hz) (range212 z hz)

abbrev b991 : Interval.Bounds := sb246
theorem range991 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b991 (v991 z) :=
  Interval.mul (SC017.sound 16) (range757 z hz) (range977 z hz)

abbrev b992 : Interval.Bounds := sb246
theorem range992 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b992 (v992 z) :=
  Interval.add (SC017.sound 17) (range982 z hz) (range991 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
