module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block016
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block017

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b947 : Interval.Bounds := sb117
theorem range947 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b947 (v947 z) :=
  Interval.add (SC005.sound 4) (range946 z hz) (range212 z hz)

abbrev b948 : Interval.Bounds := sb234
theorem range948 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b948 (v948 z) :=
  Interval.mul (SC016.sound 6) (range742 z hz) (range942 z hz)

abbrev b949 : Interval.Bounds := sb234
theorem range949 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b949 (v949 z) :=
  Interval.add (SC016.sound 7) (range948 z hz) (range945 z hz)

abbrev b950 : Interval.Bounds := sb234
theorem range950 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b950 (v950 z) :=
  Interval.add (SC016.sound 7) (range949 z hz) (range212 z hz)

abbrev b951 : Interval.Bounds := sb235
theorem range951 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b951 (v951 z) :=
  Interval.mul (SC016.sound 8) (range748 z hz) (range943 z hz)

abbrev b952 : Interval.Bounds := sb235
theorem range952 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b952 (v952 z) :=
  Interval.add (SC016.sound 9) (range944 z hz) (range951 z hz)

abbrev b953 : Interval.Bounds := sb235
theorem range953 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b953 (v953 z) :=
  Interval.add (SC016.sound 10) (range952 z hz) (range212 z hz)

abbrev b954 : Interval.Bounds := sb232
theorem range954 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b954 (v954 z) :=
  Interval.mul (SC016.sound 11) (range10 z hz) (range942 z hz)

abbrev b955 : Interval.Bounds := sb236
theorem range955 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b955 (v955 z) :=
  Interval.mul (SC016.sound 12) (range874 z hz) (range943 z hz)

abbrev b956 : Interval.Bounds := sb237
theorem range956 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b956 (v956 z) :=
  Interval.add (SC016.sound 13) (range954 z hz) (range955 z hz)

abbrev b957 : Interval.Bounds := sb237
theorem range957 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b957 (v957 z) :=
  Interval.add (SC016.sound 14) (range956 z hz) (range212 z hz)

abbrev b958 : Interval.Bounds := sb168
theorem range958 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b958 (v958 z) :=
  Interval.add (SC010.sound 7) (range946 z hz) (range761 z hz)

abbrev b959 : Interval.Bounds := sb238
theorem range959 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b959 (v959 z) :=
  Interval.add (SC016.sound 15) (range10 z hz) (range736 z hz)

abbrev b960 : Interval.Bounds := sb159
theorem range960 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b960 (v960 z) :=
  Interval.add (SC016.sound 16) (range133 z hz) (range740 z hz)

abbrev b961 : Interval.Bounds := sb239
theorem range961 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b961 (v961 z) :=
  Interval.mul (SC016.sound 17) (range742 z hz) (range959 z hz)

abbrev b962 : Interval.Bounds := sb117
theorem range962 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b962 (v962 z) :=
  Interval.mul (SC016.sound 18) (range133 z hz) (range960 z hz)

abbrev b963 : Interval.Bounds := sb239
theorem range963 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b963 (v963 z) :=
  Interval.add (SC016.sound 19) (range961 z hz) (range962 z hz)

abbrev b964 : Interval.Bounds := sb239
theorem range964 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b964 (v964 z) :=
  Interval.add (SC016.sound 19) (range963 z hz) (range212 z hz)

abbrev b965 : Interval.Bounds := sb117
theorem range965 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b965 (v965 z) :=
  Interval.mul (SC016.sound 20) (range133 z hz) (range959 z hz)

abbrev b966 : Interval.Bounds := sb240
theorem range966 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b966 (v966 z) :=
  Interval.mul (SC016.sound 21) (range748 z hz) (range960 z hz)

abbrev b967 : Interval.Bounds := sb240
theorem range967 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b967 (v967 z) :=
  Interval.add (SC016.sound 22) (range965 z hz) (range966 z hz)

abbrev b968 : Interval.Bounds := sb240
theorem range968 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b968 (v968 z) :=
  Interval.add (SC017.sound 0) (range967 z hz) (range212 z hz)

abbrev b969 : Interval.Bounds := sb117
theorem range969 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b969 (v969 z) :=
  Interval.add (SC005.sound 4) (range965 z hz) (range962 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
