module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block023
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block018
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block019

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b1017 : Interval.Bounds := sb254
theorem range1017 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1017 (v1017 z) :=
  Interval.add (SC018.sound 12) (range1015 z hz) (range1016 z hz)

abbrev b1018 : Interval.Bounds := sb117
theorem range1018 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1018 (v1018 z) :=
  Interval.mul (SC018.sound 13) (range133 z hz) (range1013 z hz)

abbrev b1019 : Interval.Bounds := sb117
theorem range1019 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1019 (v1019 z) :=
  Interval.mul (SC018.sound 14) (range133 z hz) (range1017 z hz)

abbrev b1020 : Interval.Bounds := sb117
theorem range1020 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1020 (v1020 z) :=
  Interval.add (SC005.sound 4) (range1018 z hz) (range1019 z hz)

abbrev b1021 : Interval.Bounds := sb117
theorem range1021 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1021 (v1021 z) :=
  Interval.add (SC005.sound 4) (range1020 z hz) (range212 z hz)

abbrev b1022 : Interval.Bounds := sb255
theorem range1022 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1022 (v1022 z) :=
  Interval.mul (SC018.sound 15) (range742 z hz) (range1013 z hz)

abbrev b1023 : Interval.Bounds := sb255
theorem range1023 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1023 (v1023 z) :=
  Interval.add (SC018.sound 16) (range1022 z hz) (range1019 z hz)

abbrev b1024 : Interval.Bounds := sb255
theorem range1024 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1024 (v1024 z) :=
  Interval.add (SC018.sound 16) (range1023 z hz) (range212 z hz)

abbrev b1025 : Interval.Bounds := sb256
theorem range1025 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1025 (v1025 z) :=
  Interval.mul (SC018.sound 17) (range748 z hz) (range1017 z hz)

abbrev b1026 : Interval.Bounds := sb256
theorem range1026 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1026 (v1026 z) :=
  Interval.add (SC018.sound 18) (range1018 z hz) (range1025 z hz)

abbrev b1027 : Interval.Bounds := sb256
theorem range1027 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1027 (v1027 z) :=
  Interval.add (SC018.sound 19) (range1026 z hz) (range212 z hz)

abbrev b1028 : Interval.Bounds := sb257
theorem range1028 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1028 (v1028 z) :=
  Interval.mul (SC018.sound 20) (range16 z hz) (range1013 z hz)

abbrev b1029 : Interval.Bounds := sb257
theorem range1029 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1029 (v1029 z) :=
  Interval.add (SC018.sound 21) (range1028 z hz) (range1019 z hz)

abbrev b1030 : Interval.Bounds := sb257
theorem range1030 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1030 (v1030 z) :=
  Interval.add (SC018.sound 21) (range1029 z hz) (range212 z hz)

abbrev b1031 : Interval.Bounds := sb258
theorem range1031 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1031 (v1031 z) :=
  Interval.mul (SC018.sound 22) (range757 z hz) (range1017 z hz)

abbrev b1032 : Interval.Bounds := sb258
theorem range1032 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1032 (v1032 z) :=
  Interval.add (SC019.sound 0) (range1018 z hz) (range1031 z hz)

abbrev b1033 : Interval.Bounds := sb258
theorem range1033 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1033 (v1033 z) :=
  Interval.add (SC019.sound 1) (range1032 z hz) (range212 z hz)

abbrev b1034 : Interval.Bounds := sb168
theorem range1034 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1034 (v1034 z) :=
  Interval.add (SC010.sound 7) (range1020 z hz) (range761 z hz)

abbrev b1035 : Interval.Bounds := sb259
theorem range1035 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1035 (v1035 z) :=
  Interval.add (SC019.sound 2) (range1012 z hz) (range864 z hz)

abbrev b1036 : Interval.Bounds := sb260
theorem range1036 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1036 (v1036 z) :=
  Interval.add (SC019.sound 3) (range1015 z hz) (range864 z hz)

abbrev b1037 : Interval.Bounds := sb117
theorem range1037 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1037 (v1037 z) :=
  Interval.mul (SC019.sound 4) (range133 z hz) (range1035 z hz)

abbrev b1038 : Interval.Bounds := sb117
theorem range1038 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1038 (v1038 z) :=
  Interval.mul (SC019.sound 5) (range133 z hz) (range1036 z hz)

abbrev b1039 : Interval.Bounds := sb117
theorem range1039 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b1039 (v1039 z) :=
  Interval.add (SC005.sound 4) (range1037 z hz) (range1038 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
