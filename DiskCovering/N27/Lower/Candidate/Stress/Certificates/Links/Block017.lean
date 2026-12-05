module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block016
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block013
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block014

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b853 : Interval.Bounds := sb198
theorem range853 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b853 (v853 z) :=
  Interval.mul (SC013.sound 5) (range16 z hz) (range845 z hz)

abbrev b854 : Interval.Bounds := sb198
theorem range854 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b854 (v854 z) :=
  Interval.add (SC013.sound 6) (range853 z hz) (range847 z hz)

abbrev b855 : Interval.Bounds := sb198
theorem range855 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b855 (v855 z) :=
  Interval.add (SC013.sound 6) (range854 z hz) (range212 z hz)

abbrev b856 : Interval.Bounds := sb199
theorem range856 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b856 (v856 z) :=
  Interval.mul (SC013.sound 7) (range757 z hz) (range806 z hz)

abbrev b857 : Interval.Bounds := sb199
theorem range857 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b857 (v857 z) :=
  Interval.add (SC013.sound 8) (range846 z hz) (range856 z hz)

abbrev b858 : Interval.Bounds := sb199
theorem range858 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b858 (v858 z) :=
  Interval.add (SC013.sound 9) (range857 z hz) (range212 z hz)

abbrev b859 : Interval.Bounds := sb168
theorem range859 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b859 (v859 z) :=
  Interval.add (SC010.sound 7) (range848 z hz) (range761 z hz)

abbrev b860 : Interval.Bounds := sb200
theorem range860 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b860 (v860 z) :=
  Interval.subset (SC013.sound 10) (Interval.constant ((-1 / 2) : ℚ))

abbrev b861 : Interval.Bounds := sb201
theorem range861 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b861 (v861 z) :=
  Interval.mul (SC013.sound 11) (range860 z hz) (range128 z hz)

abbrev b862 : Interval.Bounds := sb201
theorem range862 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b862 (v862 z) :=
  Interval.add (SC013.sound 12) (range133 z hz) (range861 z hz)

abbrev b863 : Interval.Bounds := sb24
theorem range863 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b863 (v863 z) :=
  Interval.subset (SC013.sound 13) (Interval.constant ((1 / 2) : ℚ))

abbrev b864 : Interval.Bounds := sb202
theorem range864 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b864 (v864 z) :=
  Interval.mul (SC013.sound 14) (range863 z hz) (range83 z hz)

abbrev b865 : Interval.Bounds := sb203
theorem range865 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b865 (v865 z) :=
  Interval.add (SC013.sound 15) (range862 z hz) (range864 z hz)

abbrev b866 : Interval.Bounds := sb117
theorem range866 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b866 (v866 z) :=
  Interval.mul (SC013.sound 16) (range133 z hz) (range865 z hz)

abbrev b867 : Interval.Bounds := sb117
theorem range867 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b867 (v867 z) :=
  Interval.add (SC005.sound 4) (range866 z hz) (range866 z hz)

abbrev b868 : Interval.Bounds := sb117
theorem range868 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b868 (v868 z) :=
  Interval.add (SC005.sound 4) (range867 z hz) (range212 z hz)

abbrev b869 : Interval.Bounds := sb203
theorem range869 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b869 (v869 z) :=
  Interval.mul (SC013.sound 17) (range10 z hz) (range865 z hz)

abbrev b870 : Interval.Bounds := sb204
theorem range870 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b870 (v870 z) :=
  Interval.mul (SC013.sound 18) (range12 z hz) (range865 z hz)

abbrev b871 : Interval.Bounds := sb205
theorem range871 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b871 (v871 z) :=
  Interval.add (SC013.sound 19) (range869 z hz) (range870 z hz)

abbrev b872 : Interval.Bounds := sb205
theorem range872 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b872 (v872 z) :=
  Interval.add (SC013.sound 20) (range871 z hz) (range212 z hz)

abbrev b873 : Interval.Bounds := sb206
theorem range873 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b873 (v873 z) :=
  Interval.mul (SC013.sound 21) (range735 z hz) (range865 z hz)

abbrev b874 : Interval.Bounds := sb207
theorem range874 (z : Root.Vector) (_hz : Root.InBox z) : Interval.Contains b874 (v874 z) :=
  Interval.subset (SC013.sound 22) (Interval.constant (-3 : ℚ))

abbrev b875 : Interval.Bounds := sb208
theorem range875 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b875 (v875 z) :=
  Interval.mul (SC013.sound 23) (range874 z hz) (range865 z hz)

abbrev b876 : Interval.Bounds := sb209
theorem range876 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b876 (v876 z) :=
  Interval.add (SC014.sound 0) (range873 z hz) (range875 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
