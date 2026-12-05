module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Block017
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block005
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block010
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Block014

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

abbrev b877 : Interval.Bounds := sb209
theorem range877 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b877 (v877 z) :=
  Interval.add (SC014.sound 1) (range876 z hz) (range212 z hz)

abbrev b878 : Interval.Bounds := sb168
theorem range878 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b878 (v878 z) :=
  Interval.add (SC010.sound 7) (range867 z hz) (range761 z hz)

abbrev b879 : Interval.Bounds := sb210
theorem range879 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b879 (v879 z) :=
  Interval.add (SC014.sound 2) (range862 z hz) (range763 z hz)

abbrev b880 : Interval.Bounds := sb86
theorem range880 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b880 (v880 z) :=
  Interval.mul (SC014.sound 3) (range10 z hz) (range86 z hz)

abbrev b881 : Interval.Bounds := sb211
theorem range881 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b881 (v881 z) :=
  Interval.add (SC014.sound 4) (range862 z hz) (range880 z hz)

abbrev b882 : Interval.Bounds := sb117
theorem range882 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b882 (v882 z) :=
  Interval.mul (SC014.sound 5) (range133 z hz) (range879 z hz)

abbrev b883 : Interval.Bounds := sb117
theorem range883 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b883 (v883 z) :=
  Interval.mul (SC014.sound 6) (range133 z hz) (range881 z hz)

abbrev b884 : Interval.Bounds := sb117
theorem range884 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b884 (v884 z) :=
  Interval.add (SC005.sound 4) (range882 z hz) (range883 z hz)

abbrev b885 : Interval.Bounds := sb117
theorem range885 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b885 (v885 z) :=
  Interval.add (SC005.sound 4) (range884 z hz) (range212 z hz)

abbrev b886 : Interval.Bounds := sb212
theorem range886 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b886 (v886 z) :=
  Interval.mul (SC014.sound 7) (range742 z hz) (range879 z hz)

abbrev b887 : Interval.Bounds := sb212
theorem range887 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b887 (v887 z) :=
  Interval.add (SC014.sound 8) (range886 z hz) (range883 z hz)

abbrev b888 : Interval.Bounds := sb212
theorem range888 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b888 (v888 z) :=
  Interval.add (SC014.sound 8) (range887 z hz) (range212 z hz)

abbrev b889 : Interval.Bounds := sb213
theorem range889 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b889 (v889 z) :=
  Interval.mul (SC014.sound 9) (range757 z hz) (range881 z hz)

abbrev b890 : Interval.Bounds := sb213
theorem range890 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b890 (v890 z) :=
  Interval.add (SC014.sound 10) (range882 z hz) (range889 z hz)

abbrev b891 : Interval.Bounds := sb213
theorem range891 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b891 (v891 z) :=
  Interval.add (SC014.sound 11) (range890 z hz) (range212 z hz)

abbrev b892 : Interval.Bounds := sb214
theorem range892 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b892 (v892 z) :=
  Interval.mul (SC014.sound 12) (range735 z hz) (range879 z hz)

abbrev b893 : Interval.Bounds := sb215
theorem range893 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b893 (v893 z) :=
  Interval.mul (SC014.sound 13) (range874 z hz) (range881 z hz)

abbrev b894 : Interval.Bounds := sb216
theorem range894 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b894 (v894 z) :=
  Interval.add (SC014.sound 14) (range892 z hz) (range893 z hz)

abbrev b895 : Interval.Bounds := sb216
theorem range895 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b895 (v895 z) :=
  Interval.add (SC014.sound 15) (range894 z hz) (range212 z hz)

abbrev b896 : Interval.Bounds := sb168
theorem range896 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b896 (v896 z) :=
  Interval.add (SC010.sound 7) (range884 z hz) (range761 z hz)

abbrev b897 : Interval.Bounds := sb114
theorem range897 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b897 (v897 z) :=
  Interval.mul (SC014.sound 16) (range10 z hz) (range130 z hz)

abbrev b898 : Interval.Bounds := sb114
theorem range898 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b898 (v898 z) :=
  Interval.add (SC014.sound 17) (range133 z hz) (range897 z hz)

abbrev b899 : Interval.Bounds := sb217
theorem range899 (z : Root.Vector) (hz : Root.InBox z) : Interval.Contains b899 (v899 z) :=
  Interval.mul (SC014.sound 18) (range863 z hz) (range84 z hz)

end DiskCovering.N27.Upper.StressChart.Circuit
