module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound04
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound05
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound06
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound07
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound08
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound09
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound10
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound11
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound12
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound13
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound14
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound15
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound16
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound17
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound18
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Checks
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

noncomputable def entries (z : Root.Vector) : Matrix (Fin 19) (Fin 19) ℝ :=
  ![![v746 z, v770 z, v791 z, v811 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v964 z, v981 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v751 z, v770 z, v791 z, v815 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v968 z, v985 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v794 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1003 z, v1024 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v797 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1006 z, v1027 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v872 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1044 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v868 z, v885 z, v910 z, v919 z, v940 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v773 z, v791 z, v817 z, v833 z, v849 z, v868 z, v888 z, v906 z, v919 z, v936 z, v950 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v776 z, v791 z, v817 z, v836 z, v849 z, v868 z, v891 z, v906 z, v919 z, v936 z, v953 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v852 z, v868 z, v885 z, v906 z, v922 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v756 z, v779 z, v800 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v760 z, v782 z, v797 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v820 z, v839 z, v855 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v823 z, v842 z, v858 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v877 z, v895 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v868 z, v885 z, v913 z, v925 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v940 z, v957 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v990 z, v1009 z, v1021 z, v1040 z, v1058 z, v1065 z], ![v753 z, v770 z, v791 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1030 z, v1047 z, v1055 z, v1068 z], ![v762 z, v783 z, v801 z, v824 z, v843 z, v859 z, v878 z, v896 z, v914 z, v926 z, v941 z, v958 z, v971 z, v994 z, v1010 z, v1034 z, v1051 z, v1055 z, v1065 z]]

theorem entries_contained (z : Root.Vector) (hz : Root.InBox z) (i j : Fin 19) :
    Interval.Contains (boxes i j) (entries z i j) := by
  fin_cases i
  · exact contains0 z hz j
  · exact contains1 z hz j
  · exact contains2 z hz j
  · exact contains3 z hz j
  · exact contains4 z hz j
  · exact contains5 z hz j
  · exact contains6 z hz j
  · exact contains7 z hz j
  · exact contains8 z hz j
  · exact contains9 z hz j
  · exact contains10 z hz j
  · exact contains11 z hz j
  · exact contains12 z hz j
  · exact contains13 z hz j
  · exact contains14 z hz j
  · exact contains15 z hz j
  · exact contains16 z hz j
  · exact contains17 z hz j
  · exact contains18 z hz j

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
