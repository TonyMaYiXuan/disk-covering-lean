module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Rows
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Rows
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Sound
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Sound
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.N27.Lower.Candidate.Stress.StressDerivatives
public import DiskCovering.Exact.Matrix.HarmonicResponse
public import DiskCovering.N27.Lower.Candidate.Stress.Bundle00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Sound
public import DiskCovering.Exact.Interval.LinearResidual

@[expose] public section

section
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
noncomputable section
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Certificates.Derivatives.Upper.StressChart.Circuit Certificates.Links.Upper.StressChart.Circuit Certificates.Bounds.Upper.StressChart.Circuit Certificates.Circuit.Upper.StressChart Certificates.Checks.Upper.StressChart.Circuit Certificates.Rows.Upper.StressChart.Circuit
open scoped BigOperators Matrix

theorem chartMap_circuit (z : Root.Vector) : chartMap z = (Matrix.vecCons (v61 z) (Matrix.vecCons (v62 z) (Matrix.vecCons (v77 z) (Matrix.vecCons (v82 z) (Matrix.vecCons (v83 z) (Matrix.vecCons (v84 z) (Matrix.vecCons (v85 z) (Matrix.vecCons (v86 z) (Matrix.vecCons (v87 z) (Matrix.vecCons (v123 z) (Matrix.vecCons (v127 z) (Matrix.vecCons (v121 z) (Matrix.vecCons (v125 z) (Matrix.vecCons (v128 z) (Matrix.vecCons (v130 z) (Matrix.vecCons (v132 z) (Matrix.vecCons (v71 z) (Matrix.vecCons (v73 z) (Matrix.vecCons (v100 z) (Matrix.vecCons (v103 z) (Matrix.vecCons (v4 z) Matrix.vecEmpty))))))))))))))))))))) := by
  ext i; fin_cases i
  · exact (coordinate_0 z).symm
  · exact (coordinate_1 z).symm
  · exact (coordinate_2 z).symm
  · exact (coordinate_3 z).symm
  · exact (coordinate_4 z).symm
  · exact (coordinate_5 z).symm
  · exact (coordinate_6 z).symm
  · exact (coordinate_7 z).symm
  · exact (coordinate_8 z).symm
  · exact (coordinate_9 z).symm
  · exact (coordinate_10 z).symm
  · exact (coordinate_11 z).symm
  · exact (coordinate_12 z).symm
  · exact (coordinate_13 z).symm
  · exact (coordinate_14 z).symm
  · exact (coordinate_15 z).symm
  · exact (coordinate_16 z).symm
  · exact (coordinate_17 z).symm
  · exact (coordinate_18 z).symm
  · exact (coordinate_19 z).symm
  · exact (coordinate_20 z).symm

theorem gradient_circuit (z : Root.Vector) : gradient (chartMap z) =
(Matrix.vecCons ((Matrix.vecCons (v746 z) (Matrix.vecCons (v751 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v756 z) (Matrix.vecCons (v760 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v762 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v773 z) (Matrix.vecCons (v776 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v779 z) (Matrix.vecCons (v782 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v783 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v794 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v800 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v801 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v811 z) (Matrix.vecCons (v815 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v820 z) (Matrix.vecCons (v823 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v824 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v833 z) (Matrix.vecCons (v836 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v839 z) (Matrix.vecCons (v842 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v843 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v852 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v855 z) (Matrix.vecCons (v858 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v859 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v872 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v877 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v878 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v888 z) (Matrix.vecCons (v891 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v895 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v896 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v910 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v913 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v914 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v922 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v925 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v926 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v941 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v950 z) (Matrix.vecCons (v953 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v957 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v958 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v964 z) (Matrix.vecCons (v968 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v971 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v981 z) (Matrix.vecCons (v985 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v990 z) (Matrix.vecCons (v993 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v994 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1003 z) (Matrix.vecCons (v1006 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1009 z) (Matrix.vecCons (v1006 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1010 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1024 z) (Matrix.vecCons (v1027 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1030 z) (Matrix.vecCons (v1033 z) (Matrix.vecCons (v1034 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1044 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1047 z) (Matrix.vecCons (v1050 z) (Matrix.vecCons (v1051 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1058 z) (Matrix.vecCons (v1061 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) Matrix.vecEmpty)))))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1068 z) (Matrix.vecCons (v1071 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))))) Matrix.vecEmpty))))))))))))))))))) := by
  ext i j
  fin_cases i
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row0 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row1 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row2 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row3 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row4 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row5 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row6 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row7 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row8 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row9 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row10 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row11 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row12 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row13 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row14 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row15 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row16 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row17 z j
  · exact Certificates.Gradient.Upper.StressChart.GradientRows.row18 z j

theorem structuralBlock_circuit (z : Root.Vector) : structuralBlock z =
(Matrix.vecCons ((Matrix.vecCons (v1073 z) (Matrix.vecCons (v1075 z) (Matrix.vecCons (v1077 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1079 z) (Matrix.vecCons (v1077 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1085 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1087 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1095 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1097 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1105 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1107 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1115 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1121 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1123 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1129 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1137 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1139 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1143 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1151 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1157 z) (Matrix.vecCons (v1159 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1165 z) (Matrix.vecCons (v1167 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1171 z) (Matrix.vecCons (v1173 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1177 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1187 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1189 z) (Matrix.vecCons (v1191 z) (Matrix.vecCons (v1194 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1205 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1215 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1217 z) (Matrix.vecCons (v1219 z) (Matrix.vecCons (v1222 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1232 z) (Matrix.vecCons (v1236 z) (Matrix.vecCons (v1239 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1241 z) (Matrix.vecCons (v1242 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1245 z) (Matrix.vecCons (v1239 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v1251 z) (Matrix.vecCons (v1255 z) (Matrix.vecCons (v1258 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1260 z) (Matrix.vecCons (v1261 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1264 z) (Matrix.vecCons (v1267 z) Matrix.vecEmpty))))))))))))))))) Matrix.vecEmpty)))))))))))))))) := by
  ext i j
  fin_cases i
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row0 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row1 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row2 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row3 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row4 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row5 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row6 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row7 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row8 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row9 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row10 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row11 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row12 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row13 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row14 z j
  · exact Certificates.Structural.Upper.StressChart.StructuralRows.row15 z j

def tangentBlock (z : Root.Vector) : Matrix (Fin 5) (Fin 5) ℝ :=
  (Circuit.tangent z).submatrix parameterIndex id

theorem tangentBlock_circuit (z : Root.Vector) : tangentBlock z =
![![v484 z, v486 z, v486 z, v486 z, v488 z], ![v491 z, v493 z, v495 z, v495 z, v497 z], ![v539 z, v539 z, v546 z, v539 z, v553 z], ![v180 z, v180 z, v180 z, v187 z, v189 z], ![v133 z, v133 z, v133 z, v133 z, v10 z]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def structuralPreconditionerQ : Matrix (Fin 16) (Fin 16) ℚ :=
(Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-152552162618341874177506506133 / 50000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((1706181164967245868122558507613 / 1000000000000000000000000000000)) (Matrix.vecCons ((-3945641601319845528861539266581 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-3397328010081686560917861705849 / 1000000000000000000000000000000)) (Matrix.vecCons ((-1083209607519970059748374577219 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((640463607108488998939318959957 / 1000000000000000000000000000000)) (Matrix.vecCons ((-2858641901114125105870863097497 / 1000000000000000000000000000000)) (Matrix.vecCons ((163115184036719809437076147471 / 250000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons ((-125092949918461093628876724831 / 50000000000000000000000000000)) (Matrix.vecCons ((-454807222719651340387809884211 / 1000000000000000000000000000000)) (Matrix.vecCons ((-2165009802909845523503184384161 / 1000000000000000000000000000000)) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((117275771723368688274049261371 / 125000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-707585412141445744581805469007 / 100000000000000000000000000000)) (Matrix.vecCons ((-16365993435668717467139954254337 / 1000000000000000000000000000000)) (Matrix.vecCons ((-915293668276478656504651443231 / 1000000000000000000000000000000)) (Matrix.vecCons ((88598536165644453520732522191 / 125000000000000000000000000000)) (Matrix.vecCons ((-161774907463974687498666137859 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons ((-687869379410098788109591972413 / 500000000000000000000000000000)) (Matrix.vecCons ((-988703706688860049786784466451 / 500000000000000000000000000000)) (Matrix.vecCons ((536805115036826997003752579993 / 1000000000000000000000000000000)) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-1083209607519970059748374577219 / 500000000000000000000000000000)) (Matrix.vecCons ((-501078767932014540829651788221 / 100000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((2924247697410414057118864153081 / 125000000000000000000000000000)) (Matrix.vecCons ((54108767986326297809716380645221 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((707585412141445744581805469007 / 100000000000000000000000000000)) (Matrix.vecCons ((16365993435668717467139954254337 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((3397328010081686560917861705849 / 1000000000000000000000000000000)) (Matrix.vecCons ((1083209607519970059748374577219 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons ((-3945641601319845528861539266581 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-3397328010081686560917861705849 / 1000000000000000000000000000000)) (Matrix.vecCons ((-1083209607519970059748374577219 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-152552162618341874177506506133 / 50000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-125092949918461093628876724831 / 50000000000000000000000000000)) (Matrix.vecCons ((-454807222719651340387809884211 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((707585412141445744581805469007 / 100000000000000000000000000000)) (Matrix.vecCons ((16365993435668717467139954254337 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((687869379410098788109591972413 / 500000000000000000000000000000)) (Matrix.vecCons ((988703706688860049786784466451 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons ((3945641601319845528861539266581 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((3397328010081686560917861705849 / 1000000000000000000000000000000)) (Matrix.vecCons ((1083209607519970059748374577219 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-501078767932014540829651788221 / 100000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((2924247697410414057118864153081 / 125000000000000000000000000000)) (Matrix.vecCons ((54108767986326297809716380645221 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((3397328010081686560917861705849 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((1083209607519970059748374577219 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((640463607108488998939318959957 / 1000000000000000000000000000000)) (Matrix.vecCons ((-288115184036719809437076147471 / 250000000000000000000000000000)) (Matrix.vecCons ((163115184036719809437076147471 / 250000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((915293668276478656504651443231 / 1000000000000000000000000000000)) (Matrix.vecCons ((-102937153944506570897390891781 / 62500000000000000000000000000)) (Matrix.vecCons ((161774907463974687498666137859 / 1000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons (0) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((-274108026167388634166874134191 / 500000000000000000000000000000)) (Matrix.vecCons ((-1809323935757499275939055178001 / 500000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-778943896501397778949076438941 / 250000000000000000000000000000)) (Matrix.vecCons ((-248359743276324859250749668867 / 125000000000000000000000000000)) (Matrix.vecCons ((7968006493854538190593358618089 / 500000000000000000000000000000)) (Matrix.vecCons ((36858968468310187207575070443947 / 1000000000000000000000000000000)) (Matrix.vecCons ((34257447598948014001225481101 / 25000000000000000000000000000)) (Matrix.vecCons ((-1917520507257695348594813659781 / 1000000000000000000000000000000)) (Matrix.vecCons ((27353610670299585467856585143 / 62500000000000000000000000000)) (Matrix.vecCons ((240035200488210263000174769791 / 500000000000000000000000000000)) (Matrix.vecCons ((803876687743499417642621862359 / 1000000000000000000000000000000)) (Matrix.vecCons ((2018169343245628552012278698053 / 500000000000000000000000000000)) (Matrix.vecCons ((-726122900156816863519457353247 / 500000000000000000000000000000)) (Matrix.vecCons ((-1742314898517319742076776798597 / 1000000000000000000000000000000)) Matrix.vecEmpty))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((281071302580945163508982866457 / 1000000000000000000000000000000)) (Matrix.vecCons ((463821729816558457912467125553 / 250000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((798731721534582850678819577663 / 500000000000000000000000000000)) (Matrix.vecCons ((1018675702822610265234250115867 / 1000000000000000000000000000000)) (Matrix.vecCons ((-8170420966927430563559593574083 / 1000000000000000000000000000000)) (Matrix.vecCons ((-18897655833053615008322962311129 / 1000000000000000000000000000000)) (Matrix.vecCons ((-140510813263889067486556104811 / 200000000000000000000000000000)) (Matrix.vecCons ((983116025890227395543093055457 / 1000000000000000000000000000000)) (Matrix.vecCons ((-224387883533133681314479170647 / 1000000000000000000000000000000)) (Matrix.vecCons ((69967927278804633587719312517 / 500000000000000000000000000000)) (Matrix.vecCons ((-412148945249313858321790731821 / 1000000000000000000000000000000)) (Matrix.vecCons ((-2069437710622085506349457749163 / 1000000000000000000000000000000)) (Matrix.vecCons ((744568892179383820958016618203 / 1000000000000000000000000000000)) (Matrix.vecCons ((111660976531702753168610083103 / 125000000000000000000000000000)) Matrix.vecEmpty))))))))))))))))) Matrix.vecEmpty))))))))))))))))

def structuralPreconditioner : Matrix (Fin 16) (Fin 16) ℝ :=
  fun i j => (structuralPreconditionerQ i j : ℝ)

theorem structural_defect_entry (z : Root.Vector) (hz : Root.InBox z) (i j : Fin 16) :
    |(1-structuralPreconditioner*structuralBlock z) i j| ≤ (1 : ℝ)/1000 := by
  have he : structuralBlock z = Certificates.S.Upper.StressChart.Circuit.ResidualS.entries z := structuralBlock_circuit z
  rw [he]
  apply le_trans (Certificates.Upper.StressBlocks.MatrixResidual.sound Certificates.S.Upper.StressChart.Circuit.ResidualS.y
    (Certificates.S.Upper.StressChart.Circuit.ResidualS.entries_contained z hz) i j (Certificates.S.Upper.StressChart.Circuit.ResidualS.checked i j))
  norm_num

theorem structuralBlock_isUnit (z : Root.Vector) (hz : Root.InBox z) : IsUnit (structuralBlock z) := by
  apply Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual (structuralBlock z) structuralPreconditioner
    (η := (1 : ℝ)/2)
  · apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by norm_num)
    intro i
    have he := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 16))) =>
      structural_defect_entry z hz i j)
    have hsum : (∑ j : Fin 16, (1 : ℝ)/1000) ≤ 1/2 := by norm_num
    exact he.trans hsum
  · norm_num

def tangentPreconditionerQ : Matrix (Fin 5) (Fin 5) ℚ :=
![![(2566035420758508401757673229973 / 1000000000000000000000000000000), 0, 0, 0, (2282396897037432129031625224491 / 1000000000000000000000000000000)], ![(-1024372592155717960720846828247 / 125000000000000000000000000000), (-16389961474491487371533549251951 / 1000000000000000000000000000000), 0, 0, (12268503067045845624256566941349 / 500000000000000000000000000000)], ![0, 0, (5094218828580916868344910559673 / 1000000000000000000000000000000), 0, (491629892783036897145628630311 / 200000000000000000000000000000)], ![0, 0, 0, (-841836941798883639984741574877 / 40000000000000000000000000000), (-2138986483008215132467056598439 / 250000000000000000000000000000)], ![0, 0, 0, 0, 1]]

def tangentPreconditioner : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (tangentPreconditionerQ i j : ℝ)

theorem tangent_defect_entry (z : Root.Vector) (hz : Root.InBox z) (i j : Fin 5) :
    |(1-tangentPreconditioner*tangentBlock z) i j| ≤ (1 : ℝ)/1000 := by
  have he : tangentBlock z = Certificates.H.Upper.StressChart.Circuit.ResidualH.entries z := tangentBlock_circuit z
  rw [he]
  apply le_trans (Certificates.Upper.StressBlocks.MatrixResidual.sound Certificates.H.Upper.StressChart.Circuit.ResidualH.y
    (Certificates.H.Upper.StressChart.Circuit.ResidualH.entries_contained z hz) i j (Certificates.H.Upper.StressChart.Circuit.ResidualH.checked i j))
  norm_num

theorem tangentBlock_isUnit (z : Root.Vector) (hz : Root.InBox z) : IsUnit (tangentBlock z) := by
  apply Exact.Matrix.HarmonicResponse.isUnit_of_inverse_residual (tangentBlock z) tangentPreconditioner
    (η := (1 : ℝ)/2)
  · apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by norm_num)
    intro i
    have he := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) =>
      tangent_defect_entry z hz i j)
    have hsum : (∑ j : Fin 5, (1 : ℝ)/1000) ≤ 1/2 := by norm_num
    exact he.trans hsum
  · norm_num

end
end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
noncomputable section
open scoped BigOperators Matrix

private theorem scaled_zero_derivative {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hid : ∀ t, g t*f t = 0) (hg0 : g x ≠ 0) (hf0 : f x = 0) : f' = 0 := by
  have hd : HasDerivAt (fun _ => (0 : ℝ)) (g' * f x + g x * f') x :=
    (hg.mul hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hid t).symm)
  have hv := hd.unique (hasDerivAt_const x (0 : ℝ))
  rw [hf0,mul_zero,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left hg0

theorem source_hasDerivAt (z : Root.Vector) (hz : Root.InBox z)
    (k : Fin 3) (j : Fin 5) :
    HasDerivAt (fun t => Root.Chart.levels (Function.update z (Root.Chart.chartIndex j) t) k)
      (Root.Chart.partialDerivative z k j) (z (Root.Chart.chartIndex j)) := by
  fin_cases k <;> fin_cases j
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial00_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv77_0 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial01_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv77_1 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial02_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv77_2 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial03_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv77_3 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level0_binding,
      Root.Circuit.partial04_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv77_4 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial10_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv95_0 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial11_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv95_1 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial12_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv95_2 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial13_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv95_3 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level1_binding,
      Root.Circuit.partial14_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv95_4 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial20_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv146_0 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial21_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv146_1 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial22_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv146_2 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial23_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv146_3 z hz
  · simpa only [Root.Chart.chartIndex,Root.Chart.levels,Root.Circuit.node_level2_binding,
      Root.Circuit.partial24_binding z hz,Fin.reduceFinMk,Matrix.cons_val] using Root.CircuitDerivatives.Circuit.drv146_4 z hz

theorem structural_hasDerivAt (v : ℝ → Ambient) (d : Ambient) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => v s i) (d i) t) (i : Fin 16) :
    HasDerivAt (fun s => structural (v s) i)
      (∑ j, (structuralMatrix*gradient (v t)) i j*d j) t := by
  have hs : HasDerivAt
      (fun s => ∑ e, structuralMatrix i e*constraints (v s) e)
      (∑ e, structuralMatrix i e*(∑ j, gradient (v t) e j*d j)) t := by
    apply HasDerivAt.fun_sum
    intro e he
    exact (constraints_hasDerivAt v d t hd e).const_mul _
  have hf : (fun s => structural (v s) i) =
      (fun s => ∑ e, structuralMatrix i e*constraints (v s) e) := by
    funext s
    exact congrFun (structural_linear (v s)) i
  rw [hf]
  refine hs.congr_deriv (Eq.symm ?_)
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro j hj
  ring

def chainDerivative (z : Root.Vector) (e : Equation) (j : Fin 5) : ℝ :=
  (gradient (chartMap z)*Circuit.tangent z) e j

theorem constraints_chain (z : Root.Vector) (hz : Root.InBox z)
    (e : Equation) (j : Fin 5) :
    HasDerivAt (fun t => constraints
      (chartMap (Function.update z (Root.Chart.chartIndex j) t)) e)
      (chainDerivative z e j) (z (Root.Chart.chartIndex j)) := by
  unfold chainDerivative
  rw [Matrix.mul_apply]
  have h := constraints_hasDerivAt
    (fun t => chartMap (Function.update z (Root.Chart.chartIndex j) t))
    (fun i => Circuit.tangent z i j) (z (Root.Chart.chartIndex j))
    (fun i => Circuit.chartMap_hasDerivAt z hz i j) e
  rw [Function.update_eq_self] at h
  exact h

theorem structural_tangent_zero {z : Root.Vector} (hz : Root.IsRoot z) :
    (structuralMatrix*gradient (chartMap z))*Circuit.tangent z = 0 := by
  ext i j
  have hf : HasDerivAt
      (fun t => structural (chartMap (Function.update z (Root.Chart.chartIndex j) t)) i)
      (((structuralMatrix*gradient (chartMap z))*Circuit.tangent z) i j)
      (z (Root.Chart.chartIndex j)) := by
    rw [Matrix.mul_apply]
    have h := structural_hasDerivAt
      (fun t => chartMap (Function.update z (Root.Chart.chartIndex j) t))
      (fun k => Circuit.tangent z k j) (z (Root.Chart.chartIndex j))
      (fun k => Circuit.chartMap_hasDerivAt z hz.mem k j) i
    rw [Function.update_eq_self] at h
    exact h
  exact scaled_zero_derivative hf
    (Circuit.scale_differentiable z hz.mem j).hasDerivAt
    (fun t => structural_chart_scaled _ i)
    (by simpa only [Function.update_eq_self] using scale_ne_zero hz)
    (by
      rw [Function.update_eq_self]
      exact congrFun (structural_chart_regular (regular_of_root hz)) i)

theorem first_level_chain {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 5) :
    chainDerivative z 0 j = (z 4)^2*Root.Chart.partialDerivative z 0 j := by
  have hr := Circuit.chartMap_hasDerivAt z hz.mem 20 j
  change HasDerivAt (fun t => (Function.update z (Root.Chart.chartIndex j) t) 4)
    (Circuit.tangent z 20 j) (z (Root.Chart.chartIndex j)) at hr
  have hf1 : Root.Chart.f1 z = 0 := hz.levels_zero 0
  have he : (fun t => constraints (chartMap (Function.update z (Root.Chart.chartIndex j) t)) 0) =
      (fun t => ((Function.update z (Root.Chart.chartIndex j) t) 4)^2*
        Root.Chart.levels (Function.update z (Root.Chart.chartIndex j) t) 0) := by
    funext t
    rw [constraints_chart,actualResidual_zero]
    rfl
  have hh := (hr.fun_pow 2).fun_mul (source_hasDerivAt z hz.mem 0 j)
  have hg : HasDerivAt
      (fun t => constraints (chartMap (Function.update z (Root.Chart.chartIndex j) t)) 0)
      ((z 4)^2*Root.Chart.partialDerivative z 0 j) (z (Root.Chart.chartIndex j)) := by
    rw [he]
    simpa only [Function.update_eq_self,Root.Chart.levels,Matrix.cons_val,
      hf1,mul_zero,zero_add] using hh
  exact (constraints_chain z hz.mem 0 j).unique hg

theorem second_level_chain {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 5) :
    chainDerivative z 1 j = Root.Chart.partialDerivative z 1 j := by
  have hh := source_hasDerivAt z hz.mem 1 j
  have hg : HasDerivAt
      (fun t => constraints (chartMap (Function.update z (Root.Chart.chartIndex j) t)) 1)
      (Root.Chart.partialDerivative z 1 j) (z (Root.Chart.chartIndex j)) := by
    simpa only [constraints_chart,actualResidual_one,Root.Chart.levels,
      Matrix.cons_val] using hh
  exact (constraints_chain z hz.mem 1 j).unique hg

theorem third_level_chain {z : Root.Vector} (hz : Root.IsRoot z) (j : Fin 5) :
    scale z*chainDerivative z 16 j - n0 z*closureFactor z*chainDerivative z 0 j =
      Root.Chart.partialDerivative z 2 j := by
  let along : ℝ → Root.Vector := fun t => Function.update z (Root.Chart.chartIndex j) t
  let p : ℝ → ℝ := fun t => scale (along t)*constraints (chartMap (along t)) 16 -
    n0 (along t)*closureFactor (along t)*constraints (chartMap (along t)) 0 -
      Root.Chart.f3 (along t)
  have hs := (Circuit.scale_differentiable z hz.mem j).hasDerivAt
  have hc := (Circuit.coefficient_differentiable z hz.mem j).hasDerivAt
  have h0 : constraints (chartMap z) 0 = 0 := congrFun (constraints_zero_of_root hz) 0
  have h16 : constraints (chartMap z) 16 = 0 := congrFun (constraints_zero_of_root hz) 16
  have hf3 : Root.Chart.f3 z = 0 := hz.levels_zero 2
  have hp : HasDerivAt p
      (scale z*chainDerivative z 16 j - n0 z*closureFactor z*chainDerivative z 0 j -
        Root.Chart.partialDerivative z 2 j) (z (Root.Chart.chartIndex j)) := by
    have he := ((hs.fun_mul (constraints_chain z hz.mem 16 j)).fun_sub
      (hc.fun_mul (constraints_chain z hz.mem 0 j))).fun_sub (source_hasDerivAt z hz.mem 2 j)
    simpa only [p,along,Function.update_eq_self,h0,h16,mul_zero,zero_add,
      Root.Chart.levels,Matrix.cons_val] using he
  have he := scaled_zero_derivative hp hs (fun t => third_constraint_scaled (along t))
    (by simpa only [along,Function.update_eq_self] using scale_ne_zero hz)
    (by simp only [p,along,Function.update_eq_self,h0,h16,hf3,mul_zero,sub_self])
  exact sub_eq_zero.mp he

theorem levels_tangent {z : Root.Vector} (hz : Root.IsRoot z) :
    (levelMatrix z*gradient (chartMap z))*Circuit.tangent z = Root.Chart.partialDerivative z := by
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i
  · change (∑ k, levelMatrix z 0 k * chainDerivative z k j) = Root.Chart.partialDerivative z 0 j
    simp only [levelMatrix, Matrix.cons_val, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [first_level_chain hz]
    field_simp [ne_of_gt (Root.radius_pos_of_mem hz.mem)]
  · change (∑ k, levelMatrix z 1 k * chainDerivative z k j) = Root.Chart.partialDerivative z 1 j
    simpa only [levelMatrix, Matrix.cons_val, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using second_level_chain hz j
  · change (∑ k, levelMatrix z 2 k * chainDerivative z k j) = Root.Chart.partialDerivative z 2 j
    simpa only [levelMatrix, Matrix.cons_val, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using third_level_chain hz j

theorem tangent_radius (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Circuit.tangent z 20 j = if j = 4 then 1 else 0 := by
  have hd := Circuit.chartMap_hasDerivAt z hz 20 j
  change HasDerivAt (fun t => (Function.update z (Root.Chart.chartIndex j) t) 4)
    (Circuit.tangent z 20 j) (z (Root.Chart.chartIndex j)) at hd
  fin_cases j <;>
    simpa [Root.Chart.chartIndex,Function.update_of_ne,Function.update_self]
      using hd.deriv.symm

def splitGradient (z : Root.Vector) : Matrix Equation (Fin 5 ⊕ Fin 16) ℝ :=
  (gradient (chartMap z)).submatrix id coordinateEquiv

def splitTangent (z : Root.Vector) : Matrix (Fin 5 ⊕ Fin 16) (Fin 5) ℝ :=
  (Circuit.tangent z).submatrix coordinateEquiv id

def objective : Fin 21 → ℝ := fun i => if i = 20 then 1 else 0

theorem exact_chart_stress_exists {z : Root.Vector} (hz : Root.IsRoot z) :
    ∃ lam : Equation → ℝ, (gradient (chartMap z)).transpose *ᵥ lam = objective := by
  have hS : (structuralMatrix*splitGradient z)*splitTangent z = 0 := by
    ext i j
    change (∑ k, (structuralMatrix*gradient (chartMap z)) i (coordinateEquiv k)*
      Circuit.tangent z (coordinateEquiv k) j) = 0
    rw [Equiv.sum_comp coordinateEquiv
      (fun k => (structuralMatrix*gradient (chartMap z)) i k*Circuit.tangent z k j)]
    exact congrFun (congrFun (structural_tangent_zero hz) i) j
  have hT : (levelMatrix z*splitGradient z)*splitTangent z = Root.Chart.partialDerivative z := by
    ext i j
    change (∑ k, (levelMatrix z*gradient (chartMap z)) i (coordinateEquiv k)*
      Circuit.tangent z (coordinateEquiv k) j) = Root.Chart.partialDerivative z i j
    rw [Equiv.sum_comp coordinateEquiv
      (fun k => (levelMatrix z*gradient (chartMap z)) i k*Circuit.tangent z k j)]
    exact congrFun (congrFun (levels_tangent hz) i) j
  have hSunit : IsUnit ((structuralMatrix*splitGradient z).submatrix id Sum.inr) := by
    change IsUnit (structuralBlock z)
    exact structuralBlock_isUnit z hz.mem
  have hHunit : IsUnit ((splitTangent z).submatrix Sum.inl id) := by
    change IsUnit (tangentBlock z)
    exact tangentBlock_isUnit z hz.mem
  have hstat : Matrix.transpose (Root.Chart.partialDerivative z) *ᵥ
      (fun k => z (Root.Chart.multiplierIndex k)) =
      (splitTangent z).transpose *ᵥ (fun k => objective (coordinateEquiv k)) := by
    ext j
    change (∑ k, Root.Chart.partialDerivative z k j*z (Root.Chart.multiplierIndex k)) =
      ∑ k, Circuit.tangent z (coordinateEquiv k) j*objective (coordinateEquiv k)
    rw [Equiv.sum_comp coordinateEquiv (fun k => Circuit.tangent z k j*objective k)]
    simp only [objective,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [tangent_radius z hz.mem j]
    have he := hz.stationary_zero j
    change (∑ k, z (Root.Chart.multiplierIndex k)*Root.Chart.partialDerivative z k j) -
      (if j = 4 then 1 else 0) = 0 at he
    simpa only [mul_comm] using sub_eq_zero.mp he
  obtain ⟨lam,hlam⟩ := DiskCovering.N27.Lower.Candidate.Stress.Upper.StressLift.stationarity_lift
    (splitGradient z) structuralMatrix (levelMatrix z) (splitTangent z)
    (Root.Chart.partialDerivative z) (fun k => objective (coordinateEquiv k))
    (fun k => z (Root.Chart.multiplierIndex k)) hS hT hSunit hHunit hstat
  refine ⟨lam,?_⟩
  ext i
  obtain ⟨k,hk⟩ := coordinateEquiv.surjective i
  have he := congrFun hlam k
  simpa only [splitGradient,Matrix.mulVec,Matrix.transpose_apply,
    Matrix.submatrix_apply,id_eq,hk] using he

/-- A specific exact lift, used only after its unconditional existence
has been proved from the retained root equations. -/
def multipliers (z : Root.Vector) (hz : Root.IsRoot z) : Equation → ℝ :=
  Classical.choose (exact_chart_stress_exists hz)

theorem multipliers_balance (z : Root.Vector) (hz : Root.IsRoot z) :
    (gradient (chartMap z)).transpose *ᵥ multipliers z hz = objective :=
  Classical.choose_spec (exact_chart_stress_exists hz)

def orbitWeight (z : Root.Vector) (hz : Root.IsRoot z) (i : Fin 17) : ℝ :=
  -2*z 4*multipliers z hz ⟨i.val,by omega⟩

theorem orbitWeight_sum (z : Root.Vector) (hz : Root.IsRoot z) :
    ∑ i, orbitWeight z hz i = 1 := by
  have radius_column (i : Equation) :
      gradient (chartMap z) i 20 = if i.val < 17 then -(2*z 4) else 0 := by
    fin_cases i <;> rfl
  calc
    _ = ((gradient (chartMap z)).transpose *ᵥ multipliers z hz) 20 := by
      change _ = ∑ i : Fin 19, gradient (chartMap z) i 20 * multipliers z hz i
      conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [radius_column, Fin.val_castSucc, Fin.val_last, show ¬ (18 < (17 : ℕ)) by decide,
        lt_self_iff_false, ite_false, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      change -2*z 4*multipliers z hz i.castSucc.castSucc =
        (if i.val < 17 then -(2*z 4) else 0) * multipliers z hz i.castSucc.castSucc
      rw [ite_eq_left i.isLt]
      ring
    _ = 1 := by rw [multipliers_balance]; norm_num [objective]

end
end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
end

section
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Certificates.Derivatives.Upper.StressChart.Circuit Certificates.Links.Upper.StressChart.Circuit Certificates.Bounds.Upper.StressChart.Circuit Certificates.Circuit.Upper.StressChart Certificates.Checks.Upper.StressChart.Circuit Certificates.Rows.Upper.StressChart.Circuit
open scoped BigOperators Matrix

def balanceIndex : Equation → Fin 21 := (Matrix.vecCons (0) (Matrix.vecCons (1) (Matrix.vecCons (2) (Matrix.vecCons (3) (Matrix.vecCons (4) (Matrix.vecCons (5) (Matrix.vecCons (6) (Matrix.vecCons (7) (Matrix.vecCons (8) (Matrix.vecCons (9) (Matrix.vecCons (10) (Matrix.vecCons (11) (Matrix.vecCons (12) (Matrix.vecCons (13) (Matrix.vecCons (14) (Matrix.vecCons (15) (Matrix.vecCons (16) (Matrix.vecCons (18) (Matrix.vecCons (20) Matrix.vecEmpty)))))))))))))))))))

noncomputable def balanceMatrix (z : Root.Vector) : Matrix Equation Equation ℝ :=
  (gradient (chartMap z)).transpose.submatrix balanceIndex id

noncomputable def balanceRhs : Equation → ℝ := fun i => objective (balanceIndex i)

def balancePreconditionerQ : Matrix Equation Equation ℚ :=
(Matrix.vecCons ((Matrix.vecCons ((272684211091792879504070704706229810681 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-61199528840658409272199971297482355687 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((3494037813447029544149035522060868431451 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1422838102368371283132546258837364759843 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1275711995912163097158115437362154785271 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((10250889999623903729520218928411646715231 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-4892533193383993665603741188666837841657 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((3359619204841246193084632586936180118171 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((10393771132672000470062315875448102883963 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-3413064674256850834573305100144389949893 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-6913288310417958071714472001364848666017 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1566999834655982216172971203495202804907 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-6263946471358067356396352096381817093957 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1900919745476141517164515535154259256177 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1338296875931748710008189490543019389927 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((-4162876774805959333808727581143869133183 / 1000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-312603874781989210003200048896052235453 / 5000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((32550815598910447948572051179095986179 / 312500000000000000000000000000000000000)) (Matrix.vecCons ((-58444002168116163778026925923189848151 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((3336717739710970117426894180869914097673 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((67938720048159728439420056206339442273 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((-1218272690450015835081674536561010584291 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((39157362725650313237923370900975359755277 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-584030682054345237460814469681511543581 / 312500000000000000000000000000000000000)) (Matrix.vecCons ((3208351368243541634015938889100996629399 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((19851577099372007505570456886481622619897 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((4378343838876104451781199818600985655401 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1475662405299426896344454975973168541761 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((187055651140137563100149234720213187823 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((-2990955225375848962685780272966338117227 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-907665139181708859978033917591079720641 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((2556079335910676173805606273137846434611 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((-9938605078390928780699441049899127153067 / 2500000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-597057587913401884874393298621148856991 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((17758822864240999024945620681066709719 / 250000000000000000000000000000000000000)) (Matrix.vecCons ((-79713569605275319273540557189502688817 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((2275525904544507239961051764674650278809 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1853274138849706894315891100943288891 / 20000000000000000000000000000000000000)) (Matrix.vecCons ((-830819770256705768217636441552709889937 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((26703964850074805651783968744823725689133 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-6372619081306298529817700005017436162577 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((2187984486200917137321822048872690579007 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((6769043931716625304376745702608987661403 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-14075932830558311480266708484210880127803 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((2093927774709841573873113700505901129891 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((2041047582515354381629133301418676191409 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-63741495250668864689411738460433219537 / 156250000000000000000000000000000000000)) (Matrix.vecCons ((-1237992361343025980389764486546865938433 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((6972630227259785410462809725106065685651 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-27111137441161125863956096789817881737629 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-25448286942895013260758002812134753031 / 625000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((3874928924284825936282490793778916103499 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-21741616750359048669964022058281907539 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((12412845734321926052911610818528709437821 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((5054744914792460810022235455339996209277 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-4532067782935477885656516689476595569609 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1989833174690751325768347335198321011629 / 400000000000000000000000000000000000000)) (Matrix.vecCons ((4975329420504266151335449533164957818449 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-11458859822729065474841133978924929862179 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-3287176011885013681461855715777449633719 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((407194366465168799729852540307690638533 / 250000000000000000000000000000000000000)) (Matrix.vecCons ((-5489577249799641783421515896505634360057 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-17530118035997080173345157652070572661457 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((7353272680265371097372940924676524685809 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-3376583885714086733934156774133876271421 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-15325330065178720616203380149491669681979 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((47524729378776087561996886521166868317493 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-2221099988492695582211796858791156973233 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((895906488191515717174108738648014414819 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-402143231858427740817604188938953942773 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((11479693431901476887007446934549455757121 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((2337373848038490402678894543202348347597 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-4191363517621186979293429009761572268821 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-46006120020722436140403582636086735630601 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((9202604735863823023845016063487726416577 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-10597424688871992357335659839624285022089 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-15200290763623941434433198612446521081349 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((7531659692333769877851940944570756708199 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-5076890927935408546175393275343650637967 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((118872190631482787840224317515755454589 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((13851397140982189443757818575804472958047 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-249819573591688209973790719432612336833 / 400000000000000000000000000000000000000)) (Matrix.vecCons ((-14173227852538432299407529124419653005347 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((10987998549637854467588060915008249869649 / 2500000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-513531455542754567512834744013434038001 / 2500000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((2494552073710975648794903055287693974401 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-279930786913452407908255998451637921547 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((3995491358970170338992698139539296959543 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((1627039444549653881261066397664304939571 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-583519300974377978607304704286373037957 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-16012366191916146261730303914521016231323 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((6405907600281888205737969672763452306811 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-737683789604680200167373066831566434627 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((-10580880188162638145488429674163508944491 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((10485534791651316326780299334366287893487 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-353400967601276017043038879378024780069 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((602604060327929466686317883306038836817 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((-515344875868436779893949734123381808391 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((-4347467785217111907522576580851607884623 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-616621534249376696140337696528352349817 / 312500000000000000000000000000000000000)) (Matrix.vecCons ((239022352370992738351363709137674138811 / 78125000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-714935640172611007243026529709871347419 / 5000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((272405578915055281126062539816668706431 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-19105310746196168637151271078599610647 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((4363084451755862483402874750738333093551 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((444182571373262784975989154144773116501 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-796505285784477916680536579696425458163 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-158692153703410646934960250329803167441 / 100000000000000000000000000000000000000)) (Matrix.vecCons ((2668753190592989387481597257059183003933 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((3179824196558453147691195955376702886513 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-2134324923013376256094761749273254902239 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((2862556173165569444516593724910838312853 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-96478638573131024450058339260394467559 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((194884385886023258312063952676006582863 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((2478277241025752143797576285977897676259 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((19290470448360814575303389427997297125173 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-4945456742298625247085389894685756120297 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((15088504239871433907192996075985554473499 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-780711130469630786303028956994762270601 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((2520226019284944448689448751795275319 / 8000000000000000000000000000000000000)) (Matrix.vecCons ((-8837869885202029796154497725831412031 / 250000000000000000000000000000000000000)) (Matrix.vecCons ((10091532452682991038291522687889801835963 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((410946236177074007203776409219342357733 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((-3684530532977804122172125806209690710203 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-2294029368431726420108156696550514811693 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((3086326855331908252023052439770403640207 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((7354727928881220082384918543386603973633 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-24682778276835439251236095461142139787981 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((13241814976789171599153333627633895984713 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-4462977157178821263883944001226680058569 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((450754993728928393960137414238362544973 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((5732095145325980077211341317790013775481 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-1372566234657694503756382307987563619289 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-5719260967795616339595673008850394005257 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((6979747097850929765775420743813534644027 / 2000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-1805734405652973892853403425740563766953 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((1073945949600537473597748715732341660371 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-30128709071902208464502088158984857591 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((6880500602653876833137339483893439295953 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((87558425805629284003788035628762849633 / 312500000000000000000000000000000000000)) (Matrix.vecCons ((-2512147156194332305278949545956101254501 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-6893588631223475812798878396810031695071 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((2206279385654586498888078702085280411099 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-6351701584271767687344689874256608659763 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((7876152006451556485499848703424285486149 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((4514196250927475890166418457679061308347 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-3042899298355354755837233845392290048983 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((4150896325619055661303054026532962759543 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-887457989622907649805868183534049367877 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-3743313653907463900819182460092565284059 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((3396694102123248913307986064197007000371 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((26343188027180771655655280673103662750727 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-1231166497713131595540232914136464029557 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((1369674717439472368208523951592058125029 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-19212573547217684229316979607106161253 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((2193790041828319140434414023865746671797 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((446676342210249632604199349706362312479 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-1601954198722332115532708396682451356277 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-17583704401747571767065227995607128288991 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1406907440389803625715190730465388902457 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-506296724938370239750915947498443130541 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((5022490320839453011075122573059986280601 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((5757254801096110649077351999323551468623 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-97020297860937000212566661784114926997 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((2646957118292379847707125604595451168691 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-565917107666490846897632545290523948603 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-238704846976242021478087169824947195527 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((-2166823447536081414713816619339583430381 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((8399305065353741833908532347020053844999 / 5000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-785094271040088099248163301567020598993 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((374008756654332628725971396569480207973 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-20985043099745617766408351669714038009 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((37440307699423019336555139621465771999 / 156250000000000000000000000000000000000)) (Matrix.vecCons ((975769567765819775332284424355094392349 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-109358975976681865930307132591794770473 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((1507655176304015714617330170227932148719 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((3841756701851169976718391972694911875681 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-2212021948643186809584305090200299803483 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((5485843715410758534049611414843023353211 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1572098603035869247495735864456384911941 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-211941948032960449279583566206790108877 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((289115401817619347835772607384220493549 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-618126190438683517126010332922602705567 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-651816828391535984659634431583263817621 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((5914605564380375575926423217275192824669 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((9174188890997658436152038380129283650889 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-214380924484808520938405901216084735729 / 5000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((432529045346107184656658556895125015299 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-97074097833155527283949869972410680211 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((2771104410120592077644769383809590271187 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((35263937016386542967272350717692024537 / 156250000000000000000000000000000000000)) (Matrix.vecCons ((-2023521968944215796076257088769394996057 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((13948436073021311403255434210740247737449 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((4442867524193959491657342151098030478047 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-639532981988130337050661799466206817601 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((12688402091812734714324972524232045727639 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((727232500162561289391617299519968060357 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((-245104016471504980447333018587711093079 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((83588155703668370700628638364422010343 / 250000000000000000000000000000000000000)) (Matrix.vecCons ((-71484297171407598662496598744934124261 / 250000000000000000000000000000000000000)) (Matrix.vecCons ((-3015220424748335637745749224338297859589 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((13680100547616854555994464659800948591171 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-2888857060184674264818036055704939833843 / 1000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-247924613951029960417373033892225715883 / 2500000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((-8154665656837256197366484795138343246329 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-5876458056495012155877037589541783718917 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((8149916560921995864094467644687159412493 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((1659399873890147514542351515411037881061 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-1190250006160560028348287603778720209893 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-5479207076410442397285280047269689964407 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((627346661942099875926086733273408393339 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-5218323619913161728153274882295388063867 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-6737545798754023552506051625102519611223 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-1187273978815083318004287612795958459 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((-12514057552055602214046443651185935243161 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-3761284949489947994084190455706875509577 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((1419275875647428330016131179348763460377 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-8867870436328063253037781923799866151711 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-52792355959913919968578796726493870601 / 50000000000000000000000000000000000000)) (Matrix.vecCons ((1005224218411952710409277023704139353321 / 1250000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-1458310202762631555648171952453132551123 / 5000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((-13913030425518480754475950284578413493149 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((9267916424188932958611375682755956058491 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((994901455406409377635659442814935863991 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((3241141108218168111078622184970949737849 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-72649913319644039450020997609460629307 / 250000000000000000000000000000000000000)) (Matrix.vecCons ((-33584801724647936918604957504489826726927 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((541322626735492176986168432853003885329 / 400000000000000000000000000000000000000)) (Matrix.vecCons ((-7652577529682131357317195529181051588661 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-21999157673294035088893674051286105211833 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((11107992867405252947834910334069272214151 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-3355286421898730214391187411899745333239 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-459518304981457171106265991892903542963 / 400000000000000000000000000000000000000)) (Matrix.vecCons ((497062531640553181568536756547464980307 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((-173207313473848041971606398963207064039 / 400000000000000000000000000000000000000)) (Matrix.vecCons ((-20574971369233595617604353981584353783137 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((32160615420587497447315637434788075298231 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-178023288007554933911165008712718928587 / 1250000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((470438175118566687024086737318966145751 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-105582184427332833383499475946396958319 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-60819548256153051406066921601557288332787 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-17030700057884269352587377487532878418089 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1100437060383664530746114561884616815239 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((70739849079723657524375377464812238597391 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-6752527043607338540259863797204810297691 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((5796056623486605960263971559169825579743 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((7172585027459874749736722719316099929433 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-37287697526580329422938730810673686326143 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((5546896709849468413964476083893150924063 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((1351703752254475867433939693481374855173 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-10806637961279327402096960169125746453403 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-204968141657368553836788731249497675431 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((36941541283049941548580004172803228823583 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-71818465225474225324271768041034967773809 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-539308072875283899948195288111364588209 / 5000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((1128805387026580335514278089468225923753 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-63335494895566937700412613433962261723 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-11748272345251612655598539820852775958769 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-1679539972240453798642486686201245416033 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((-1320236481161103331022365158221090279277 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((678954446658279814664193838545310901369 / 80000000000000000000000000000000000000)) (Matrix.vecCons ((-40506326367676006113840935300290724041669 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((6953751083714460676189760700238493011817 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((43026124611710737761153393937733468183667 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-4473547860695328995136560310447465198757 / 1000000000000000000000000000000000000000)) (Matrix.vecCons ((6654824394066248256869534131371019402409 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((3243381506665222254276611991560189896703 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-6482568694209169712950132789371470316447 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-786906011318836799975170255698313209881 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((22160090852991357549492257449891426837259 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-86163362926556954170855350780213248161977 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-1294057094271977337831120962049385490851 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((2779164725786657184967052616581817025091 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-12474764938367943581563117639359729393 / 400000000000000000000000000000000000000)) (Matrix.vecCons ((8902703426444358731215801879666336989617 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((1812674379264058964460317915811421266943 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((20477231072473316000793352028687098047819 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-8095128550380405183475416805243479349581 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((2722743329511418882204425119236741501943 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((6488307087156895598834245771115748235029 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-4355006650767436821146523765791853806697 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((2920467038057753979045713624062038503677 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-492152235248414564807464221575854471089 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((497067472900329199400474649320157254539 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((2022731169137002705550976320547718153783 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((2460090723336104760514101931123834073707 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((-20182022682268228272371545669566418117159 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((30787503629952664900540594061581066481999 / 10000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons (0) (Matrix.vecCons ((-796505285784477916680536579696425458163 / 5000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((1043552782642135104589607794498687571771 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-874083658361112497179228533555144861473 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((9659254088928927514328951846449637244403 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((2605343512410272973978848711611684062631 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((33163451432701521802498275708064499529 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((-2211310139066628639576947391159453283987 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((893367784406363925913823027990116206311 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((-1238377535193554830896236303508647371271 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-249739048388014758688215223106379031773 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((265509810271326467085502196620021803849 / 500000000000000000000000000000000000000)) (Matrix.vecCons ((-3479427170771385471158077245166828924103 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((100097749623712696224339501024416263173 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((8543537357604488394266327550643979321 / 62500000000000000000000000000000000000)) (Matrix.vecCons ((988327457271977219966715207676372639867 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-2160441601413091461464096631608573578827 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((1834059796976892268444907851630579157047 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((2696305333072266638604257854273944369597 / 5000000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons ((325058428617946783916749693515082649287 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons ((-306132223804406215623209112079876768637 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((17176597596868099921618643637020612007 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-5227904185947412461154522761627722573047 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-5469693056118759999004398825520147304453 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-3661937085853668604453096977303327836373 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((24549151605673282456571279472666808173331 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-10130682149242270729600616960675160077641 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-38213147830610448473620899536943874967 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((7154136626091008752898785362843856084311 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-1383509102437954669194432968426899835421 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((5538399446506232398690873400068229752481 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((325126222652554192708428562580285068453 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-5546119351779980895951640624594035054387 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-14296799826910101579764246139803426792821 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((13957324735677444667749428956277827615951 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1209910154458435480926156885162846181033 / 500000000000000000000000000000000000000)) (Matrix.vecCons (0) (Matrix.vecCons ((1506017104949466464083861312870628102859 / 2000000000000000000000000000000000000000)) (Matrix.vecCons ((350948516504572838048141769409884552671 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))) Matrix.vecEmpty)))))))))))))))))))

noncomputable def balancePreconditioner : Matrix Equation Equation ℝ :=
  fun i j => (balancePreconditionerQ i j : ℝ)

def multiplierMidQ : Equation → ℚ := (Matrix.vecCons ((-312603874781989210003200048896052235453 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-597057587913401884874393298621148856991 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-25448286942895013260758002812134753031 / 625000000000000000000000000000000000000)) (Matrix.vecCons ((-2221099988492695582211796858791156973233 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-513531455542754567512834744013434038001 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-714935640172611007243026529709871347419 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-780711130469630786303028956994762270601 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1805734405652973892853403425740563766953 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-1231166497713131595540232914136464029557 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-785094271040088099248163301567020598993 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-214380924484808520938405901216084735729 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-247924613951029960417373033892225715883 / 2500000000000000000000000000000000000000)) (Matrix.vecCons ((-1458310202762631555648171952453132551123 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-178023288007554933911165008712718928587 / 1250000000000000000000000000000000000000)) (Matrix.vecCons ((-539308072875283899948195288111364588209 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((-1294057094271977337831120962049385490851 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((-796505285784477916680536579696425458163 / 5000000000000000000000000000000000000000)) (Matrix.vecCons ((325058428617946783916749693515082649287 / 10000000000000000000000000000000000000000)) (Matrix.vecCons ((350948516504572838048141769409884552671 / 10000000000000000000000000000000000000000)) Matrix.vecEmpty)))))))))))))))))))
noncomputable def multiplierMid : Equation → ℝ := fun i => (multiplierMidQ i : ℝ)

def multiplierBounds (i : Equation) : Exact.Interval.Bounds :=
  ⟨multiplierMidQ i-1/10^24,multiplierMidQ i+1/10^24⟩

theorem balanceMatrix_circuit (z : Root.Vector) : balanceMatrix z =
(Matrix.vecCons ((Matrix.vecCons (v746 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v811 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v964 z) (Matrix.vecCons (v981 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v751 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v815 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v968 z) (Matrix.vecCons (v985 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v794 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1003 z) (Matrix.vecCons (v1024 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1006 z) (Matrix.vecCons (v1027 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v872 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1044 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v910 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v773 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v833 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v888 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v950 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v776 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v836 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v891 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v953 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v852 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v922 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v756 z) (Matrix.vecCons (v779 z) (Matrix.vecCons (v800 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v760 z) (Matrix.vecCons (v782 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v820 z) (Matrix.vecCons (v839 z) (Matrix.vecCons (v855 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v823 z) (Matrix.vecCons (v842 z) (Matrix.vecCons (v858 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v877 z) (Matrix.vecCons (v895 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v913 z) (Matrix.vecCons (v925 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v957 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v990 z) (Matrix.vecCons (v1009 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1058 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1030 z) (Matrix.vecCons (v1047 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1068 z) Matrix.vecEmpty)))))))))))))))))))) (Matrix.vecCons ((Matrix.vecCons (v762 z) (Matrix.vecCons (v783 z) (Matrix.vecCons (v801 z) (Matrix.vecCons (v824 z) (Matrix.vecCons (v843 z) (Matrix.vecCons (v859 z) (Matrix.vecCons (v878 z) (Matrix.vecCons (v896 z) (Matrix.vecCons (v914 z) (Matrix.vecCons (v926 z) (Matrix.vecCons (v941 z) (Matrix.vecCons (v958 z) (Matrix.vecCons (v971 z) (Matrix.vecCons (v994 z) (Matrix.vecCons (v1010 z) (Matrix.vecCons (v1034 z) (Matrix.vecCons (v1051 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty)))))))))))))))))))) Matrix.vecEmpty))))))))))))))))))) := by
  unfold balanceMatrix; rw [gradient_circuit]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem balance_defect_entry (z : Root.Vector) (hz : Root.InBox z) (i j : Equation) :
    |(1-balancePreconditioner*balanceMatrix z) i j| ≤ (1 : ℝ)/10^30 := by
  have he : balanceMatrix z = Certificates.B.Upper.StressChart.Circuit.ResidualB.entries z := balanceMatrix_circuit z
  rw [he]
  apply le_trans (Certificates.Upper.StressBlocks.MatrixResidual.sound Certificates.B.Upper.StressChart.Circuit.ResidualB.y
    (Certificates.B.Upper.StressChart.Circuit.ResidualB.entries_contained z hz) i j (Certificates.B.Upper.StressChart.Circuit.ResidualB.checked i j))
  norm_num

theorem balance_defect_row (z : Root.Vector) (hz : Root.InBox z) (i : Equation) :
    ∑ j, |(1-balancePreconditioner*balanceMatrix z) i j| ≤ (1 : ℝ)/10^28 := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Equation)) =>
    balance_defect_entry z hz i j)
  have hc : (∑ j : Equation, (1 : ℝ)/10^30) ≤ (1 : ℝ)/10^28 := by norm_num
  exact h.trans hc

theorem preconditioned_rhs : balancePreconditioner *ᵥ balanceRhs = multiplierMid := by
  ext i; fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,balancePreconditioner,balancePreconditionerQ,
      balanceRhs,objective,balanceIndex,multiplierMid,multiplierMidQ,Fin.sum_univ_succ,
      Fin.reduceFinMk,Fin.reduceSucc,Matrix.cons_val,Fin.reduceEq]

theorem multiplierMid_l1 : Exact.Interval.LinearResidual.l1 multiplierMid < 100 := by
  norm_num [Exact.Interval.LinearResidual.l1,multiplierMid,multiplierMidQ,Fin.sum_univ_succ,
    Fin.reduceFinMk,Fin.reduceSucc,Matrix.cons_val]

theorem selected_balance (z : Root.Vector) (hz : Root.IsRoot z) :
    balanceMatrix z *ᵥ multipliers z hz = balanceRhs := by
  ext i
  exact congrFun (multipliers_balance z hz) (balanceIndex i)

theorem multiplier_error (z : Root.Vector) (hz : Root.IsRoot z) (i : Equation) :
    |multipliers z hz i-multiplierMid i| ≤ (1 : ℝ)/10^24 := by
  have hfixed : (1-balancePreconditioner*balanceMatrix z) *ᵥ multipliers z hz =
      multipliers z hz-multiplierMid := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,
      selected_balance,preconditioned_rhs]
  have he (j : Equation) : |multipliers z hz j-multiplierMid j| ≤
      ((1 : ℝ)/10^28)*Exact.Interval.LinearResidual.l1 (multipliers z hz) := by
    have h := Exact.Interval.LinearResidual.mulVec_le (1-balancePreconditioner*balanceMatrix z)
      (multipliers z hz) (balance_defect_row z hz.mem) j
    simpa only [hfixed,Pi.sub_apply] using h
  have hsmall : (Fintype.card Equation : ℝ)*((1 : ℝ)/10^28) < 1 := by norm_num
  have hsize := Exact.Interval.LinearResidual.l1_lt_of_error he multiplierMid_l1 hsmall
  have hbound : (100 : ℝ)/(1-(Fintype.card Equation : ℝ)*((1 : ℝ)/10^28)) < 200 := by norm_num
  have hlarge : Exact.Interval.LinearResidual.l1 (multipliers z hz) < 200 := hsize.trans hbound
  have h := he i
  nlinarith

theorem multipliers_enclosed (z : Root.Vector) (hz : Root.IsRoot z) (i : Equation) :
    Exact.Interval.Contains (multiplierBounds i) (multipliers z hz i) := by
  have he := abs_le.mp (multiplier_error z hz i)
  unfold multiplierMid at he
  simp only [Exact.Interval.Contains,multiplierBounds,Rat.cast_sub,Rat.cast_add,
    Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at ⊢
  constructor <;> linarith

theorem rod_multiplier_negative (z : Root.Vector) (hz : Root.IsRoot z) (i : Fin 17) :
    multipliers z hz ⟨i.val,by omega⟩ < 0 := by
  have hh := (multipliers_enclosed z hz ⟨i.val,by omega⟩).2
  have hn : ((multiplierBounds ⟨i.val,by omega⟩).hi : ℝ) < 0 := by
    fin_cases i <;> norm_num [multiplierBounds,multiplierMidQ,Fin.reduceFinMk,Matrix.cons_val]
  exact hh.trans_lt hn

theorem orbitWeight_positive (z : Root.Vector) (hz : Root.IsRoot z) (i : Fin 17) :
    0 < orbitWeight z hz i := by
  have hr := Root.radius_pos_of_mem hz.mem
  have hw := rod_multiplier_negative z hz i
  unfold orbitWeight
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) hr) hw

def stressRadiusBounds : Exact.Interval.Bounds := ⟨(461591179148382873416384576075670764627 / 2000000000000000000000000000000000000000),(72123621741934823971310090011823556973 / 312500000000000000000000000000000000000)⟩
def negativeDoubleRadiusBounds : Exact.Interval.Bounds := ⟨(-72123621741934823971310090011823556973 / 156250000000000000000000000000000000000),(-461591179148382873416384576075670764627 / 1000000000000000000000000000000000000000)⟩

def orbitWeightBounds : Fin 17 → Exact.Interval.Bounds := (Matrix.vecCons (⟨(2885903823339436571 / 100000000000000000000),(721475955834859143 / 25000000000000000000)⟩) (Matrix.vecCons (⟨(172247822515272779 / 6250000000000000000),(551193032048872893 / 20000000000000000000)⟩) (Matrix.vecCons (⟨(375894552872873753 / 20000000000000000000),(939736382182184383 / 50000000000000000000)⟩) (Matrix.vecCons (⟨(10252401626948029851 / 100000000000000000000),(2563100406737007463 / 25000000000000000000)⟩) (Matrix.vecCons (⟨(9481663603750617547 / 100000000000000000000),(2370415900937654387 / 25000000000000000000)⟩) (Matrix.vecCons (⟨(3300079851624794829 / 50000000000000000000),(6600159703249589659 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(3603693712877438591 / 100000000000000000000),(28153857131854989 / 781250000000000000)⟩) (Matrix.vecCons (⟨(8335110735341605437 / 100000000000000000000),(4167555367670802719 / 50000000000000000000)⟩) (Matrix.vecCons (⟨(1136591190814778479 / 20000000000000000000),(1420738988518473099 / 25000000000000000000)⟩) (Matrix.vecCons (⟨(1811962951560171829 / 50000000000000000000),(3623925903120343659 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(989563437198631903 / 50000000000000000000),(1979126874397263807 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(1144398148935635343 / 25000000000000000000),(4577592595742541373 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(6731431260573204151 / 50000000000000000000),(13462862521146408303 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(1643479588545588997 / 25000000000000000000),(6573918354182355989 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(311174811603430371 / 6250000000000000000),(4978796985654885937 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(149331335007583019 / 2500000000000000000),(5973253400303320761 / 100000000000000000000)⟩) (Matrix.vecCons (⟨(7353196281263536889 / 100000000000000000000),(735319628126353689 / 10000000000000000000)⟩) Matrix.vecEmpty)))))))))))))))))

theorem stressRadius_enclosed (z : Root.Vector) (hz : Root.IsRoot z) :
    Exact.Interval.Contains stressRadiusBounds (z 4) := by
  exact Exact.Interval.subset (by norm_num [Exact.Interval.CheckSubset,stressRadiusBounds,
    Root.inputBounds,Root.centerQ,Root.boxRadiusQ,Fin.reduceFinMk,Matrix.cons_val]) (hz.mem 4)

theorem negativeDoubleRadius_enclosed (z : Root.Vector) (hz : Root.IsRoot z) :
    Exact.Interval.Contains negativeDoubleRadiusBounds (-2*z 4) := by
  have h := Exact.Interval.mul (by decide +kernel : Exact.Interval.CheckMul ⟨-2,-2⟩
    stressRadiusBounds negativeDoubleRadiusBounds)
    (Exact.Interval.constant (-2)) (stressRadius_enclosed z hz)
  simpa only [Rat.cast_neg, Rat.cast_ofNat] using h

theorem orbitWeight_enclosed (z : Root.Vector) (hz : Root.IsRoot z) (i : Fin 17) :
    Exact.Interval.Contains (orbitWeightBounds i) (orbitWeight z hz i) := by
  have hc : Exact.Interval.CheckMul negativeDoubleRadiusBounds
      (multiplierBounds ⟨i.val,by omega⟩) (orbitWeightBounds i) := by
    fin_cases i <;> decide +kernel
  exact Exact.Interval.mul hc (negativeDoubleRadius_enclosed z hz)
    (multipliers_enclosed z hz ⟨i.val,by omega⟩)

end DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart
end
