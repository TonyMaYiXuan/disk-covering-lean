module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range746 range770 range791 range811 range830 range849 range868 range885 range906 range919 range936 range947 range964 range981)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v746 v770 v791 v811 v830 v849 v868 v885 v906 v919 v936 v947 v964 v981)

open scoped Matrix

theorem contains0 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 0 j) (((Matrix.vecCons (v746 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v811 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v964 z) (Matrix.vecCons (v981 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range746 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range811 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range964 z hz
  · exact range981 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range751 range770 range791 range815 range830 range849 range868 range885 range906 range919 range936 range947 range968 range985)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v751 v770 v791 v815 v830 v849 v868 v885 v906 v919 v936 v947 v968 v985)

open scoped Matrix

theorem contains1 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 1 j) (((Matrix.vecCons (v751 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v815 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v968 z) (Matrix.vecCons (v985 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range751 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range815 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range968 z hz
  · exact range985 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1003 range1024 range1040 range1055 range1065 range753 range770 range794 range817 range830 range849 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1003 v1024 v1040 v1055 v1065 v753 v770 v794 v817 v830 v849 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains2 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 2 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v794 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1003 z) (Matrix.vecCons (v1024 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range794 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1003 z hz
  · exact range1024 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1006 range1027 range1040 range1055 range1065 range753 range770 range797 range817 range830 range849 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1006 v1027 v1040 v1055 v1065 v753 v770 v797 v817 v830 v849 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains3 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 3 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1006 z) (Matrix.vecCons (v1027 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range797 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1006 z hz
  · exact range1027 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1044 range1055 range1065 range753 range770 range791 range817 range830 range849 range872 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1044 v1055 v1065 v753 v770 v791 v817 v830 v849 v872 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains4 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 4 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v872 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1044 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range872 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1044 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range817 range830 range849 range868 range885 range910 range919 range940 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v817 v830 v849 v868 v885 v910 v919 v940 v947 v970 v987)

open scoped Matrix

theorem contains5 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 5 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v910 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range910 z hz
  · exact range919 z hz
  · exact range940 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range773 range791 range817 range833 range849 range868 range888 range906 range919 range936 range950 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v773 v791 v817 v833 v849 v868 v888 v906 v919 v936 v950 v970 v987)

open scoped Matrix

theorem contains6 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 6 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v773 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v833 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v888 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v950 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range773 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range833 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range888 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range950 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range776 range791 range817 range836 range849 range868 range891 range906 range919 range936 range953 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v776 v791 v817 v836 v849 v868 v891 v906 v919 v936 v953 v970 v987)

open scoped Matrix

theorem contains7 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 7 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v776 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v836 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v891 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v953 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range776 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range836 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range891 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range953 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range817 range830 range852 range868 range885 range906 range922 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v817 v830 v852 v868 v885 v906 v922 v936 v947 v970 v987)

open scoped Matrix

theorem contains8 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 8 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v852 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v922 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range852 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range922 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range756 range779 range800 range817 range830 range849 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v756 v779 v800 v817 v830 v849 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains9 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 9 j) (((Matrix.vecCons (v756 z) (Matrix.vecCons (v779 z) (Matrix.vecCons (v800 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range756 z hz
  · exact range779 z hz
  · exact range800 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range760 range782 range797 range817 range830 range849 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v760 v782 v797 v817 v830 v849 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains10 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 10 j) (((Matrix.vecCons (v760 z) (Matrix.vecCons (v782 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range760 z hz
  · exact range782 z hz
  · exact range797 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range820 range839 range855 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v820 v839 v855 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains11 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 11 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v820 z) (Matrix.vecCons (v839 z) (Matrix.vecCons (v855 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range820 z hz
  · exact range839 z hz
  · exact range855 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range823 range842 range858 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v823 v842 v858 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains12 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 12 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v823 z) (Matrix.vecCons (v842 z) (Matrix.vecCons (v858 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range823 z hz
  · exact range842 z hz
  · exact range858 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range817 range830 range849 range877 range895 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v817 v830 v849 v877 v895 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains13 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 13 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v877 z) (Matrix.vecCons (v895 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range877 z hz
  · exact range895 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range817 range830 range849 range868 range885 range913 range925 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v817 v830 v849 v868 v885 v913 v925 v936 v947 v970 v987)

open scoped Matrix

theorem contains14 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 14 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v913 z) (Matrix.vecCons (v925 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range913 z hz
  · exact range925 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1021 range1040 range1055 range1065 range753 range770 range791 range817 range830 range849 range868 range885 range906 range919 range940 range957 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1021 v1040 v1055 v1065 v753 v770 v791 v817 v830 v849 v868 v885 v906 v919 v940 v957 v970 v987)

open scoped Matrix

theorem contains15 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 15 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v957 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range940 z hz
  · exact range957 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1009 range1021 range1040 range1058 range1065 range753 range770 range791 range817 range830 range849 range868 range885 range906 range919 range936 range947 range970 range990)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1009 v1021 v1040 v1058 v1065 v753 v770 v791 v817 v830 v849 v868 v885 v906 v919 v936 v947 v970 v990)

open scoped Matrix

theorem contains16 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 16 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v990 z) (Matrix.vecCons (v1009 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1058 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range990 z hz
  · exact range1009 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1058 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1000 range1030 range1047 range1055 range1068 range753 range770 range791 range817 range830 range849 range868 range885 range906 range919 range936 range947 range970 range987)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1030 v1047 v1055 v1068 v753 v770 v791 v817 v830 v849 v868 v885 v906 v919 v936 v947 v970 v987)

open scoped Matrix

theorem contains17 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 17 j) (((Matrix.vecCons (v753 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1030 z) (Matrix.vecCons (v1047 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1068 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1030 z hz
  · exact range1047 z hz
  · exact range1055 z hz
  · exact range1068 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
open Links.Upper.StressChart.Circuit (range1010 range1034 range1051 range1055 range1065 range762 range783 range801 range824 range843 range859 range878 range896 range914 range926 range941 range958 range971 range994)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1010 v1034 v1051 v1055 v1065 v762 v783 v801 v824 v843 v859 v878 v896 v914 v926 v941 v958 v971 v994)

open scoped Matrix

theorem contains18 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Exact.Interval.Contains (boxes 18 j) (((Matrix.vecCons (v762 z) (Matrix.vecCons (v783 z) (Matrix.vecCons (v801 z) (Matrix.vecCons (v824 z) (Matrix.vecCons (v843 z) (Matrix.vecCons (v859 z) (Matrix.vecCons (v878 z) (Matrix.vecCons (v896 z) (Matrix.vecCons (v914 z) (Matrix.vecCons (v926 z) (Matrix.vecCons (v941 z) (Matrix.vecCons (v958 z) (Matrix.vecCons (v971 z) (Matrix.vecCons (v994 z) (Matrix.vecCons (v1010 z) (Matrix.vecCons (v1034 z) (Matrix.vecCons (v1051 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))) : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range762 z hz
  · exact range783 z hz
  · exact range801 z hz
  · exact range824 z hz
  · exact range843 z hz
  · exact range859 z hz
  · exact range878 z hz
  · exact range896 z hz
  · exact range914 z hz
  · exact range926 z hz
  · exact range941 z hz
  · exact range958 z hz
  · exact range971 z hz
  · exact range994 z hz
  · exact range1010 z hz
  · exact range1034 z hz
  · exact range1051 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Upper.StressChart.Circuit.ResidualB
end
