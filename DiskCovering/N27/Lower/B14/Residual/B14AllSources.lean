module

public import DiskCovering.N27.Lower.B14.Residual.Sources.Source00
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source01
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source02
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source03
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source04
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source05
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source06
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source07
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source08
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source09
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source10
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source11
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source12
public import DiskCovering.N27.Lower.B14.Residual.Sources.Source13
public import DiskCovering.N27.Lower.B14.Residual.B14SourceGeometry

@[expose] public section

/-! All actual fourteen B14 networks use the same certificate interface. -/
namespace DiskCovering.N27.Residual.B14AllSources

def source : Fin 14 → B14Family.Certificate := ![
  B14.Source00.actual,
  B14.Source01.actual,
  B14.Source02.actual,
  B14.Source03.actual,
  B14.Source04.actual,
  B14.Source05.actual,
  B14.Source06.actual,
  B14.Source07.actual,
  B14.Source08.actual,
  B14.Source09.actual,
  B14.Source10.actual,
  B14.Source11.actual,
  B14.Source12.actual,
  B14.Source13.actual]

theorem source_checked (i : Fin 14) : B14Family.check (source i) = true := by
  fin_cases i
  · exact B14.Source00.actual_check
  · exact B14.Source01.actual_check
  · exact B14.Source02.actual_check
  · exact B14.Source03.actual_check
  · exact B14.Source04.actual_check
  · exact B14.Source05.actual_check
  · exact B14.Source06.actual_check
  · exact B14.Source07.actual_check
  · exact B14.Source08.actual_check
  · exact B14.Source09.actual_check
  · exact B14.Source10.actual_check
  · exact B14.Source11.actual_check
  · exact B14.Source12.actual_check
  · exact B14.Source13.actual_check

theorem source_geometry (i : Fin 14) :
    (source i).geometry = B14SupportGraph.geometry (B14SupportCensus.representatives i) := by
  fin_cases i
  · exact B14SupportGraph.first_source_geometry.symm
  · exact B14.Source01.geometry_binding
  · exact B14.Source02.geometry_binding
  · exact B14.Source03.geometry_binding
  · exact B14.Source04.geometry_binding
  · exact B14.Source05.geometry_binding
  · exact B14.Source06.geometry_binding
  · exact B14.Source07.geometry_binding
  · exact B14.Source08.geometry_binding
  · exact B14.Source09.geometry_binding
  · exact B14.Source10.geometry_binding
  · exact B14.Source11.geometry_binding
  · exact B14.Source12.geometry_binding
  · exact B14.Source13.geometry_binding

end DiskCovering.N27.Residual.B14AllSources
