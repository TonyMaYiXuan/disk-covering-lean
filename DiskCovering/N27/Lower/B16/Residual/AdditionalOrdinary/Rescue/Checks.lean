module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Rescue.PairChecks.Source000
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Rescue.PairChecks.Source001

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Rescue.Block000

private theorem each (i : Fin 2) : (entry i).check (upperRadiusQ^2)=true := by
  fin_cases i
  · exact PairChecks.Source000.accepted
  · exact PairChecks.Source001.accepted

theorem checked : CompactGeneralOrdinary.check (upperRadiusQ^2) rows=true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,h,he⟩ := List.mem_iff_getElem.mp hx
  rw [← he]
  exact each ⟨i,by simpa only [row_count] using h⟩

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Rescue.Block000
