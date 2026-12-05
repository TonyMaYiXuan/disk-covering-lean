module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source000
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source001
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source002
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source003
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source004
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source005
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source006
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source007
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source008
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source009
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source010
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source011
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source012
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source013
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source014
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source015
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source016
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source017
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source018
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source019
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.MomentChecks.Source020

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.Block000

private theorem each (i : Fin 21) : (entry i).check (upperRadiusQ^2)=true := by
  fin_cases i
  · exact MomentChecks.Source000.accepted
  · exact MomentChecks.Source001.accepted
  · exact MomentChecks.Source002.accepted
  · exact MomentChecks.Source003.accepted
  · exact MomentChecks.Source004.accepted
  · exact MomentChecks.Source005.accepted
  · exact MomentChecks.Source006.accepted
  · exact MomentChecks.Source007.accepted
  · exact MomentChecks.Source008.accepted
  · exact MomentChecks.Source009.accepted
  · exact MomentChecks.Source010.accepted
  · exact MomentChecks.Source011.accepted
  · exact MomentChecks.Source012.accepted
  · exact MomentChecks.Source013.accepted
  · exact MomentChecks.Source014.accepted
  · exact MomentChecks.Source015.accepted
  · exact MomentChecks.Source016.accepted
  · exact MomentChecks.Source017.accepted
  · exact MomentChecks.Source018.accepted
  · exact MomentChecks.Source019.accepted
  · exact MomentChecks.Source020.accepted

theorem checked : CompactGeneralOrdinary.check (upperRadiusQ^2) rows=true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,h,he⟩ := List.mem_iff_getElem.mp hx
  rw [← he]
  exact each ⟨i,by simpa only [row_count] using h⟩

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.Block000
