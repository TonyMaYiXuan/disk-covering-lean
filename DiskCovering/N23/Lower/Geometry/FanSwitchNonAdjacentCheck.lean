module

public import DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentData
public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentCheck
open DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentData

theorem band00_checked : band00Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band01_checked : band01Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band02_checked : band02Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band03_checked : band03Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band04_checked : band04Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band05_checked : band05Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band06_checked : band06Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem band07_checked : band07Row.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  native_decide

theorem row_checked (i : Fin 8) : (row i).check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost = true := by
  fin_cases i
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (0 : Fin 8) = band00Row from rfl)).trans band00_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (1 : Fin 8) = band01Row from rfl)).trans band01_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (2 : Fin 8) = band02Row from rfl)).trans band02_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (3 : Fin 8) = band03Row from rfl)).trans band03_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (4 : Fin 8) = band04Row from rfl)).trans band04_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (5 : Fin 8) = band05Row from rfl)).trans band05_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (6 : Fin 8) = band06Row from rfl)).trans band06_checked
  · exact (congrArg (fun q : DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.NonAdjacent =>
      q.check DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.repeatedCost) (show row (7 : Fin 8) = band07Row from rfl)).trans band07_checked

end DiskCovering.N23.Lower.Geometry.FanSwitchNonAdjacentCheck
