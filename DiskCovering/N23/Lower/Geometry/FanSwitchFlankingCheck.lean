module

public import DiskCovering.N23.Lower.Geometry.FanSwitchFlankingData
public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchFlankingData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.FanSwitchFlankingCheck
open DiskCovering.N23.Lower.Geometry.FanSwitchFlankingData

theorem band00_checked : band00Row.check = true := by
  native_decide

theorem band01_checked : band01Row.check = true := by
  native_decide

theorem band02_checked : band02Row.check = true := by
  native_decide

theorem band03_checked : band03Row.check = true := by
  native_decide

theorem band04_checked : band04Row.check = true := by
  native_decide

theorem band05_checked : band05Row.check = true := by
  native_decide

theorem band06_checked : band06Row.check = true := by
  native_decide

theorem band07_checked : band07Row.check = true := by
  native_decide

theorem band08_checked : band08Row.check = true := by
  native_decide

theorem band09_checked : band09Row.check = true := by
  native_decide

theorem band10_checked : band10Row.check = true := by
  native_decide

theorem row_checked (i : Fin 11) : (row i).check = true := by
  fin_cases i
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (0 : Fin 11) = band00Row from rfl)).trans band00_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (1 : Fin 11) = band01Row from rfl)).trans band01_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (2 : Fin 11) = band02Row from rfl)).trans band02_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (3 : Fin 11) = band03Row from rfl)).trans band03_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (4 : Fin 11) = band04Row from rfl)).trans band04_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (5 : Fin 11) = band05Row from rfl)).trans band05_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (6 : Fin 11) = band06Row from rfl)).trans band06_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (7 : Fin 11) = band07Row from rfl)).trans band07_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (8 : Fin 11) = band08Row from rfl)).trans band08_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (9 : Fin 11) = band09Row from rfl)).trans band09_checked
  · exact (congrArg FanSwitchPriceCertificate.Flanking.check (show row (10 : Fin 11) = band10Row from rfl)).trans band10_checked

theorem row_group (i : Fin 11) :
    DiskCovering.N23.Lower.Geometry.FanSwitchGroups.lower (group i) ≤ (row i).radius.lower ∧
      (row i).weight = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.weight (group i) ∧
      (row i).limit = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.limit (group i) := by
  have h : ∀ j : Fin 11,
      DiskCovering.N23.Lower.Geometry.FanSwitchGroups.lower (group j) ≤ (row j).radius.lower ∧
      (row j).weight = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.weight (group j) ∧
      (row j).limit = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.limit (group j) := by decide +kernel
  exact h i

end DiskCovering.N23.Lower.Geometry.FanSwitchFlankingCheck
