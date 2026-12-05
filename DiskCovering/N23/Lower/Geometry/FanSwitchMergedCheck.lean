module

public import DiskCovering.N23.Lower.Geometry.FanSwitchMergedData
public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchMergedData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData

@[expose] public section

namespace DiskCovering.N23.Geometry.FanSwitchMergedCheck
open FanSwitchMergedData

theorem pair00_checked : FanSwitchMergedCertificate.check pair00Row
    FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair01_checked : FanSwitchMergedCertificate.check pair01Row
    FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair02_checked : FanSwitchMergedCertificate.check pair02Row
    FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair03_checked : FanSwitchMergedCertificate.check pair03Row
    FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair04_checked : FanSwitchMergedCertificate.check pair04Row
    FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair05_checked : FanSwitchMergedCertificate.check pair05Row
    FanSwitchCommonData.normal.intercept = true := by native_decide

theorem row_checked (i j : Fin 3) : FanSwitchMergedCertificate.check (row i j)
    FanSwitchCommonData.normal.intercept = true := by
  fin_cases i <;> fin_cases j <;> first
    | exact pair00_checked
    | exact pair01_checked
    | exact pair02_checked
    | exact pair03_checked
    | exact pair04_checked
    | exact pair05_checked

theorem row_groups (i j : Fin 3) :
    (row i j).product = FanSwitchGroups.lower i*FanSwitchGroups.lower j ∧
      (row i j).weight = FanSwitchGroups.weight i+FanSwitchGroups.weight j ∧
      (row i j).limit = FanSwitchGroups.limit i+FanSwitchGroups.limit j := by
  have h : ∀ i j : Fin 3,
      (row i j).product = FanSwitchGroups.lower i*FanSwitchGroups.lower j ∧
      (row i j).weight = FanSwitchGroups.weight i+FanSwitchGroups.weight j ∧
      (row i j).limit = FanSwitchGroups.limit i+FanSwitchGroups.limit j := by decide +kernel
  exact h i j

end DiskCovering.N23.Geometry.FanSwitchMergedCheck
