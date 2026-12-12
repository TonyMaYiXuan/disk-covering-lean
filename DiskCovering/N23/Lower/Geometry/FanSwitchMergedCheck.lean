module

public import DiskCovering.N23.Lower.Geometry.FanSwitchMergedData
public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchMergedData
meta import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.FanSwitchMergedCheck
open DiskCovering.N23.Lower.Geometry.FanSwitchMergedData

theorem pair00_checked : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check pair00Row
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair01_checked : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check pair01Row
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair02_checked : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check pair02Row
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair03_checked : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check pair03Row
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair04_checked : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check pair04Row
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by native_decide

theorem pair05_checked : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check pair05Row
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by native_decide

theorem row_checked (i j : Fin 3) : DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate.check (row i j)
    DiskCovering.N23.Lower.Geometry.FanSwitchCommonData.normal.intercept = true := by
  fin_cases i <;> fin_cases j <;> first
    | exact pair00_checked
    | exact pair01_checked
    | exact pair02_checked
    | exact pair03_checked
    | exact pair04_checked
    | exact pair05_checked

theorem row_groups (i j : Fin 3) :
    (row i j).product = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.lower i*DiskCovering.N23.Lower.Geometry.FanSwitchGroups.lower j ∧
      (row i j).weight = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.weight i+DiskCovering.N23.Lower.Geometry.FanSwitchGroups.weight j ∧
      (row i j).limit = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.limit i+DiskCovering.N23.Lower.Geometry.FanSwitchGroups.limit j := by
  have h : ∀ i j : Fin 3,
      (row i j).product = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.lower i*DiskCovering.N23.Lower.Geometry.FanSwitchGroups.lower j ∧
      (row i j).weight = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.weight i+DiskCovering.N23.Lower.Geometry.FanSwitchGroups.weight j ∧
      (row i j).limit = DiskCovering.N23.Lower.Geometry.FanSwitchGroups.limit i+DiskCovering.N23.Lower.Geometry.FanSwitchGroups.limit j := by decide +kernel
  exact h i j

end DiskCovering.N23.Lower.Geometry.FanSwitchMergedCheck
