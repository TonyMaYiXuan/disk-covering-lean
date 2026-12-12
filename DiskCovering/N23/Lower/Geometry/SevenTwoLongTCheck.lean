module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongTData
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort03Check
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Check
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort05Check
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongTData
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort03Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort05Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Check

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongTCheck
open Energy.SupportCapacity Exact.Interval

open DiskCovering.N23.Lower.Geometry.SevenTwoLongTData

theorem band00_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band00 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort03Check.checked
  · native_decide
  · decide +kernel

theorem band01_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band01 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Check.checked
  · native_decide
  · decide +kernel

theorem band02_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band02 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort05Check.checked
  · native_decide
  · decide +kernel

theorem band03_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band03 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Check.checked
  · native_decide
  · decide +kernel

theorem row_checked (i : Fin 4) : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (row i) = true := by
  fin_cases i
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (0 : Fin 4) = band00 from rfl)).trans band00_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (1 : Fin 4) = band01 from rfl)).trans band01_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (2 : Fin 4) = band02 from rfl)).trans band02_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (3 : Fin 4) = band03 from rfl)).trans band03_checked

theorem row_kind (i : Fin 4) : (row i).kind = .T := by
  have h : ∀ i : Fin 4,(row i).kind = .T := by decide +kernel
  exact h i

theorem row_limit (i : Fin 4) : (row i).bound ≤ DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData.limitT := by
  have h : ∀ i : Fin 4,(row i).bound ≤ DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData.limitT := by decide +kernel
  exact h i

end DiskCovering.N23.Lower.Geometry.SevenTwoLongTCheck
