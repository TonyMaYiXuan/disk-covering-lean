module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongNData
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongNData
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongNCheck
open Energy.SupportCapacity Exact.Interval

open DiskCovering.N23.Lower.Geometry.SevenTwoLongNData

theorem band00_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band00 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked
  · native_decide
  · decide +kernel

theorem band01_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band01 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked
  · native_decide
  · decide +kernel

theorem band02_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band02 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked
  · native_decide
  · decide +kernel

theorem band03_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band03 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked
  · native_decide
  · decide +kernel

theorem band04_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band04 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked
  · native_decide
  · decide +kernel

theorem band05_checked : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check band05 = true := by
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked
  · native_decide
  · decide +kernel

theorem row_checked (i : Fin 6) : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (row i) = true := by
  fin_cases i
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (0 : Fin 6) = band00 from rfl)).trans band00_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (1 : Fin 6) = band01 from rfl)).trans band01_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (2 : Fin 6) = band02 from rfl)).trans band02_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (3 : Fin 6) = band03 from rfl)).trans band03_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (4 : Fin 6) = band04 from rfl)).trans band04_checked
  · exact (congrArg DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check (show row (5 : Fin 6) = band05 from rfl)).trans band05_checked

theorem row_kind (i : Fin 6) : (row i).kind = .N := by
  have h : ∀ i : Fin 6,(row i).kind = .N := by decide +kernel
  exact h i

theorem row_limit (i : Fin 6) : (row i).bound ≤ DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData.limitN := by
  have h : ∀ i : Fin 6,(row i).bound ≤ DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData.limitN := by decide +kernel
  exact h i

end DiskCovering.N23.Lower.Geometry.SevenTwoLongNCheck
