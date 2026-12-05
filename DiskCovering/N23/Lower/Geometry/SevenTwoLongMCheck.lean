module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongMData
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Check
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort02Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongMData
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort02Check

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Geometry.SevenTwoLongMCheck
open SupportCapacity DiskCovering.Interval

open SevenTwoLongMData

theorem band00_checked : SevenTwoLongCertificate.check band00 = true := by
  apply SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact SevenTwoLongPort01Check.checked
  · native_decide
  · decide +kernel

theorem band01_checked : SevenTwoLongCertificate.check band01 = true := by
  apply SevenTwoLongCertificate.checked_of_components
  · native_decide
  · native_decide
  · exact SevenTwoLongPort02Check.checked
  · native_decide
  · decide +kernel

theorem row_checked (i : Fin 2) : SevenTwoLongCertificate.check (row i) = true := by
  fin_cases i
  · exact (congrArg SevenTwoLongCertificate.check (show row (0 : Fin 2) = band00 from rfl)).trans band00_checked
  · exact (congrArg SevenTwoLongCertificate.check (show row (1 : Fin 2) = band01 from rfl)).trans band01_checked

theorem row_kind (i : Fin 2) : (row i).kind = .M := by
  have h : ∀ i : Fin 2,(row i).kind = .M := by decide +kernel
  exact h i

theorem row_limit (i : Fin 2) : (row i).bound ≤ SevenTwoLongCommonData.limitM := by
  have h : ∀ i : Fin 2,(row i).bound ≤ SevenTwoLongCommonData.limitM := by decide +kernel
  exact h i

end DiskCovering.N23.Geometry.SevenTwoLongMCheck
