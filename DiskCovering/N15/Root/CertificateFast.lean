module

public import DiskCovering.N15.Root.IntegerArrayCheck
public import DiskCovering.N15.Root.CertificateAssembly
meta import DiskCovering.N15.Root.IntegerArrayCheck
meta import DiskCovering.N15.Root.CertificateAssembly

@[expose] public section

/-! One-pass array evaluation of the actual certificate and its input guards. -/
namespace DiskCovering.N15.Root

def Certificate.checkArrays (c : Certificate) : Bool :=
  c.integerGuards && c.integerBothArrays

theorem Certificate.checkArrays_eq (c : Certificate) : c.checkArrays = c.checkInteger := by
  unfold Certificate.checkArrays
  rw [c.integerBothArrays_eq]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_checkArrays : actual.checkArrays = true := by
  native_decide

theorem actual_integer_check_fast : actual.checkInteger = true := by
  rw [← actual.checkArrays_eq]
  exact actual_checkArrays

theorem actual_check_fast : check actual = true :=
  actual_check_of_integer actual_integer_check_fast

theorem actual_outer_rowBounds_fast : actual.RowBounds 60 :=
  (actual_rowBounds_of_integer actual_integer_check_fast).1

theorem actual_tight_rowBounds_fast : actual.RowBounds 80 :=
  (actual_rowBounds_of_integer actual_integer_check_fast).2

end DiskCovering.N15.Root
