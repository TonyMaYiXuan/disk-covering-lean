module

public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Predicate
meta import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Predicate

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem rangeChecked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 512 512 = true := by
  native_decide

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block008

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 512 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 512 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block008
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block009

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 576 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 576 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block009
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block010

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 640 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 640 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block010
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block011

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 704 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 704 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block011
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block012

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 768 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 768 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block012
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block013

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 832 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 832 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block013
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block014

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 896 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 896 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block014
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block015

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 960 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 960 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block015
end
