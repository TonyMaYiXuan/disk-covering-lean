module

public import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Predicate
meta import DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Predicate

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem rangeChecked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 0 512 = true := by
  native_decide

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block000

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 0 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 0 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block000
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block001

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 64 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 64 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block001
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block002

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 128 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 128 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block002
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block003

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 192 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 192 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block003
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block004

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 256 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 256 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block004
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block005

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 320 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 320 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block005
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block006

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 384 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 384 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block006
end

section
namespace DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block007

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 448 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.gate 448 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.Elimination.TenSupportChecks.Residual.B15TenSupportChecks.Block007
end
