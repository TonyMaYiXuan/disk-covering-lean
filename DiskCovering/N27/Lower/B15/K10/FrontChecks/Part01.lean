module

public import DiskCovering.N27.Lower.B15.K10.FrontChecks.CheckRange
meta import DiskCovering.N27.Lower.B15.K10.FrontChecks.CheckRange

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem rangeChecked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1536 768 = true := by
  rw [← DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.checkRange_eq]
  native_decide

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block024

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1536 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1536 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block024
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block025

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1600 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1600 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block025
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block026

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1664 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1664 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block026
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block027

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1728 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1728 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block027
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block028

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1792 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1792 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block028
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block029

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1856 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1856 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block029
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block030

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1920 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1920 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block030
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block031

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1984 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1984 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block031
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block032

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2048 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2048 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block032
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block033

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2112 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2112 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block033
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block034

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2176 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2176 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block034
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block035

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2240 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 2240 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part01.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block035
end
