module

public import DiskCovering.N27.Lower.B15.K10.FrontChecks.CheckRange
meta import DiskCovering.N27.Lower.B15.K10.FrontChecks.CheckRange

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem rangeChecked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 0 1536 = true := by
  rw [← DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.checkRange_eq]
  native_decide

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block000

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 0 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 0 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block000
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block001

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 64 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 64 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block001
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block002

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 128 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 128 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block002
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block003

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 192 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 192 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block003
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block004

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 256 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 256 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block004
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block005

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 320 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 320 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block005
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block006

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 384 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 384 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block006
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block007

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 448 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 448 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block007
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block008

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 512 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 512 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block008
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block009

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 576 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 576 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block009
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block010

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 640 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 640 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block010
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block011

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 704 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 704 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block011
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block012

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 768 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 768 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block012
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block013

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 832 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 832 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block013
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block014

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 896 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 896 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block014
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block015

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 960 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 960 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block015
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block016

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1024 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1024 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block016
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block017

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1088 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1088 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block017
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block018

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1152 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1152 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block018
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block019

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1216 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1216 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block019
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block020

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1280 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1280 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block020
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block021

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1344 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1344 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block021
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block022

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1408 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1408 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block022
end

section
namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block023

theorem checked : DiskCovering.Exact.Certificate.FiniteRangeCheck.check DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1472 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.gate 1472 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Part00.rangeChecked i (by omega) (by omega)

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks.Block023
end
