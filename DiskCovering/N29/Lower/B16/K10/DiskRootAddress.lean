module

public import DiskCovering.N29.Lower.B16.K10.DiskFirstRoot
meta import DiskCovering.N29.Lower.B16.K10.DiskFirstRoot

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open Geometry.Basic (length)

def secondFace : Face := {0,2,3}
def secondSeed : Complex := insert secondFace {firstRootFace}

def thirdFace : Face := {0,3,10}
def thirdSeed : Complex := insert thirdFace secondSeed

theorem secondFace_at : (branches ({firstRootFace} : Complex))[0]? = some secondFace := by native_decide
theorem thirdFace_at : (branches secondSeed)[0]? = some thirdFace := by native_decide
theorem secondWidth : (branches secondSeed).length ≤ 3 := by native_decide
theorem thirdWidth : (branches thirdSeed).length ≤ 5 := by native_decide

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
