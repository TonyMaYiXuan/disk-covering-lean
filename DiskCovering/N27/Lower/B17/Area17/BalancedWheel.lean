module

public import DiskCovering.N27.Lower.B17.Area17.BalancedWheelCheck
meta import DiskCovering.N27.Lower.B17.Area17.BalancedWheelCheck

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedWheel

open BalancedWheelData BalancedWheelCheck

def modes := Balanced.unionModes [Balanced.modes BalancedSources.cycles rows0 checked0, Balanced.modes BalancedSources.cycles rows1 checked1, Balanced.modes BalancedSources.cycles rows2 checked2, Balanced.modes BalancedSources.cycles rows3 checked3, Balanced.modes BalancedSources.cycles rows4 checked4, Balanced.modes BalancedSources.cycles rows5 checked5, Balanced.modes BalancedSources.cycles rows6 checked6, Balanced.modes BalancedSources.cycles rows7 checked7, Balanced.modes BalancedSources.cycles rows8 checked8, Balanced.modes BalancedSources.cycles rows9 checked9, Balanced.modes BalancedSources.cycles rows10 checked10]

private theorem complete : modes.val=List.finRange 256 := by native_decide

theorem paid : Balanced.Universal Balanced.whole := Balanced.wheel modes complete

end DiskCovering.N27.Classification.Area17.BalancedWheel
