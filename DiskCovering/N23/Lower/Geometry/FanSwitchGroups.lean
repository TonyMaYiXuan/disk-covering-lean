module

public import DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.FanSwitchGroups

def lower (i : Fin 3) : ℚ := ![1,19/10,41/20] i
def weight (i : Fin 3) : ℚ := ![183/200,7/8,83/100] i
def limit (i : Fin 3) : ℚ := ![3667/10000,1489/4000,37567/100000] i

end DiskCovering.N23.Lower.Geometry.FanSwitchGroups
