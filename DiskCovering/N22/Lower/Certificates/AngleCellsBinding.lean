module

public import DiskCovering.N22.Lower.Certificates.D3TwoFans1Cell0
public import DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell0
public import DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell1
public import DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0
public import DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell1
public import DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell2
public import DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell3

@[expose] public section

namespace DiskCovering.N22.Certificates.AngleCells

theorem distance_one_binding :
    twoFanCells 1=[D3TwoFans1Cell0.boxData] := by decide +kernel

theorem distance_two_binding :
    twoFanCells 2=[D3TwoFans2Cell0.boxData, D3TwoFans2Cell1.boxData] := by decide +kernel

theorem distance_three_binding : twoFanCells 3=
    [D3TwoFans3Cell0.boxData, D3TwoFans3Cell1.boxData,
      D3TwoFans3Cell2.boxData, D3TwoFans3Cell3.boxData] := by decide +kernel

end DiskCovering.N22.Certificates.AngleCells
