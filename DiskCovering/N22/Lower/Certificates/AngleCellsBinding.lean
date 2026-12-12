module

public import DiskCovering.N22.Lower.Certificates.D3FanCerts

@[expose] public section

namespace DiskCovering.N22.Lower.Certificates.AngleCells

theorem distance_one_binding :
    twoFanCells 1=[DiskCovering.N22.Lower.Certificates.D3TwoFans1Cell0.boxData] := by decide +kernel

theorem distance_two_binding :
    twoFanCells 2=[DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell0.boxData, DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell1.boxData] := by decide +kernel

theorem distance_three_binding : twoFanCells 3=
    [DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.boxData, DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell1.boxData,
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell2.boxData, DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell3.boxData] := by decide +kernel

end DiskCovering.N22.Lower.Certificates.AngleCells
