module

public import DiskCovering.N23.Root.Constants
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent
meta import DiskCovering.N23.Root.Constants
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityThirdTangent

@[expose] public section

/-! Two exact full-domain tangent certificates. Generated from the fixed
N23 analytic tangent locations; no mesh or topology enumeration. -/
namespace DiskCovering.N23.Lower.Classification.CapacityInput
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate

def price : ℚ := 1570796327 / 10^9
def singleCost : ℚ := 121 / 1000
def repeatCost : ℚ := 23 / 125

def single : Certificate where
  kind := .F
  anchor := (375164329 / 5000000000)
  value := (645705767 / 5000000000)
  intercept := (1236581299395053761 / 5000000000000000000)
  price := (1570796327 / 1000000000)
  sinAnchor := ⟨(23354576073508017 / 100000000000000000), (11677288036754009 / 50000000000000000)⟩
  cosAnchor := ⟨(97234581175766509 / 100000000000000000), (9723458117576651 / 10000000000000000)⟩
  sinValue := ⟨(39467021189578921 / 100000000000000000), (19733510594789461 / 50000000000000000)⟩
  root := ⟨(8906889625025343 / 100000000000000000), (4453444812512673 / 50000000000000000)⟩
  radialProfileRoot := ⟨(116403875985239027 / 50000000000000000), (232807751970478073 / 100000000000000000)⟩

theorem single_checked : check upperRadiusQ gapCap single = true := by
  native_decide

def repeated : Certificate where
  kind := .G
  anchor := (183306427 / 2500000000)
  value := (971838481 / 5000000000)
  intercept := (1551581299395053761 / 5000000000000000000)
  price := (1570796327 / 1000000000)
  sinAnchor := ⟨(4566359036425827 / 20000000000000000), (1426987198883071 / 6250000000000000)⟩
  cosAnchor := ⟨(97358662320110503 / 100000000000000000), (12169832790013813 / 12500000000000000)⟩
  sinValue := ⟨(2866894562607353 / 5000000000000000), (57337891252147061 / 100000000000000000)⟩
  root := ⟨(1271551925349013 / 12500000000000000), (2543103850698027 / 25000000000000000)⟩
  radialProfileRoot := ⟨(57155245836085601 / 20000000000000000), (28577622918042803 / 10000000000000000)⟩

theorem repeated_checked : check upperRadiusQ gapCap repeated = true := by
  native_decide

end DiskCovering.N23.Lower.Classification.CapacityInput
