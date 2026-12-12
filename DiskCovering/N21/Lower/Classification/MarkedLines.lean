module

public import DiskCovering.N21.Lower.Classification.MarkedPointCertificate
meta import DiskCovering.N21.Lower.Classification.MarkedPointCertificate
public import DiskCovering.N21.Lower.Classification.SupportLines
meta import DiskCovering.N21.Lower.Classification.SupportLines

@[expose] public section

/-! Actual J/M reference data from the original B13 resource certificate.
Both are checked against the same physical U and full marked domain. -/

namespace DiskCovering.N21.Lower.Classification.Capacity.MarkedLines

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Exact.Interval

def b13JBase : DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate.Certificate where
  repeated := false
  reference := 1987807/62500000
  price := 0
  intercept := 1
  cosRef := ⟨4975061702517886119/5000000000000000000, 9950123405035772239/10000000000000000000⟩
  sinRef := ⟨498759517342609113/5000000000000000000, 997519034685218227/10000000000000000000⟩
  rootRadial := ⟨486364379741801009/2000000000000000000, 1215910949354502523/5000000000000000000⟩
  rootOuter := ⟨980449957992105659/625000000000000000, 7843599663936845277/5000000000000000000⟩
  valueHi := 90322165253295101/500000000000000000
  sinValue := ⟨5375348048805145187/10000000000000000000, 1343837012201286297/2500000000000000000⟩

def b13J : DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.Certificate where
  double := false
  base := b13JBase
  price := 1
  intercept := 181957/1000000
  acosHi := 59828629261879723/500000000000000000
  cosValue := ⟨9301723264433864677/10000000000000000000, 4650861632216932339/5000000000000000000⟩
  acosRoot := ⟨3671231988296273253/10000000000000000000, 229451999268517079/625000000000000000⟩

theorem b13J_checked : DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.check b13J = true := by native_decide

theorem b13JBase_checked : DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate.check b13JBase = true :=
  DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.base_checked b13J b13J_checked

theorem b13J_line : CapacityLine .markedSingle
    (1 : ℝ) (181957/1000000 : ℝ) := by
  simpa [b13J] using DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.check_sound b13J b13J_checked

def b13MBase : DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate.Certificate where
  repeated := false
  reference := 17157317/500000000
  price := 0
  intercept := 1
  cosRef := ⟨4970974623428843091/5000000000000000000, 9941949246857686183/10000000000000000000⟩
  sinRef := ⟨1075939205023167881/10000000000000000000, 537969602511583941/5000000000000000000⟩
  rootRadial := ⟨2398156958727704609/10000000000000000000, 239815695872770461/1000000000000000000⟩
  rootOuter := ⟨1975260857177643749/1250000000000000000, 7901043428710575001/5000000000000000000⟩
  valueHi := 89796573077738581/500000000000000000
  sinValue := ⟨267373581878427497/500000000000000000, 5347471637568549941/10000000000000000000⟩

def b13M : DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.Certificate where
  double := true
  base := b13MBase
  price := 1
  intercept := 53319/200000
  acosHi := 13122490525557367/200000000000000000
  cosValue := ⟨1223538524977058927/1250000000000000000, 4894154099908235709/5000000000000000000⟩
  acosRoot := ⟨16373681487862167/80000000000000000, 2046710185982770889/10000000000000000000⟩

theorem b13M_checked : DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.check b13M = true := by native_decide

theorem b13MBase_checked : DiskCovering.N21.Lower.Classification.Capacity.ScalarPointCertificate.check b13MBase = true :=
  DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.base_checked b13M b13M_checked

theorem b13M_line : CapacityLine .markedDouble
    (1 : ℝ) (53319/200000 : ℝ) := by
  simpa [b13M] using DiskCovering.N21.Lower.Classification.Capacity.MarkedPointCertificate.check_sound b13M b13M_checked

end DiskCovering.N21.Lower.Classification.Capacity.MarkedLines
