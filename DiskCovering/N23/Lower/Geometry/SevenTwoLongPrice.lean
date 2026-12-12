module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongNCheck
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongMCheck
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongTCheck
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongNCoverage
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongMCoverage
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongTCoverage
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongSound

@[expose] public section

/-! The accepted twelve bands cover every original shallow radius, and
the three exact terminal budgets share one outside normal/port price. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice
open Root (U gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData
noncomputable section

theorem band_exists (k : Kind) {s : ℝ} (hs : s∈Set.Icc (1 : ℝ) 5) :
    ∃ d : Certificate,check d=true ∧ d.kind=k ∧ (d.bound : ℝ) ≤ (limit k : ℝ) ∧
      (d.radius.lower : ℝ) ≤ s ∧ s ≤ (d.radius.upper : ℝ) := by
  cases k with
  | N =>
    obtain ⟨i,hi⟩ := DiskCovering.N23.Lower.Geometry.SevenTwoLongNCoverage.cover hs
    exact ⟨DiskCovering.N23.Lower.Geometry.SevenTwoLongNData.row i,DiskCovering.N23.Lower.Geometry.SevenTwoLongNCheck.row_checked i,
      DiskCovering.N23.Lower.Geometry.SevenTwoLongNCheck.row_kind i,by exact_mod_cast DiskCovering.N23.Lower.Geometry.SevenTwoLongNCheck.row_limit i,hi⟩
  | M =>
    obtain ⟨i,hi⟩ := DiskCovering.N23.Lower.Geometry.SevenTwoLongMCoverage.cover hs
    exact ⟨DiskCovering.N23.Lower.Geometry.SevenTwoLongMData.row i,DiskCovering.N23.Lower.Geometry.SevenTwoLongMCheck.row_checked i,
      DiskCovering.N23.Lower.Geometry.SevenTwoLongMCheck.row_kind i,by exact_mod_cast DiskCovering.N23.Lower.Geometry.SevenTwoLongMCheck.row_limit i,hi⟩
  | T =>
    obtain ⟨i,hi⟩ := DiskCovering.N23.Lower.Geometry.SevenTwoLongTCoverage.cover hs
    exact ⟨DiskCovering.N23.Lower.Geometry.SevenTwoLongTData.row i,DiskCovering.N23.Lower.Geometry.SevenTwoLongTCheck.row_checked i,
      DiskCovering.N23.Lower.Geometry.SevenTwoLongTCheck.row_kind i,by exact_mod_cast DiskCovering.N23.Lower.Geometry.SevenTwoLongTCheck.row_limit i,hi⟩

theorem outside_normal {a p v : ℝ} (ha : a∈physicalDomain U)
    (hp : p∈Set.Icc (0 : ℝ) (1/2)) (hv : v≤E U a p) :
    v-(eta : ℝ)*p+((outerPrice : ℝ)+(arcPrice : ℝ))*a ≤ (normal.intercept : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.sound DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck.normal_checked
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha hp
  rcases DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck.normal_shape with ⟨hk,hη,hprice⟩
  rw [hk,hη,hprice] at h
  change E U a p ≤ _ at h
  push_cast at h
  linarith only [hv,h]

theorem outside_port {a p v : ℝ} (ha : a∈physicalDomain U)
    (hp : p∈Set.Icc (0 : ℝ) (1/2)) (hv : v≤DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort a p) :
    v-(eta : ℝ)*p/2+((outerPrice : ℝ)+(arcPrice : ℝ))*a ≤ (port.bound : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.PortSecantCertificate.bound DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck.port_checked ha hp
  rcases DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck.port_shape with ⟨hc,hn,hs,ht,hη,hprice⟩
  rw [hη,hprice] at h
  unfold DiskCovering.N23.Lower.Geometry.PortSecantCertificate.shadow at h
  rw [hc,hn,hs,ht] at h
  push_cast at h
  simp only [one_mul,zero_mul,add_zero] at h
  simp only [DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort, DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal, DiskCovering.N23.Lower.Geometry.VariableShadow.value,
    profile, basicCapacity, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span] at hv h
  linarith only [hv,h]

theorem budget (k : Kind) : 2*(eta : ℝ)+(outerPrice : ℝ)*(2*(gapCap : ℝ)-1)+
    (arcPrice : ℝ)*(6*(gapCap : ℝ)-1)+
      ((4-k.normalCount : ℕ) : ℝ)*(normal.intercept : ℝ)+
      (k.normalCount : ℝ)*(port.bound : ℝ)+(limitN : ℝ)+(limit k : ℝ)<1 := by
  exact_mod_cast DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck.budget k

end
end DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice
