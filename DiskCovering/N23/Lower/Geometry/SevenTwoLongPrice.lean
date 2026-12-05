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
namespace DiskCovering.N23.Geometry.SevenTwoLongPrice

open SupportCapacity SevenTwoLongCertificate SevenTwoLongCommonData
noncomputable section

theorem band_exists (k : Kind) {s : ℝ} (hs : s∈Set.Icc (1 : ℝ) 5) :
    ∃ d : Certificate,check d=true ∧ d.kind=k ∧ (d.bound : ℝ) ≤ (limit k : ℝ) ∧
      (d.radius.lower : ℝ) ≤ s ∧ s ≤ (d.radius.upper : ℝ) := by
  cases k with
  | N =>
    obtain ⟨i,hi⟩ := SevenTwoLongNCoverage.cover hs
    exact ⟨SevenTwoLongNData.row i,SevenTwoLongNCheck.row_checked i,
      SevenTwoLongNCheck.row_kind i,by exact_mod_cast SevenTwoLongNCheck.row_limit i,hi⟩
  | M =>
    obtain ⟨i,hi⟩ := SevenTwoLongMCoverage.cover hs
    exact ⟨SevenTwoLongMData.row i,SevenTwoLongMCheck.row_checked i,
      SevenTwoLongMCheck.row_kind i,by exact_mod_cast SevenTwoLongMCheck.row_limit i,hi⟩
  | T =>
    obtain ⟨i,hi⟩ := SevenTwoLongTCoverage.cover hs
    exact ⟨SevenTwoLongTData.row i,SevenTwoLongTCheck.row_checked i,
      SevenTwoLongTCheck.row_kind i,by exact_mod_cast SevenTwoLongTCheck.row_limit i,hi⟩

theorem outside_normal {a p v : ℝ} (ha : a∈physicalDomain U)
    (hp : p∈Set.Icc (0 : ℝ) (1/2)) (hv : v≤E U a p) :
    v-(eta : ℝ)*p+((outerPrice : ℝ)+(arcPrice : ℝ))*a ≤ (normal.intercept : ℝ) := by
  have h := EarPriceCertificate.sound SevenTwoLongCommonCheck.normal_checked
    CapEndpointEnvelope.maxArc_le_gapCap ha hp
  rcases SevenTwoLongCommonCheck.normal_shape with ⟨hk,hη,hprice⟩
  rw [hk,hη,hprice] at h
  change E U a p ≤ _ at h
  push_cast at h
  linarith only [hv,h]

theorem outside_port {a p v : ℝ} (ha : a∈physicalDomain U)
    (hp : p∈Set.Icc (0 : ℝ) (1/2)) (hv : v≤SharedEarPhase.phasePort a p) :
    v-(eta : ℝ)*p/2+((outerPrice : ℝ)+(arcPrice : ℝ))*a ≤ (port.bound : ℝ) := by
  have h := PortSecantCertificate.bound SevenTwoLongCommonCheck.port_checked ha hp
  rcases SevenTwoLongCommonCheck.port_shape with ⟨hc,hn,hs,ht,hη,hprice⟩
  rw [hη,hprice] at h
  unfold PortSecantCertificate.shadow at h
  rw [hc,hn,hs,ht] at h
  push_cast at h
  simp only [one_mul,zero_mul,add_zero] at h
  simp only [SharedEarPhase.phasePort, SharedEarShadow.normal, VariableShadow.value,
    profile, basicCapacity, BasicKind.shift, BasicKind.span] at hv h
  linarith only [hv,h]

theorem budget (k : Kind) : 2*(eta : ℝ)+(outerPrice : ℝ)*(2*(gapCap : ℝ)-1)+
    (arcPrice : ℝ)*(6*(gapCap : ℝ)-1)+
      ((4-k.normalCount : ℕ) : ℝ)*(normal.intercept : ℝ)+
      (k.normalCount : ℝ)*(port.bound : ℝ)+(limitN : ℝ)+(limit k : ℝ)<1 := by
  exact_mod_cast SevenTwoLongCommonCheck.budget k

end
end DiskCovering.N23.Geometry.SevenTwoLongPrice
