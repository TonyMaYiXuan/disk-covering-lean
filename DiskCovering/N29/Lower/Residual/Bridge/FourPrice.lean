module

public import DiskCovering.N29.Lower.Residual.Bridge.CompactTrig
public import DiskCovering.N29.Lower.Classification.SharpShellData
meta import DiskCovering.N29.Lower.Residual.Bridge.CompactTrig
meta import DiskCovering.N29.Lower.Classification.SharpShellData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour
open DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval

def g : ℚ := 207/20
def p : ℚ := 3931/500
def singleFee : ℚ := 1493/1000
def doubleFee : ℚ := 9486/5000
def tariff (share fee : ℚ) : Price := ⟨g/(2*share),1/share,footCap+fee/share⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem single_checked : six.run (tariff p singleFee) vDomain dDomain 47=true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem double_checked : six.run (tariff (p/2) doubleFee) vDomain dDomain 47=true := by native_decide

noncomputable section

theorem local_single {x W v δ : ℝ} (hv : Contains vDomain v) (ha : Contains dDomain δ) (face : Face x W v δ) :
    (p:ℝ)*beta scale v+(g:ℝ)*δ/2-x^2*Real.sin δ/2≤(p:ℝ)*footCap+singleFee := by
  have b := six.run_sound six_sound (by norm_num [tariff,g,p]) (by norm_num [tariff,p]) 47 single_checked hv ha face
  unfold Charge at b
  norm_num [tariff,p,g,singleFee,footCap] at b ⊢
  linarith only [b]

theorem local_double {x W v δ : ℝ} (hv : Contains vDomain v) (ha : Contains dDomain δ) (face : Face x W v δ) :
    (p:ℝ)/2*beta scale v+(g:ℝ)*δ/2-x^2*Real.sin δ/2≤(p:ℝ)/2*footCap+doubleFee := by
  have b := six.run_sound six_sound (by norm_num [tariff,g,p]) (by norm_num [tariff,p]) 47 double_checked hv ha face
  unfold Charge at b
  norm_num [tariff,p,g,doubleFee,footCap] at b ⊢
  linarith only [b]

end
end DiskCovering.N29.Lower.Residual.Bridge.Classification.BridgeFour
