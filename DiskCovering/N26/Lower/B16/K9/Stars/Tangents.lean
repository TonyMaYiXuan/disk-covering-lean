module

public import DiskCovering.N26.Lower.B16.K9.Stars.Geometry
public import DiskCovering.N26.Lower.B15.K10.Core.PinEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Ring.Residual.B16Ring Caps.Residual.B16Caps.Fans DiskCovering.Geometry.UnitDiskVoronoi

def grid : ℤ := 10000000
def piLow : ℚ := 3141592653589793238/10^18
def piHigh : ℚ := 3141592653589793239/10^18

structure Tariff where
  q : ℚ
  sinLo : ℚ
  sinHi : ℚ
  cosHi : ℚ
  slope : ℤ
  fee : ℤ
  deriving DecidableEq, Inhabited

def Tariff.ok (r : Tariff) : Bool :=
  (decide (0≤r.q ∧ r.q≤1/2 ∧ 0≤r.sinLo ∧
    (r.slope:ℚ)≤(grid:ℚ)*2*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u*piLow*r.sinLo ∧
    (grid:ℚ)*2*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u*(r.cosHi+piHigh*r.sinHi*r.q)≤r.fee) &&
    DiskCovering.Exact.Interval.RationalTrig50.checkSinPi r.q ⟨r.sinLo,r.sinHi⟩) &&
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi r.q ⟨-1,r.cosHi⟩

noncomputable section
theorem Tariff.holds {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (cap : R≤workingUpper)
    {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs) (inj : Function.Injective T.label)
    {i j : Center} (active : j∈adjacentLabels fs i) {r : Tariff} (ok : r.ok=true) :
    (grid:ℝ)*length (vsub (D.center (T.label j)) (D.center (T.label i))) +
      (r.slope:ℝ)*angle T i j≤r.fee := by
  obtain ⟨both,cs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨base,sn⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨q0,q1,s0,slope,fee⟩ := of_decide_eq_true base
  have hs := DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound sn
  have hc := (DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound cs).2
  have rq0 : 0≤(r.q:ℝ) := by exact_mod_cast q0
  have rq1 : (r.q:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr q1
  have rs0 : 0≤(r.sinLo:ℝ) := by exact_mod_cast s0
  have rsL : (r.slope:ℝ)≤(grid:ℝ)*2*workingUpper*(piLow:ℝ)*(r.sinLo:ℝ) := by
    have U : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
    rw [←U]; exact_mod_cast slope
  have rsU : (grid:ℝ)*2*workingUpper*((r.cosHi:ℝ)+(piHigh:ℝ)*(r.sinHi:ℝ)*(r.q:ℝ))≤(r.fee:ℝ) := by
    have U : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
    rw [←U]; exact_mod_cast fee
  have pL : (piLow:ℝ)≤Real.pi := by norm_num [piLow]; linarith only [Real.pi_gt_d20]
  have pH : Real.pi≤(piHigh:ℝ) := by norm_num [piHigh]; linarith only [Real.pi_lt_d20]
  have ll := mul_le_mul pL hs.1 rs0 Real.pi_pos.le
  have hh := mul_le_mul pH hs.2 (rs0.trans hs.1) (Real.pi_pos.le.trans pH)
  have p : 0≤(grid:ℝ)*2*workingUpper := mul_nonneg (by norm_num [grid]) workingUpper_pos.le
  have sl : (r.slope:ℝ)≤(grid:ℝ)*2*workingUpper*(Real.pi*Real.sin (Real.pi*r.q)) := by
    have v := mul_le_mul_of_nonneg_left ll p
    linarith only [rsL,v]
  have top := mul_le_mul_of_nonneg_left (add_le_add hc (mul_le_mul_of_nonneg_right hh rq0)) p
  have sep := active_edge D cap T inj active ⟨rq0,rq1⟩
  have edged := mul_le_mul_of_nonneg_left sep (show 0≤(grid:ℝ) by norm_num [grid])
  have pay := mul_le_mul_of_nonneg_right sl (angle_box T i j).1
  nlinarith only [edged,pay,top,rsU]
end

end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
