module

public import DiskCovering.N29.Lower.B15.JointHighData
public import DiskCovering.N29.Lower.B15.DeepPairCap
public import DiskCovering.N29.Lower.B15.MarkedStarBudget
public import DiskCovering.N29.Lower.B15.Four.HighStar
meta import DiskCovering.N29.Lower.B15.JointHighData
meta import DiskCovering.N29.Lower.B15.DeepPairCap
meta import DiskCovering.N29.Lower.B15.MarkedStarBudget
meta import DiskCovering.N29.Lower.B15.Four.HighStar

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.B17Unit22 DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Wheel.WheelTriangleGeometry
open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators

def leaf (T : Bounds):Bool:=decide (0≤T.lo ∧ T.hi≤11/7 ∧ 2*sineTop T 1+sineTop T 2-(143/100)*T.lo≤1295/1000)
def search (T : Bounds):ℕ→Bool
  | 0=>leaf T
  | n+1=>leaf T || (search (leftHalf T) n && search (rightHalf T) n)

theorem scalar {T : Bounds} {φ : ℝ} (n : ℕ) (test : search T n=true) (mem : Contains T φ) :
    2*g φ-(143/100)*φ≤1295/1000:=by
  have stop {B : Bounds} (check : leaf B=true) (inB : Contains B φ) : 2*g φ-(143/100)*φ≤1295/1000:=by
    obtain ⟨lo,hi,paid⟩:=of_decide_eq_true check
    have a:=sine_le inB lo hi (k:=1) (by norm_num) (by norm_num)
    have b:=sine_le inB lo hi (k:=2) (by norm_num) (by norm_num)
    norm_num only [Rat.cast_one,one_mul,Rat.cast_ofNat] at a b
    have bound := (Rat.cast_le (K:=ℝ)).2 paid
    push_cast at bound
    unfold g;linarith only [a,b,bound,inB.1]
  induction n generalizing T with
  | zero=>exact stop test mem
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp test with yes|branch
    · exact stop yes mem
    · obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp branch
      exact (midpoint_cases mem).elim (fun h=>ih a h) (fun h=>ih b h)

theorem sample_passes : leaf sample=true:=by native_decide
theorem checked : search ⟨0,11/7⟩ depth=true:=by native_decide

theorem endpoints (φ : ℝ) (lo : 0≤φ) (hi : φ≤Real.pi/2) :
    2*g φ+((-66/100:ℝ)-77/100)*φ≤1295/1000 ∧
    2*Real.sin φ+(-66/100)*Real.pi-((-66/100)+77/100)*φ≤1295/1000:=by
  have first:=scalar depth checked (φ:=φ) (show Contains ⟨0,11/7⟩ φ from ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩)
  exact ⟨by linarith only [first],by linarith only [Real.sin_le_one φ,lo,hi,Real.pi_gt_d6]⟩

theorem one_grid : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts (-66) 0 0 oneCap=true:=by native_decide
theorem two_grid : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 (-66) (-66) twoCap=true:=by native_decide

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh
