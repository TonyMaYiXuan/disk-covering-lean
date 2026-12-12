module

public import DiskCovering.N29.Lower.B15.JoinedPairData
meta import DiskCovering.N29.Lower.B15.JoinedPairData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff Geometry.Wheel.WheelTriangleGeometry
open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval
open scoped BigOperators

def piTerm (r : ℤ) : ℚ:=max ((r:ℚ)*(3141592/1000000)) ((r:ℚ)*(3141593/1000000))

def edgeLeaf (r p : ℤ) (T : Bounds) := decide (0≤T.lo ∧ T.hi≤11/7 ∧ -77≤r ∧ r≤77 ∧
  2*sineTop T 1+sineTop T 2+((r:ℚ)-77)*T.lo/100≤(p:ℚ)/1000 ∧
  2*sineTop T 1+piTerm r/100-((r:ℚ)+77)*T.lo/100≤(p:ℚ)/1000)
def edgeRun (r p : ℤ) (T : Bounds) : ℕ→Bool
  | 0=>edgeLeaf r p T
  | k+1=>edgeLeaf r p T || (edgeRun r p (leftHalf T) k && edgeRun r p (rightHalf T) k)

def Endpoints (r p : ℤ) (φ : ℝ) : Prop :=
  2*g φ+((r:ℝ)/100-77/100)*φ≤(p:ℝ)/1000 ∧
  2*Real.sin φ+(r:ℝ)/100*Real.pi-((r:ℝ)/100+77/100)*φ≤(p:ℝ)/1000

theorem edge_sound {r p : ℤ} {T : Bounds} {φ : ℝ} (k : ℕ) (ok : edgeRun r p T k=true) (side : Contains T φ) :
    Endpoints r p φ := by
  have leaf {U : Bounds} (found : edgeLeaf r p U=true) (bounds : Contains U φ) : Endpoints r p φ:=by
    obtain ⟨lo,hi,lower,upper,payA,payB⟩:=of_decide_eq_true found
    have r0 : (r:ℝ)≤77:=by exact_mod_cast upper
    have r1 : (-77:ℝ)≤r:=by exact_mod_cast lower
    have h1:=sine_le bounds lo hi (k:=1) (by norm_num) (by norm_num)
    have h2:=sine_le bounds lo hi (k:=2) (by norm_num) (by norm_num)
    norm_num only [Rat.cast_one,one_mul,Rat.cast_ofNat] at h1 h2
    have a : 2*(sineTop U 1:ℝ)+(sineTop U 2:ℝ)+((r:ℝ)-77)*(U.lo:ℝ)/100≤(p:ℝ)/1000:=by exact_mod_cast payA
    have b : 2*(sineTop U 1:ℝ)+(piTerm r:ℝ)/100-((r:ℝ)+77)*(U.lo:ℝ)/100≤(p:ℝ)/1000:=by exact_mod_cast payB
    have base:=mul_le_mul_of_nonpos_left bounds.1 (show (r:ℝ)-77≤0 by linarith)
    have chord:=mul_le_mul_of_nonneg_left bounds.1 (show 0≤(r:ℝ)+77 by linarith)
    have pi : (r:ℝ)*Real.pi≤(piTerm r:ℝ):=by
      unfold piTerm;push_cast
      rcases le_total 0 (r:ℝ) with non|neg
      · exact (mul_le_mul_of_nonneg_left (show Real.pi≤(3141593/1000000:ℝ) by linarith only [Real.pi_lt_d6]) non).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left (show (3141592/1000000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d6]) neg).trans (le_max_left _ _)
    unfold Endpoints g
    constructor <;> nlinarith only [a,b,base,chord,pi,h1,h2]
  induction k generalizing T with
  | zero=>exact leaf ok side
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with hit|fork
    · exact leaf hit side
    · obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp fork
      exact (midpoint_cases side).elim (fun h=>ih a h) (fun h=>ih b h)

theorem left_curve : edgeRun leftRate leftPair ⟨0,11/7⟩ leftDepth=true:=by native_decide
theorem right_curve : edgeRun rightRate rightPair ⟨0,11/7⟩ rightDepth=true:=by native_decide
theorem simplex_left : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts leftRate 0 0 leftGrid=true:=by native_decide
theorem simplex_right : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts rightRate 0 0 rightGrid=true:=by native_decide
theorem simplex_joint : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts 0 leftRate rightRate jointGrid=true:=by native_decide

theorem curve {r p : ℤ} {k : ℕ} (ok : edgeRun r p ⟨0,11/7⟩ k=true) (φ : ℝ) (lo : 0≤φ) (hi : φ≤Real.pi/2) :
    Endpoints r p φ:=edge_sound k ok ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
