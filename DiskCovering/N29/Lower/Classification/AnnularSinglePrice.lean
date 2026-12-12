module

public import DiskCovering.Geometry.Circle.HarmonicCapTree
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice

open Exact.Interval (Bounds Contains)
open Geometry.Circle.HarmonicCapTree (leftHalf rightHalf midpoint_cases)

def singleLeaf (rate ceiling : ℚ) (T : Bounds) :=
  let m := Geometry.Circle.HarmonicCapTree.midpoint T
  let e := (T.hi-T.lo)/2
  decide (0≤T.lo ∧ T.hi≤22/7 ∧ 0≤rate ∧ (Exact.Interval.RationalTrig.sinRadianBounds m).2+
    (Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2/2-rate*m+(2+rate)*e≤ceiling)
def singleRun (rate ceiling : ℚ) (T : Bounds) : ℕ→Bool
  | 0 => singleLeaf rate ceiling T
  | k+1 => singleLeaf rate ceiling T || (singleRun rate ceiling (leftHalf T) k &&
      singleRun rate ceiling (rightHalf T) k)

theorem singleLeaf_sound {rate ceiling : ℚ} {T : Bounds} {x : ℝ} (hx : Contains T x)
    (ok : singleLeaf rate ceiling T=true) :
    Real.sin x+Real.sin (2*x)/2-(rate:ℝ)*x≤(ceiling:ℝ) := by
  obtain ⟨l,h,r,P⟩ := of_decide_eq_true ok
  have ord : T.lo≤T.hi := by exact_mod_cast hx.1.trans hx.2
  let m := Geometry.Circle.HarmonicCapTree.midpoint T
  have ml : 0≤m := by dsimp [m,Geometry.Circle.HarmonicCapTree.midpoint]; linarith
  have mh : m≤22/7 := by dsimp [m,Geometry.Circle.HarmonicCapTree.midpoint]; linarith
  have one := (Exact.Interval.RationalTrig.sinRadian_enclosed m (by rw [abs_of_nonneg ml]; linarith)).2
  have two := (Exact.Interval.RationalTrig.sinRadian_enclosed (2*m)
    (by rw [abs_of_nonneg (by positivity : 0≤2*m)]; linarith)).2
  have rad : |x-(m:ℝ)|≤((T.hi:ℝ)-T.lo)/2 := by
    dsimp [m,Geometry.Circle.HarmonicCapTree.midpoint]; push_cast
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have A := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le x m).trans rad)
  have B := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (2*x) (2*(m:ℝ)))
  rw [show 2*x-2*(m:ℝ)=2*(x-m) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at B
  have tax := mul_le_mul_of_nonneg_left (abs_le.mp rad).1 (show (0:ℝ)≤rate by exact_mod_cast r)
  have paid : ((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+((Exact.Interval.RationalTrig.sinRadianBounds (2*m)).2:ℝ)/2-
    (rate:ℝ)*m+(2+(rate:ℝ))*(((T.hi:ℝ)-T.lo)/2)≤ceiling := by exact_mod_cast P
  push_cast at two
  linarith only [one,two,A,B,rad,tax,paid]

theorem singleRun_sound {rate ceiling : ℚ} {T : Bounds} {x : ℝ} (k : ℕ) (hx : Contains T x)
    (ok : singleRun rate ceiling T k=true) :
    Real.sin x+Real.sin (2*x)/2-(rate:ℝ)*x≤(ceiling:ℝ) := by
  induction k generalizing T with
  | zero => exact singleLeaf_sound hx ok
  | succ k ih =>
    rw [singleRun,Bool.or_eq_true_iff] at ok
    rcases ok with h|both
    · exact singleLeaf_sound hx h
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
      exact (midpoint_cases hx).elim (fun h => ih h l) (fun h => ih h r)

end DiskCovering.N29.Lower.Classification.AnnularPrice
