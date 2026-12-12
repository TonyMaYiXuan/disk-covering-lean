module

public import DiskCovering.N29.Lower.B18.OffsetLeaf
public import DiskCovering.N29.Lower.Classification.RadialPairReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree
open scoped BigOperators

def rowRun (T : Bounds) (cap : ℚ) : ℕ→Bool
  | 0 => decide (paid T≤cap) && checkedRows T
  | k+1 => (decide (paid T≤cap) && checkedRows T) ||
      (rowRun (leftHalf T) cap k && rowRun (rightHalf T) cap k)

def annularRun : Bounds → Bounds → ℕ → Bool := DiskCovering.N29.Lower.Classification.RadialPairReplay.run accept

def annularRunExecutable : Bounds → Bounds → ℕ → Bool :=
  DiskCovering.N29.Lower.Classification.RadialPairReplay.cached radialData distanceData acceptWith

@[csimp] theorem annularRun_eq_cached : annularRun = annularRunExecutable :=
  DiskCovering.N29.Lower.Classification.RadialPairReplay.run_eq_cached radialData distanceData acceptWith

def radialDomain : Bounds := ⟨151/100,249/100⟩
def distanceDomain : Bounds := ⟨102/100,2⟩

def allChecks := rowRun ⟨351/100,22/5⟩ outerCap 32 &&
  (rowRun ⟨151/100,351/100⟩ shellCap 32 && annularRun radialDomain distanceDomain 48)

theorem split_domain (lower : annularRun (leftHalf radialDomain) distanceDomain 47=true)
    (upper : annularRun (rightHalf radialDomain) distanceDomain 47=true) :
    annularRun radialDomain distanceDomain 48=true := by
  have split : distanceDomain.hi-distanceDomain.lo≤radialDomain.hi-radialDomain.lo := by
    norm_num [distanceDomain,radialDomain]
  apply Bool.or_eq_true_iff.mpr
  right
  change (if decide (distanceDomain.hi-distanceDomain.lo≤radialDomain.hi-radialDomain.lo) then
    annularRun (leftHalf radialDomain) distanceDomain 47 && annularRun (rightHalf radialDomain) distanceDomain 47
    else annularRun radialDomain (leftHalf distanceDomain) 47 &&
      annularRun radialDomain (rightHalf distanceDomain) 47)=true
  simp only [decide_eq_true split,ite_true,lower,upper,Bool.and_self]

noncomputable section

theorem row_sound {T : Bounds} {cap : ℚ} {k : ℕ} (ok : rowRun T cap k=true) {t : ℝ}
    (ht : Contains T t) : fixedMass t≤(cap:ℝ) := by
  have leaf {J : Bounds} (h : (decide (paid J≤cap) && checkedRows J)=true) (inJ : Contains J t) :
      fixedMass t≤(cap:ℝ) := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    exact (fixed_sound y inJ).trans (by exact_mod_cast (of_decide_eq_true x))
  induction k generalizing T with
  | zero => exact leaf ok ht
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with h|h
    · exact leaf h ht
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    rcases midpoint_cases ht with v|v
    · exact ih l v
    · exact ih r v

theorem annular_sound {T S : Bounds} {k : ℕ} (ok : annularRun T S k=true) {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s) (lo : (7/20:ℝ)^2≤y) (hi : y≤(49/100:ℝ)^2)
    (dy : (t-s)^2≤y) (dif : |t-s|≤49/100) : fixedMass t+paidCap t s y≤(shellCap:ℝ) := by
  have leaf {J K : Bounds} (h : (decide (outsideBand J K) || accept J K)=true)
      (u : Contains J t) (v : Contains K s) : fixedMass t+paidCap t s y≤(shellCap:ℝ) := by
    rcases Bool.or_eq_true_iff.mp h with empty|h
    · have z : outsideBand J K := of_decide_eq_true empty
      obtain ⟨d,e⟩ := _root_.abs_le.mp dif
      rcases z with h|h
      · have : (49/100:ℝ)<(J.lo:ℝ)-K.hi := by
          simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
        exfalso; linarith [u.1,v.2]
      · have : (49/100:ℝ)<(K.lo:ℝ)-J.hi := by
          simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
        exfalso; linarith [u.2,v.1]
    · exact accept_sound h u v lo hi dy
  induction k generalizing T S with
  | zero => exact leaf ok ht hs
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with h|h
    · exact leaf h ht hs
    · split at h
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases ht with v|v
        · exact ih l v hs
        · exact ih r v hs
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases hs with v|v
        · exact ih l ht v
        · exact ih r ht v

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
