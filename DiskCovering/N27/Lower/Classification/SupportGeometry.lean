module

public import DiskCovering.N27.Lower.Classification.ScalarSupportPrices
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

namespace DiskCovering.N27.Classification.SupportPrices

open SupportPriceData RelativeBoundaryAngle CircleArcConvexity
open scoped BigOperators
noncomputable section

theorem halfArc_le_footprint {c : Point} {a b : ℝ}
    (hc : 0 < length c) (hab : a ≤ b) (hspan : b-a ≤ Real.pi)
    (ha : sqDist (unitPoint a) c ≤ upperRadius^2)
    (hb : sqDist (unitPoint b) c ≤ upperRadius^2) :
    (b-a)/2 ≤ footprint (length c) := by
  let H := (b-a)/2
  let M := unitPoint ((a+b)/2)
  have hH0 : 0 ≤ H := by dsimp [H]; linarith
  have hHpi : H ≤ Real.pi/2 := by dsimp [H]; linarith
  have hcos : 0 ≤ Real.cos H := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],hHpi⟩
  have hdots : dot c (unitPoint a)+dot c (unitPoint b) =
      2*Real.cos H*dot c M := by
    calc
      _ = dot c (vadd (unitPoint a) (unitPoint b)) := by unfold dot vadd; ring
      _ = _ := by rw [unit_pair_sum]; dsimp [H,M,dot,vsmul]; ring
  have hA : 1+sqNorm c-2*dot c (unitPoint a) ≤ upperRadius^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint a) c] using ha
  have hB : 1+sqNorm c-2*dot c (unitPoint b) ≤ upperRadius^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint b) c] using hb
  have hdot : dot c M ≤ length c := by
    simpa only [M,unitPoint_length,mul_one] using dot_le_length_mul c M
  have hm := mul_le_mul_of_nonneg_left hdot (show 0 ≤ 2*Real.cos H by positivity)
  have hparameter : footprintCos (length c) ≤ Real.cos H := by
    unfold footprintCos
    apply (div_le_iff₀ (by positivity : 0 < 2*length c)).2
    nlinarith [length_sq c]
  have h := Real.antitone_arccos hparameter
  rw [Real.arccos_cos hH0 (by linarith [Real.pi_pos])] at h
  exact h

end
end DiskCovering.N27.Classification.SupportPrices
