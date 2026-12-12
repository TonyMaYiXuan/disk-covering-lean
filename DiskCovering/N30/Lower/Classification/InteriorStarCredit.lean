module

public import DiskCovering.N30.Lower.Classification.StarDegreeBudget
meta import DiskCovering.N30.Lower.Classification.StarDegreeBudget
public import DiskCovering.N30.Lower.Classification.CreditTable
meta import DiskCovering.N30.Lower.Classification.CreditTable

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16.Individual.StarPayments
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N30.Lower.Classification.OwnerAreaBudget DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.TwoFiveStars
open Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem star_credit {z : Fin D.m} (hz : z∉unitBoundaryCells D.center) :
    ((credit (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card : ℕ):ℝ)/1000 ≤
      ∑ f∈star D.center z,tax D.rho f := by
  let d := (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card
  change (credit d:ℝ)/1000 ≤ _
  by_cases trivial : d<4 ∨ d=6
  · have he : credit d=0 := by
      rcases trivial with h|h
      · interval_cases d <;> rfl
      · simp [h, credit]
    rw [he]
    simpa using Finset.sum_nonneg (s:=star D.center z) (fun f _ =>
      tax_nonneg D.normalizedCover (positive_radius D) f)
  let k := min d 10
  have hx : 4≤k ∧ k≤10 ∧ k≠6 ∧ k≤d := by dsimp [k]; omega
  let i : Fin 7 := ⟨k-4,by omega⟩
  have he : i.val+4=k := by dsimp [i]; omega
  have H : ok k=true := he ▸ signed_checks i (by omega)
  change (check (-(slopeData k).1) (slopeData k).2 19 0 (13/4) && decide _) = true at H
  obtain ⟨hc,hs,ha⟩ := (show _ ∧ _ from by simpa only [Bool.and_eq_true,decide_eq_true_eq] using H)
  let p := (slopeData k).1
  let a := (slopeData k).2
  have hbound : (p:ℝ)*(2*Real.pi) ≤
      (p:ℝ)*(2*((if 0≤p then (3141593/1000000:ℚ) else 3141592/1000000):ℝ)) := by
    by_cases h : 0≤p
    · rw [ite_eq_left h]
      apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr h)
      norm_num
      linarith only [Real.pi_lt_d6]
    · rw [ite_eq_right h]
      apply mul_le_mul_of_nonpos_left _ (Rat.cast_nonpos.mpr (le_of_not_ge h))
      norm_num
      linarith only [Real.pi_gt_d6]
  have hbill : (credit k:ℝ)/1000 ≤ (k:ℝ)*(1299038/1000000-(a:ℝ)) -
      (p:ℝ)*(2*((if 0≤p then (3141593/1000000:ℚ) else 3141592/1000000):ℝ)) := by
    change (credit k:ℚ)/1000 ≤ (k:ℚ)*(1299038/1000000-a) -
      p*(2*(if 0≤p then 3141593/1000000 else 3141592/1000000)) at hs
    by_cases sign : 0 ≤ p
    · rw [ite_eq_left sign] at hs ⊢
      have lifted := (Rat.cast_le (K := ℝ)).2 hs
      push_cast at lifted
      norm_num at lifted ⊢
      exact lifted
    · rw [ite_eq_right sign] at hs ⊢
      have lifted := (Rat.cast_le (K := ℝ)).2 hs
      push_cast at lifted
      norm_num at lifted ⊢
      exact lifted
  have hd : (k:ℝ)≤(d:ℝ) := by exact_mod_cast hx.2.2.2
  have hmon : (k:ℝ)*(1299038/1000000-(a:ℝ)) ≤ (d:ℝ)*(1299038/1000000-(a:ℝ)) := by
    by_cases atCutoff : k = 10
    · have ha' : (a:ℝ) < 1299038/1000000 := by
        change k = 10 → a < 1299038/1000000 at ha
        have lifted := (Rat.cast_lt (K := ℝ)).2 (ha atCutoff)
        norm_num at lifted ⊢
        exact lifted
      exact mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr ha'.le)
    · have equalDegree : k = d := by
        dsimp [k] at atCutoff ⊢
        omega
      rw [equalDegree]
  have hA := mul_le_mul_of_nonneg_left maximum_lower.le (Nat.cast_nonneg d)
  have hstar := DiskCovering.N30.Lower.Classification.StarDegreeBudget.star_price D hz hc
  change (d:ℝ)*(maximumArea-(a:ℝ))-(p:ℝ)*(2*Real.pi) ≤ _ at hstar
  have heq : credit d=credit k := by
    by_cases hd : d≤10
    · rw [show k=d from min_eq_left hd]
    · have hgt : 10≤d := by omega
      rw [show k=10 from min_eq_right hgt]
      change credit d = 2356
      rw [show d = (d-10)+10 by omega]
      change (if 10 ≤ (d-10)+10 then 2356 else 0) = 2356
      exact ite_eq_left (by omega)
  rw [heq]
  linarith only [hbill,hbound,hmon,hA,hstar]

end
end DiskCovering.N30.Lower.Classification.B16.Individual.StarPayments
