module

public import DiskCovering.N21.Lower.Classification.RadialGridData

@[expose] public section

/-! Actual complete-domain endpoint prices for the B14 true-ear exclusion.
The finite rectangle has continuous soundness, and d≥3 is handled by the
proved unrestricted one-rod shadow, an actual F tangent, and L(3).
-/

namespace DiskCovering.N21.Lower.Classification.B14EarGrid
open Geometry.Basic (length)

open DiskCovering.N21.Lower.Classification.Capacity
open Capacity.ScalarPointCertificate

theorem F_line : CapacityLine .single (price : ℝ) (cF : ℝ) := by
  simpa [Data.ordinary,price,cF] using
    Capacity.ScalarPointCertificate.check_sound Data.ordinary Data.ordinary_checked

theorem endpoint_le_F {a : ℝ} {x w : Point}
    (ha : capacityDomain .single a)
    (hw : ownerDistance a-1 ≤ length w) (hrod : sqDist x w ≤ 1) :
    Geometry.Basic.VectorAngle.angle x w/Real.pi ≤ capacity .single a := by
  have ht : 5/2 ≤ ownerDistance a :=
    Capacity.CapacityCalculus.closed_radial_lower
      (r := U) (by norm_num [U]) (by norm_num [U]) ⟨ha.1,ha.2.1⟩
  have h := DiskCovering.N21.Lower.Classification.RadialEndpoint.rod_angle_shadow_of_lower (by linarith) hw hrod
  exact h

theorem B_line {a : ℝ} {x w : Point}
    (ha : capacityDomain .single a)
    (hw : ownerDistance a-1 ≤ length w) (hrod : sqDist x w ≤ 1) :
    (alpha : ℝ)*(Geometry.Basic.VectorAngle.angle x w/Real.pi) +
      ((price-transfer : ℚ) : ℝ)*a ≤ (cB : ℝ) := by
  have h := Capacity.ScalarPointCertificate.check_sound
    Data.middle Data.middle_checked a ha
  have he := endpoint_le_F ha hw hrod
  have halpha : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  have hm := mul_le_mul_of_nonneg_left h halpha
  have he' := mul_le_mul_of_nonneg_left he halpha
  norm_num [Data.middle,alpha,price,transfer,cB] at hm he' ⊢
  linarith

/-- Endpoint A price for every actual radius d≥1, with no upper-radius
hypothesis. The two branches cover [1,3] and [3,∞) including the seam. -/
theorem A_line {a : ℝ} {x w : Point}
    (ha : capacityDomain .single a)
    (hx : 1 ≤ length x)
    (hw : ownerDistance a-1 ≤ length w) (hrod : sqDist x w ≤ 1) :
    (alpha : ℝ)*(Geometry.Basic.VectorAngle.angle x w/Real.pi) +
      (1-(alpha : ℝ))*(Real.arcsin (1/length x)/Real.pi) +
        ((price+transfer : ℚ) : ℝ)*a ≤ (cA : ℝ) := by
  by_cases htail : 3 ≤ length x
  · have hF := Capacity.ScalarPointCertificate.check_sound
      Data.tail Data.tail_checked a ha
    have hE := endpoint_le_F ha hw hrod
    have hL := lower_sound 3 Data.tailL Data.tailL_check (length x) htail
    have hα : (0 : ℝ) ≤ alpha := by norm_num [alpha]
    have hβ : (0 : ℝ) ≤ 1-(alpha : ℝ) := by norm_num [alpha]
    have hF' := mul_le_mul_of_nonneg_left hF hα
    have hE' := mul_le_mul_of_nonneg_left hE hα
    have hL' := mul_le_mul_of_nonneg_left hL hβ
    norm_num [Data.tail,Data.tailL,alpha,price,transfer,cA] at hF' hE' hL' ⊢
    linarith
  · have hcap : a ≤ (A : ℝ) := by
      have h := ha.2.1.trans Capacity.ScalarPointCertificate.cap_bound
      have hlarge : DiskCovering.N21.Lower.Classification.Capacity.arcCap ≤ (A : ℝ) := by norm_num [DiskCovering.N21.Lower.Classification.Capacity.arcCap,A]
      exact h.trans hlarge
    exact sound Data.actual Data.actual_check a ⟨ha.1,hcap⟩ x w hw
      ⟨hx,(lt_of_not_ge htail).le⟩ hrod

theorem final_budget :
    (4 : ℝ)*(cF : ℝ)+(cA : ℝ)+(cB : ℝ)-
      (price : ℝ)*(1-8*(A : ℝ)) =
        198940331837/200000000000 := by
  norm_num [cF,cA,cB,price,A]

theorem final_budget_lt_one :
    (4 : ℝ)*(cF : ℝ)+(cA : ℝ)+(cB : ℝ)-
      (price : ℝ)*(1-8*(A : ℝ)) < 1 := by
  rw [final_budget]
  norm_num

/-- The numerical last step after the actual ear's two edge capacities
have been priced using their shared endpoint and shared inner witness. -/
theorem exclude_priced_ear (ordinary ear support : ℝ)
    (hcover : 1 ≤ ordinary+ear)
    (hsupport : 1-8*(A : ℝ) ≤ support)
    (hprice : ordinary+ear+(price : ℝ)*support ≤
      4*(cF : ℝ)+(cA : ℝ)+(cB : ℝ)) : False := by
  have hp : (0 : ℝ) ≤ price := by norm_num [price]
  have hmult := mul_le_mul_of_nonneg_left hsupport hp
  have hfinal := final_budget_lt_one
  linarith

end DiskCovering.N21.Lower.Classification.B14EarGrid

