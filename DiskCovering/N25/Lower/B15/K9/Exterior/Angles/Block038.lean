module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularRoles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block038

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![8, 1, 1, 3, 3, 5, 6, 7, 8], [(0,3), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((124976532244713/125000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r0 : a 0=a 8 := arc_eq C D P m src _ _ (by rfl)
  have r2 : a 2=a 1 := arc_eq C D P m src _ _ (by rfl)
  have r4 : a 4=a 3 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 1) + -1*(a 3) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-770479/2500000) := by
    have u := selected_budget C D P m src hB ({1, 3, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({1, 3, 5, 6, 7, 8} : Finset (Fin 9)).card = 6 := by decide
    have hsum : ∑ i ∈ ({1, 3, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 1 + a 3 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 1) + (1/10)*(a 8) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 0 false true
    change (t 1) + (((1/5) : ℚ) : ℝ)/2*a 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    rw [r0] at u
    linarith only [u]
  have q2 : 1*(t 1) + (21/100)*(a 8) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 0 false true
    change (t 1) + (((21/50) : ℚ) : ℝ)/2*a 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    rw [r0] at u
    linarith only [u]
  have q3 : 1*(t 9) + (21/100)*(a 3) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 4 false true
    change (t 9) + (((21/50) : ℚ) : ℝ)/2*a 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    rw [r4] at u
    linarith only [u]
  have q4 : 1*(t 10) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 true true
    change (t 10) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 11) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 false true
    change (t 11) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 11) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 false true
    change (t 11) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 12) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 true true
    change (t 12) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 13) + (21/100)*(a 6) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 6 false true
    change (t 13) + (((21/50) : ℚ) : ℝ)/2*a 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 13) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 false true
    change (t 13) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 14) + (1/2)*(a 7) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 7 true true
    change (t 14) + ((1 : ℚ) : ℝ)/2*a 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 15) + (1/2)*(a 7) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 7 false true
    change (t 15) + ((1 : ℚ) : ℝ)/2*a 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 16) + (21/100)*(a 8) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 8 true true
    change (t 16) + (((21/50) : ℚ) : ℝ)/2*a 8 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q13 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (11/5)*(a 1) ≤ (339843/1000000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 38 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 4) + (((11/5) : ℚ) : ℝ)*a 1 ≤ (((339843/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q14 : 1*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (21/50)*(a 3) ≤ (112247/500000) := by
    have u := group_price C D P m src 3 2 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4) + (((21/50) : ℚ) : ℝ)*a 3 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q15 : 1*(t 7) + 1*(t 8) + (1/5)*(a 3) ≤ (53079/500000) := by
    have u := group_price C D P m src 3 2 (by decide) (by decide) (by decide +kernel) 25 false true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 1 2) + (((1/5) : ℚ) : ℝ)*a 3 ≤ (((53079/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : 1*(t 0) + 1*(t 1) + 1*(t 16) + 1*(t 17) + (21/50)*(a 8) ≤ (112247/500000) := by
    have u := group_price C D P m src 8 2 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 8 0 4) + (((21/50) : ℚ) : ℝ)*a 8 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [show step C D P m 18 = t 0 from rfl, show step C D P m 19 = t 1 from rfl] at u
    linarith only [u]
  have q17 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 17) + (1/2)*(a 3) + (1/2)*(a 8) ≤ (381229/1000000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true false true true 20 rfl
    change (t 17+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6-(-t 6)) + ((1 : ℚ) : ℝ)/2*(a 8+a 3) ≤ (((381229/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q18 : 1*(t 0) + 1*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (3/4)*(a 6) + (3/4)*(a 8) ≤ (49609/125000) := by
    have u := chord_price C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true false true true 21 rfl
    change (t 13+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4-(-t 0)) + (((3/2) : ℚ) : ℝ)/2*(a 6+a 0) ≤ (((49609/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r0] at u
    linarith only [u]
  have b19 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : a 5 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).2; change a 5 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b21 : a 6 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).2; change a 6 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : a 8 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).2; change a 8 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (372119/500000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (1049/20000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (12707/62500)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (66171/100000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ 1)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (230749/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (269251/500000)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (31437/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (61849/100000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (372119/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (372119/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (66171/100000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (33829/100000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (33829/100000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (66171/100000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (2579/31250))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (66171/100000)))
      (add_le_add (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (127881/500000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (17/100000000)))
      (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (3/25000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(124976532244713/125000000000000) := by linarith only [aggregate,turns]
  have strict : ((124976532244713/125000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block038
