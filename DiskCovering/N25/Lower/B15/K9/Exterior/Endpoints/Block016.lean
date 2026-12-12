module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block016

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 3, 4, 5, 6, 7, 8], [(0,2), (3,2), (6,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((4992412269907/5000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-673493/1250000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 9 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 1) + (1/2)*(a 0) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 0 false true
    change (t 1) + ((1 : ℚ) : ℝ)/2*a 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 2) + (1/2)*(a 1) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 1 true true
    change (t 2) + ((1 : ℚ) : ℝ)/2*a 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 7) + (1/2)*(a 3) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 3 false true
    change (t 7) + ((1 : ℚ) : ℝ)/2*a 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 8) + (1/2)*(a 4) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 4 true true
    change (t 8) + ((1 : ℚ) : ℝ)/2*a 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 13) + (1/2)*(a 6) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 6 false true
    change (t 13) + ((1 : ℚ) : ℝ)/2*a 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 14) + (1/2)*(a 7) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 7 true true
    change (t 14) + ((1 : ℚ) : ℝ)/2*a 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 2*(t 4) + 2*(t 17) + (1/2)*(a 2) + (1/2)*(a 8) ≤ (511531/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true false 2
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + ((1 : ℚ) : ℝ)/2*(a 8+a 2) + ((4 : ℚ) : ℝ)/2*(t 17+t 4) ≤ (((511531/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q8 : (3/2)*(t 0) + 1*(t 1) + 1*(t 2) + (3/2)*(t 3) + (5/4)*(a 0) + (5/4)*(a 1) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 0+a 1) + ((1 : ℚ) : ℝ)/2*(t 0+t 3) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q9 : 2*(t 5) + 1*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + 2*(t 10) + (1/2)*(a 2) + (1/2)*(a 5) ≤ (511531/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) true false 2
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + ((1 : ℚ) : ℝ)/2*(a 2+a 5) + ((4 : ℚ) : ℝ)/2*(t 5+t 10) ≤ (((511531/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q10 : (3/2)*(t 6) + 1*(t 7) + 1*(t 8) + (3/2)*(t 9) + (5/4)*(a 3) + (5/4)*(a 4) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 3+a 4) + ((1 : ℚ) : ℝ)/2*(t 6+t 9) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q11 : 2*(t 11) + 1*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + 2*(t 16) + (1/2)*(a 5) + (1/2)*(a 8) ≤ (511531/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 6 2 (by decide) (by decide) (by decide +kernel) true false 2
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4 + ((1 : ℚ) : ℝ)/2*(a 5+a 8) + ((4 : ℚ) : ℝ)/2*(t 11+t 16) ≤ (((511531/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q12 : (3/2)*(t 12) + 1*(t 13) + 1*(t 14) + (3/2)*(t 15) + (5/4)*(a 6) + (5/4)*(a 7) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 6 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 6+a 7) + ((1 : ℚ) : ℝ)/2*(t 12+t 15) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).2; change t 0 ≤ _ at h; linarith only [h]
  have b3 : t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).2; change t 3 ≤ _ at h; linarith only [h]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b9 : t 9 ≤ (1/12) := by have h := (step_box C D P m 4 false).2; change t 9 ≤ _ at h; linarith only [h]
  have b12 : t 12 ≤ (1/12) := by have h := (step_box C D P m 6 true).2; change t 12 ≤ _ at h; linarith only [h]
  have b15 : t 15 ≤ (1/12) := by have h := (step_box C D P m 7 false).2; change t 15 ≤ _ at h; linarith only [h]
  have b18 : a 0 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).2; change a 0 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b21 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 4 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).2; change a 4 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : a 6 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).2; change a 6 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b25 : a 7 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).2; change a 7 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (166667/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (1/2)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b9 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b12 (by norm_num : (0 : ℝ) ≤ (1/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b15 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (1/4000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/4000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (1/4000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(4992412269907/5000000000000) := by linarith only [aggregate,turns]
  have strict : ((4992412269907/5000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block016
