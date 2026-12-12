module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block000

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![8, 1, 1, 3, 4, 5, 6, 7, 8], [(0,3), (3,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((497664265437/500000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r0 : a 0=a 8 := arc_eq C D P m src _ _ (by rfl)
  have r2 : a 2=a 1 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 1) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-120331/312500) := by
    have u := selected_budget C D P m src hB ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 7 := by decide
    have hsum : ∑ i ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 1 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 2) + (13/40)*(a 1) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 1 true true
    change (t 2) + (((13/20) : ℚ) : ℝ)/2*a 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 7) + (13/40)*(a 3) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 3 false true
    change (t 7) + (((13/20) : ℚ) : ℝ)/2*a 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 8) + (13/40)*(a 4) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 4 true true
    change (t 8) + (((13/20) : ℚ) : ℝ)/2*a 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 8) + (1/2)*(a 4) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 4 true true
    change (t 8) + ((1 : ℚ) : ℝ)/2*a 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 9) + (13/40)*(a 4) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 4 false true
    change (t 9) + (((13/20) : ℚ) : ℝ)/2*a 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 10) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 true true
    change (t 10) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 11) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 false true
    change (t 11) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 11) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 false true
    change (t 11) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 12) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 true true
    change (t 12) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 12) + (1/2)*(a 6) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 6 true true
    change (t 12) + ((1 : ℚ) : ℝ)/2*a 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 13) + (1/2)*(a 6) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 6 false true
    change (t 13) + ((1 : ℚ) : ℝ)/2*a 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 14) + (1/2)*(a 7) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 7 true true
    change (t 14) + ((1 : ℚ) : ℝ)/2*a 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q13 : 1*(t 15) + (1/2)*(a 7) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 7 false true
    change (t 15) + ((1 : ℚ) : ℝ)/2*a 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q14 : 1*(t 16) + (1/10)*(a 8) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 8 true true
    change (t 16) + (((1/5) : ℚ) : ℝ)/2*a 8 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q15 : 1*(t 3) + 1*(t 4) + (21/50)*(a 1) ≤ (29499/250000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 26 false true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 1 2) + (((21/50) : ℚ) : ℝ)*a 1 ≤ (((29499/250000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : 1*(t 0) + 1*(t 1) + 1*(t 16) + 1*(t 17) + (1/5)*(a 8) ≤ (218313/1000000) := by
    have u := group_price C D P m src 8 2 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 8 0 4) + (((1/5) : ℚ) : ℝ)*a 8 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [show step C D P m 18 = t 0 from rfl, show step C D P m 19 = t 1 from rfl] at u
    linarith only [u]
  have q17 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + (9/5)*(t 5) + (4/5)*(t 17) + (17/20)*(a 1) + (17/20)*(a 8) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 2) + (((8/5) : ℚ) : ℝ)/2*(t 17+t 5) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r2] at u
    linarith only [u]
  have q18 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (4/5)*(t 6) + (4/5)*(t 17) + (17/20)*(a 3) + (17/20)*(a 8) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 3) + (((8/5) : ℚ) : ℝ)/2*(t 17+t 6) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q19 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (1/2)*(t 6) + (1/2)*(t 17) + (5/4)*(a 3) + (5/4)*(a 8) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true false 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((5/2) : ℚ) : ℝ)/2*(a 8+a 3) + ((1 : ℚ) : ℝ)/2*(t 17+t 6) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q20 : (1/2)*(t 5) + 1*(t 6) + 1*(t 7) + 1*(t 8) + (3/2)*(t 9) + (5/4)*(a 1) + (5/4)*(a 4) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) true true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 2+a 4) + ((1 : ℚ) : ℝ)/2*(t 5+t 9) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r2] at u
    linarith only [u]
  have q21 : (3/2)*(t 6) + 1*(t 7) + 1*(t 8) + (3/2)*(t 9) + (5/4)*(a 3) + (5/4)*(a 4) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 3+a 4) + ((1 : ℚ) : ℝ)/2*(t 6+t 9) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q22 : (9/5)*(t 14) + 1*(t 15) + 1*(t 16) + (9/5)*(t 17) + (17/20)*(a 7) + (17/20)*(a 8) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 7+a 8) + (((8/5) : ℚ) : ℝ)/2*(t 14+t 17) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : -t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).1; change _ ≤ t 0 at h; linarith only [h]
  have b1 : -t 1 ≤ (1/12) := by have h := (step_box C D P m 0 false).1; change _ ≤ t 1 at h; linarith only [h]
  have b2 : -t 2 ≤ (1/12) := by have h := (step_box C D P m 1 true).1; change _ ≤ t 2 at h; linarith only [h]
  have b3 : -t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).1; change _ ≤ t 3 at h; linarith only [h]
  have b4 : -t 4 ≤ (1/12) := by have h := (step_box C D P m 2 true).1; change _ ≤ t 4 at h; linarith only [h]
  have b5 : -t 5 ≤ (1/12) := by have h := (step_box C D P m 2 false).1; change _ ≤ t 5 at h; linarith only [h]
  have b6 : -t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).1; change _ ≤ t 6 at h; linarith only [h]
  have b9 : -t 9 ≤ (1/12) := by have h := (step_box C D P m 4 false).1; change _ ≤ t 9 at h; linarith only [h]
  have b14 : -t 14 ≤ (1/12) := by have h := (step_box C D P m 7 true).1; change _ ≤ t 14 at h; linarith only [h]
  have b17 : -t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).1; change _ ≤ t 17 at h; linarith only [h]
  have b18 : -a 1 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).1; change 0 ≤ a 1 at h; linarith only [h]
  have b19 : -a 3 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).1; change 0 ≤ a 3 at h; linarith only [h]
  have b20 : -a 4 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).1; change 0 ≤ a 4 at h; linarith only [h]
  have b21 : -a 5 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).1; change 0 ≤ a 5 at h; linarith only [h]
  have b22 : -a 6 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).1; change 0 ≤ a 6 at h; linarith only [h]
  have b23 : -a 7 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).1; change 0 ≤ a 7 at h; linarith only [h]
  have b24 : -a 8 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).1; change 0 ≤ a 8 at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (18557/20000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (174523/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (377187/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (43313/125000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (30683/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (65781/1000000)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (82457/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (117543/200000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (82457/200000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (117543/200000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (763873/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (434409/500000)))
      (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (129943/250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (174523/500000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (174523/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (178091/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (119743/1000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (353121/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (413147/1000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (104833/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q22 (by norm_num : (0 : ℝ) ≤ (65591/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b5 (by norm_num : (0 : ℝ) ≤ (13/10000000)))
      (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (9/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b9 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b14 (by norm_num : (0 : ℝ) ≤ (3/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (13/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (37/100000000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (43/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (3/8000000)))
      (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (1/8000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/8000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (1/800000)))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(497664265437/500000000000) := by linarith only [aggregate,turns]
  have strict : ((497664265437/500000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block000
