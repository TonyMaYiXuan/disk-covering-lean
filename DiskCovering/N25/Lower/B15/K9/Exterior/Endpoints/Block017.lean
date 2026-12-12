module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block017

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 2, 4, 5, 6, 7, 8], [(0,3), (3,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((29800279703053/30000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r3 : a 3=a 2 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-1154817/2500000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 8 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 1) + (1/2)*(a 0) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 0 false true
    change (t 1) + ((1 : ℚ) : ℝ)/2*a 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 2) + (8/5)*(a 1) ≤ (71129/400000) := by
    have u := half_price C D P m 7 rfl 1 true true
    change (t 2) + (((16/5) : ℚ) : ℝ)/2*a 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 3) + (8/5)*(a 1) ≤ (71129/400000) := by
    have u := half_price C D P m 7 rfl 1 false true
    change (t 3) + (((16/5) : ℚ) : ℝ)/2*a 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 7) ≤ (75789/1000000) := by
    have u := half_price C D P m 0 rfl 3 false true
    change (t 7) + ((0 : ℚ) : ℝ)/2*a 3 ≤ (((75789/500000) : ℚ) : ℝ)/2 at u
    rw [r3] at u
    linarith only [u]
  have q5 : 1*(t 7) + (1/10)*(a 2) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 3 false true
    change (t 7) + (((1/5) : ℚ) : ℝ)/2*a 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    rw [r3] at u
    linarith only [u]
  have q6 : 1*(t 8) + (1/2)*(a 4) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 4 true true
    change (t 8) + ((1 : ℚ) : ℝ)/2*a 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 9) + (1/2)*(a 4) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 4 false true
    change (t 9) + ((1 : ℚ) : ℝ)/2*a 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 10) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 true true
    change (t 10) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 11) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 false true
    change (t 11) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 11) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 false true
    change (t 11) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 12) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 true true
    change (t 12) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 13) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 false true
    change (t 13) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q13 : 1*(t 13) + (1/2)*(a 6) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 6 false true
    change (t 13) + ((1 : ℚ) : ℝ)/2*a 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q14 : 1*(t 14) + (13/40)*(a 7) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 7 true true
    change (t 14) + (((13/20) : ℚ) : ℝ)/2*a 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q15 : 1*(t 15) + (13/40)*(a 7) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 7 false true
    change (t 15) + (((13/20) : ℚ) : ℝ)/2*a 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q16 : 1*(t 16) + (13/40)*(a 8) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 8 true true
    change (t 16) + (((13/20) : ℚ) : ℝ)/2*a 8 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q17 : 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 7) + (1/5)*(a 2) ≤ (218313/1000000) := by
    have u := group_price C D P m src 2 2 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 2 0 4) + (((1/5) : ℚ) : ℝ)*a 2 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q18 : (9/5)*(t 6) + 1*(t 7) + 1*(t 8) + (9/5)*(t 9) + (17/20)*(a 2) + (17/20)*(a 4) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 4) + (((8/5) : ℚ) : ℝ)/2*(t 6+t 9) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r3] at u
    linarith only [u]
  have q19 : (1/2)*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + (3/2)*(t 17) + (5/4)*(a 6) + (5/4)*(a 8) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 6+a 8) + ((1 : ℚ) : ℝ)/2*(t 13+t 17) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q20 : (1/2)*(t 0) + (3/2)*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (5/4)*(a 0) + (5/4)*(a 7) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false false 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 7+a 0) + ((1 : ℚ) : ℝ)/2*(t 14+t 0) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q21 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (1/2)*(t 6) + (1/2)*(t 17) + (17/20)*(a 2) + (17/20)*(a 8) ≤ (362963/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true false 10
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 3) + ((1 : ℚ) : ℝ)/2*(t 17+t 6) ≤ (((362963/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r3] at u
    linarith only [u]
  have q22 : (1/2)*(t 0) + (1/2)*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (33/20)*(a 0) + (33/20)*(a 6) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true false 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 6+a 0) + ((1 : ℚ) : ℝ)/2*(t 13+t 0) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q23 : (1/2)*(t 0) + (3/2)*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (33/20)*(a 0) + (33/20)*(a 7) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false false 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 7+a 0) + ((1 : ℚ) : ℝ)/2*(t 14+t 0) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : -t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).1; change _ ≤ t 0 at h; linarith only [h]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b9 : t 9 ≤ (1/12) := by have h := (step_box C D P m 4 false).2; change t 9 ≤ _ at h; linarith only [h]
  have b13 : t 13 ≤ (1/12) := by have h := (step_box C D P m 6 false).2; change t 13 ≤ _ at h; linarith only [h]
  have b14 : -t 14 ≤ (1/12) := by have h := (step_box C D P m 7 true).1; change _ ≤ t 14 at h; linarith only [h]
  have b17 : -t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).1; change _ ≤ t 17 at h; linarith only [h]
  have b18 : -a 0 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).1; change 0 ≤ a 0 at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : a 2 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).2; change a 2 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b21 : a 4 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).2; change a 4 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 5 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).2; change a 5 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : a 6 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).2; change a 6 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : -a 7 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).1; change 0 ≤ a 7 at h; linarith only [h]
  have b25 : a 8 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).2; change a 8 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (884923/1000000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (246767/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (246767/1000000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (246767/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (369253/1000000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (174749/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (790769/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (77923/125000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (41099/62500)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (21401/62500))))
      (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (525231/1000000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (204087/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (49111/250000)))
      (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (419899/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (419899/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (246767/1000000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (209231/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (43283/500000)))
      (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (65991/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (753233/1000000)))
      (mul_le_mul_of_nonneg_left q22 (by norm_num : (0 : ℝ) ≤ (46623/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (31493/100000)))
      (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (7/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b9 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left b13 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b14 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (9/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (476343/5000000)))
      (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (3/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (19/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (19/40000000)))
      (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (11/40000000)))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(29800279703053/30000000000000) := by linarith only [aggregate,turns]
  have strict : ((29800279703053/30000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block017
