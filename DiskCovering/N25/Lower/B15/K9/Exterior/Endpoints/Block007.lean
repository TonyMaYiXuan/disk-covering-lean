module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block007

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 3, 3, 5, 6, 6, 8], [(0,2), (2,2), (4,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((24988721561753/25000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r4 : a 4=a 3 := arc_eq C D P m src _ _ (by rfl)
  have r7 : a 7=a 6 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 5) + -1*(a 6) + -1*(a 8) ≤ (-120331/312500) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 3, 5, 6, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 3, 5, 6, 8} : Finset (Fin 9)).card = 7 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 3, 5, 6, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 3 + a 5 + a 6 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 1) + (1/2)*(a 0) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 0 false true
    change (t 1) + ((1 : ℚ) : ℝ)/2*a 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 1) + (3/4)*(a 0) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 0 false true
    change (t 1) + (((3/2) : ℚ) : ℝ)/2*a 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 2) + (1/2)*(a 1) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 1 true true
    change (t 2) + ((1 : ℚ) : ℝ)/2*a 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 2) + (3/4)*(a 1) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 1 true true
    change (t 2) + (((3/2) : ℚ) : ℝ)/2*a 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 5) + (21/100)*(a 2) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 2 false true
    change (t 5) + (((21/50) : ℚ) : ℝ)/2*a 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 5) + (13/40)*(a 2) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 2 false true
    change (t 5) + (((13/20) : ℚ) : ℝ)/2*a 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 6) + (1/10)*(a 3) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 3 true true
    change (t 6) + (((1/5) : ℚ) : ℝ)/2*a 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 9) + (1/10)*(a 3) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 4 false true
    change (t 9) + (((1/5) : ℚ) : ℝ)/2*a 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    rw [r4] at u
    linarith only [u]
  have q9 : 1*(t 10) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 true true
    change (t 10) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 11) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 false true
    change (t 11) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 11) + (3/4)*(a 5) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 5 false true
    change (t 11) + (((3/2) : ℚ) : ℝ)/2*a 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 12) + (21/100)*(a 6) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 6 true true
    change (t 12) + (((21/50) : ℚ) : ℝ)/2*a 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q13 : 1*(t 16) + (13/40)*(a 8) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 8 true true
    change (t 16) + (((13/20) : ℚ) : ℝ)/2*a 8 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q14 : 1*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (1/5)*(a 3) ≤ (218313/1000000) := by
    have u := group_price C D P m src 3 2 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4) + (((1/5) : ℚ) : ℝ)*a 3 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q15 : 1*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + (13/20)*(a 6) ≤ (23469/100000) := by
    have u := group_price C D P m src 6 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4) + (((13/20) : ℚ) : ℝ)*a 6 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 17) + (11/10)*(a 2) + (11/10)*(a 8) ≤ (430547/1000000) := by
    have u := chord_price C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true false true true 22 rfl
    change (t 17+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4-(-t 4)) + (((11/5) : ℚ) : ℝ)/2*(a 8+a 2) ≤ (((430547/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q17 : (3/2)*(t 0) + 1*(t 1) + 1*(t 2) + (3/2)*(t 3) + (5/4)*(a 0) + (5/4)*(a 1) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 0+a 1) + ((1 : ℚ) : ℝ)/2*(t 0+t 3) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q18 : (9/5)*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 7) + (4/5)*(t 8) + (17/20)*(a 2) + (17/20)*(a 3) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 2 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 2 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 2+a 4) + (((8/5) : ℚ) : ℝ)/2*(t 4+t 8) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r4] at u
    linarith only [u]
  have q19 : (4/5)*(t 7) + 1*(t 8) + 1*(t 9) + 1*(t 10) + (9/5)*(t 11) + (17/20)*(a 3) + (17/20)*(a 5) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 4 2 (by decide) (by decide) (by decide +kernel) true true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 5) + (((8/5) : ℚ) : ℝ)/2*(t 7+t 11) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q20 : (9/5)*(t 8) + 1*(t 9) + 1*(t 10) + (9/5)*(t 11) + (17/20)*(a 3) + (17/20)*(a 5) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 4 2 (by decide) (by decide) (by decide +kernel) false true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 4+a 5) + (((8/5) : ℚ) : ℝ)/2*(t 8+t 11) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r4] at u
    linarith only [u]
  have q21 : (4/5)*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + (9/5)*(t 17) + (17/20)*(a 6) + (17/20)*(a 8) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 8) + (((8/5) : ℚ) : ℝ)/2*(t 13+t 17) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q22 : (11/10)*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + (21/10)*(t 17) + (17/20)*(a 6) + (17/20)*(a 8) ≤ (209363/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true true 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 8) + (((11/5) : ℚ) : ℝ)/2*(t 13+t 17) ≤ (((209363/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : -t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).1; change _ ≤ t 0 at h; linarith only [h]
  have b1 : -t 1 ≤ (1/12) := by have h := (step_box C D P m 0 false).1; change _ ≤ t 1 at h; linarith only [h]
  have b2 : -t 2 ≤ (1/12) := by have h := (step_box C D P m 1 true).1; change _ ≤ t 2 at h; linarith only [h]
  have b3 : -t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).1; change _ ≤ t 3 at h; linarith only [h]
  have b4 : -t 4 ≤ (1/12) := by have h := (step_box C D P m 2 true).1; change _ ≤ t 4 at h; linarith only [h]
  have b7 : t 7 ≤ (1/12) := by have h := (step_box C D P m 3 false).2; change t 7 ≤ _ at h; linarith only [h]
  have b8 : t 8 ≤ (1/12) := by have h := (step_box C D P m 4 true).2; change t 8 ≤ _ at h; linarith only [h]
  have b9 : t 9 ≤ (1/12) := by have h := (step_box C D P m 4 false).2; change t 9 ≤ _ at h; linarith only [h]
  have b10 : t 10 ≤ (1/12) := by have h := (step_box C D P m 5 true).2; change t 10 ≤ _ at h; linarith only [h]
  have b11 : t 11 ≤ (1/12) := by have h := (step_box C D P m 5 false).2; change t 11 ≤ _ at h; linarith only [h]
  have b17 : -t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).1; change _ ≤ t 17 at h; linarith only [h]
  have b18 : -a 0 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).1; change 0 ≤ a 0 at h; linarith only [h]
  have b19 : -a 1 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).1; change 0 ≤ a 1 at h; linarith only [h]
  have b20 : -a 2 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).1; change 0 ≤ a 2 at h; linarith only [h]
  have b21 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 5 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).2; change a 5 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : -a 6 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).1; change 0 ≤ a 6 at h; linarith only [h]
  have b24 : -a 8 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).1; change 0 ≤ a 8 at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (401199/500000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (11831/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (235971/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (11831/1000000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (235971/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (37709/200000)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (99613/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (2479/8000)))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (332683/1000000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (121961/200000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (22963/100000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (3401/50000))))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (371703/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (628297/1000000)))
      (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (138561/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (628297/1000000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (51319/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (123901/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (413003/1000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (387343/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (2851/1000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (123901/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q22 (by norm_num : (0 : ℝ) ≤ (123901/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left b7 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left b8 (by norm_num : (0 : ℝ) ≤ (1/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b9 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b10 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b11 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (3/4000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (3/4000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (7/20000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (23/100000000)))
      (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (23/40000000)))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(24988721561753/25000000000000) := by linarith only [aggregate,turns]
  have strict : ((24988721561753/25000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block007
