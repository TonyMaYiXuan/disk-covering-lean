module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block022

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 3, 4, 5, 6, 7, 7], [(0,2), (3,2), (6,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((2491943647541/2500000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r8 : a 8=a 7 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) ≤ (-1154817/2500000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)).card = 8 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 := by simp [a, add_assoc]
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
  have q3 : 1*(t 4) + (21/100)*(a 2) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 2 true true
    change (t 4) + (((21/50) : ℚ) : ℝ)/2*a 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 7) + (3/4)*(a 3) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 3 false true
    change (t 7) + (((3/2) : ℚ) : ℝ)/2*a 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 8) + (3/4)*(a 4) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 4 true true
    change (t 8) + (((3/2) : ℚ) : ℝ)/2*a 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 11) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 false true
    change (t 11) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 13) + (3/4)*(a 6) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 6 false true
    change (t 13) + (((3/2) : ℚ) : ℝ)/2*a 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (1/5)*(a 7) ≤ (218313/1000000) := by
    have u := group_price C D P m src 7 2 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4) + (((1/5) : ℚ) : ℝ)*a 7 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q9 : 1*(t 11) + 1*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + (3/4)*(a 5) + (3/4)*(a 7) ≤ (49609/125000) := by
    have u := chord_price C D P m src 6 2 (by decide) (by decide) (by decide +kernel) true false true true 21 rfl
    change (t 11+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4-(-t 16)) + (((3/2) : ℚ) : ℝ)/2*(a 5+a 8) ≤ (((49609/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have q10 : (3/2)*(t 0) + 1*(t 1) + 1*(t 2) + (3/2)*(t 3) + (5/4)*(a 0) + (5/4)*(a 1) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 0+a 1) + ((1 : ℚ) : ℝ)/2*(t 0+t 3) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q11 : (9/5)*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + (4/5)*(t 16) + (17/20)*(a 6) + (17/20)*(a 7) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 6 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 8) + (((8/5) : ℚ) : ℝ)/2*(t 12+t 16) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have q12 : (21/10)*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + (11/10)*(t 16) + (17/20)*(a 6) + (17/20)*(a 7) ≤ (209363/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 6 2 (by decide) (by decide) (by decide +kernel) false false 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 8) + (((11/5) : ℚ) : ℝ)/2*(t 12+t 16) ≤ (((209363/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have q13 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + (3/2)*(t 4) + (3/2)*(t 17) + (17/20)*(a 2) + (17/20)*(a 7) ≤ (232951/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true false 8
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 2) + ((3 : ℚ) : ℝ)/2*(t 17+t 4) ≤ (((232951/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have q14 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 2*(t 4) + 2*(t 17) + (17/20)*(a 2) + (17/20)*(a 7) ≤ (532711/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true false 9
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 2) + ((4 : ℚ) : ℝ)/2*(t 17+t 4) ≤ (((532711/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have q15 : (3/2)*(t 0) + 1*(t 1) + 1*(t 2) + (3/2)*(t 3) + (33/20)*(a 0) + (33/20)*(a 1) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false true 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 0+a 1) + ((1 : ℚ) : ℝ)/2*(t 0+t 3) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : (3/2)*(t 5) + 1*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (3/2)*(t 10) + (17/20)*(a 2) + (17/20)*(a 5) ≤ (232951/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) true false 8
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 2+a 5) + ((3 : ℚ) : ℝ)/2*(t 5+t 10) ≤ (((232951/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q17 : 2*(t 5) + 1*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + 2*(t 10) + (17/20)*(a 2) + (17/20)*(a 5) ≤ (532711/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) true false 9
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 2+a 5) + ((4 : ℚ) : ℝ)/2*(t 5+t 10) ≤ (((532711/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q18 : (3/2)*(t 6) + 1*(t 7) + 1*(t 8) + (3/2)*(t 9) + (33/20)*(a 3) + (33/20)*(a 4) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false true 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 3+a 4) + ((1 : ℚ) : ℝ)/2*(t 6+t 9) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q19 : (3/2)*(t 6) + 1*(t 7) + 1*(t 8) + (3/2)*(t 9) + (9/4)*(a 3) + (9/4)*(a 4) ≤ (67617/125000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false true 14
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((9/2) : ℚ) : ℝ)/2*(a 3+a 4) + ((1 : ℚ) : ℝ)/2*(t 6+t 9) ≤ (((67617/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : -t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).1; change _ ≤ t 0 at h; linarith only [h]
  have b3 : -t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).1; change _ ≤ t 3 at h; linarith only [h]
  have b4 : -t 4 ≤ (1/12) := by have h := (step_box C D P m 2 true).1; change _ ≤ t 4 at h; linarith only [h]
  have b5 : -t 5 ≤ (1/12) := by have h := (step_box C D P m 2 false).1; change _ ≤ t 5 at h; linarith only [h]
  have b10 : -t 10 ≤ (1/12) := by have h := (step_box C D P m 5 true).1; change _ ≤ t 10 at h; linarith only [h]
  have b12 : t 12 ≤ (1/12) := by have h := (step_box C D P m 6 true).2; change t 12 ≤ _ at h; linarith only [h]
  have b16 : t 16 ≤ (1/12) := by have h := (step_box C D P m 8 true).2; change t 16 ≤ _ at h; linarith only [h]
  have b17 : -t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).1; change _ ≤ t 17 at h; linarith only [h]
  have b18 : -a 0 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).1; change 0 ≤ a 0 at h; linarith only [h]
  have b19 : -a 1 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).1; change 0 ≤ a 1 at h; linarith only [h]
  have b20 : -a 2 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).1; change 0 ≤ a 2 at h; linarith only [h]
  have b21 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 4 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).2; change a 4 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : -a 5 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).1; change 0 ≤ a 5 at h; linarith only [h]
  have b25 : -a 7 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).1; change 0 ≤ a 7 at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (96463/125000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (239707/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (239707/1000000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (96463/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (3281/20000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (3281/20000))))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (96463/100000)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (96463/200000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (96463/200000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (3537/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (8699/25000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (40193/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (321543/1000000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (88141/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (192737/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (26291/200000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (15699/500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (119113/250000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (29853/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (35767/200000)))
      (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ (1/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b5 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b10 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b16 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (1/4000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (19/20000000)))
      (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (1/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (3/4000000)))
      (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (11/20000000)))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(2491943647541/2500000000000) := by linarith only [aggregate,turns]
  have strict : ((2491943647541/2500000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block022
