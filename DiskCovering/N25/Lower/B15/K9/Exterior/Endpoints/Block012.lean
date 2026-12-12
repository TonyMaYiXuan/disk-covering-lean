module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block012

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 3, 4, 5, 5, 7, 8], [(0,2), (3,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((24562326935379/25000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r6 : a 6=a 5 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 7) + -1*(a 8) ≤ (-1154817/2500000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 9)).card = 8 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 1) + (13/40)*(a 0) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 0 false true
    change (t 1) + (((13/20) : ℚ) : ℝ)/2*a 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 2) + (13/40)*(a 1) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 1 true true
    change (t 2) + (((13/20) : ℚ) : ℝ)/2*a 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 2) + (1/2)*(a 1) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 1 true true
    change (t 2) + ((1 : ℚ) : ℝ)/2*a 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 3) + (13/40)*(a 1) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 1 false true
    change (t 3) + (((13/20) : ℚ) : ℝ)/2*a 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 4) + (13/40)*(a 2) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 2 true true
    change (t 4) + (((13/20) : ℚ) : ℝ)/2*a 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 5) + (13/40)*(a 2) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 2 false true
    change (t 5) + (((13/20) : ℚ) : ℝ)/2*a 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 7) + (1/2)*(a 3) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 3 false true
    change (t 7) + ((1 : ℚ) : ℝ)/2*a 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 8) + (1/2)*(a 4) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 4 true true
    change (t 8) + ((1 : ℚ) : ℝ)/2*a 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 13) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 false true
    change (t 13) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    rw [r6] at u
    linarith only [u]
  have q10 : 1*(t 14) + (13/40)*(a 7) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 7 true true
    change (t 14) + (((13/20) : ℚ) : ℝ)/2*a 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 15) + (13/40)*(a 7) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 7 false true
    change (t 15) + (((13/20) : ℚ) : ℝ)/2*a 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 16) + (21/100)*(a 8) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 8 true true
    change (t 16) + (((21/50) : ℚ) : ℝ)/2*a 8 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q13 : 1*(t 16) + (13/40)*(a 8) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 8 true true
    change (t 16) + (((13/20) : ℚ) : ℝ)/2*a 8 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q14 : 1*(t 10) + 1*(t 11) + 1*(t 12) + 1*(t 13) + (13/20)*(a 5) ≤ (23469/100000) := by
    have u := group_price C D P m src 5 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 5 0 4) + (((13/20) : ℚ) : ℝ)*a 5 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q15 : 1*(t 11) + 1*(t 12) + (1/5)*(a 5) ≤ (53079/500000) := by
    have u := group_price C D P m src 5 2 (by decide) (by decide) (by decide +kernel) 25 false true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 5 1 2) + (((1/5) : ℚ) : ℝ)*a 5 ≤ (((53079/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 17) + (11/10)*(a 2) + (11/10)*(a 8) ≤ (430547/1000000) := by
    have u := chord_price C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true false true true 22 rfl
    change (t 17+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4-(-t 4)) + (((11/5) : ℚ) : ℝ)/2*(a 8+a 2) ≤ (((430547/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q17 : 1*(t 5) + 1*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + 1*(t 10) + (11/10)*(a 2) + (11/10)*(a 5) ≤ (430547/1000000) := by
    have u := chord_price C D P m src 3 2 (by decide) (by decide) (by decide +kernel) true false true true 22 rfl
    change (t 5+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4-(-t 10)) + (((11/5) : ℚ) : ℝ)/2*(a 2+a 5) ≤ (((430547/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q18 : 1*(t 0) + 1*(t 1) + 1*(t 2) + (9/5)*(t 3) + (4/5)*(t 17) + (5/4)*(a 1) + (5/4)*(a 8) ≤ (429767/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true true 6
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 8+a 1) + (((8/5) : ℚ) : ℝ)/2*(t 17+t 3) ≤ (((429767/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q19 : (9/5)*(t 0) + 1*(t 1) + 1*(t 2) + (9/5)*(t 3) + (5/4)*(a 0) + (5/4)*(a 1) ≤ (429767/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false true 6
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 0+a 1) + (((8/5) : ℚ) : ℝ)/2*(t 0+t 3) ≤ (((429767/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q20 : (3/2)*(t 6) + 1*(t 7) + 1*(t 8) + (3/2)*(t 9) + (5/4)*(a 3) + (5/4)*(a 4) ≤ (202081/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false true 5
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 3+a 4) + ((1 : ℚ) : ℝ)/2*(t 6+t 9) ≤ (((202081/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q21 : (9/5)*(t 14) + 1*(t 15) + 1*(t 16) + (9/5)*(t 17) + (17/20)*(a 7) + (17/20)*(a 8) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 7+a 8) + (((8/5) : ℚ) : ℝ)/2*(t 14+t 17) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q22 : (4/5)*(t 0) + (9/5)*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (5/4)*(a 0) + (5/4)*(a 7) ≤ (429767/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false false 6
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 7+a 0) + (((8/5) : ℚ) : ℝ)/2*(t 14+t 0) ≤ (((429767/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).2; change t 0 ≤ _ at h; linarith only [h]
  have b1 : t 1 ≤ (1/12) := by have h := (step_box C D P m 0 false).2; change t 1 ≤ _ at h; linarith only [h]
  have b2 : t 2 ≤ (1/12) := by have h := (step_box C D P m 1 true).2; change t 2 ≤ _ at h; linarith only [h]
  have b3 : t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).2; change t 3 ≤ _ at h; linarith only [h]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b9 : t 9 ≤ (1/12) := by have h := (step_box C D P m 4 false).2; change t 9 ≤ _ at h; linarith only [h]
  have b14 : t 14 ≤ (1/12) := by have h := (step_box C D P m 7 true).2; change t 14 ≤ _ at h; linarith only [h]
  have b17 : t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).2; change t 17 ≤ _ at h; linarith only [h]
  have b18 : a 0 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).2; change a 0 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : a 2 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).2; change a 2 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b21 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 4 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).2; change a 4 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : a 5 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).2; change a 5 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : a 7 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).2; change a 7 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b25 : a 8 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).2; change a 8 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (164557/200000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (54489/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (142897/500000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (75059/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (21229/1000000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (954267/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (164557/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (137131/500000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (137131/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (35443/200000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (3063/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (229029/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (997/12500)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (189149/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (164557/200000)))
      (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (35443/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (45733/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (35443/200000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (486717/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (31637/1000000)))
      (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (548523/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (28689/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q22 (by norm_num : (0 : ℝ) ≤ (513253/1000000)))
      (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b9 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b14 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (11/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (41/40000000)))
      (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (3/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/4000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (3/8000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (9/20000000)))
      (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (7/20000000)))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(24562326935379/25000000000000) := by linarith only [aggregate,turns]
  have strict : ((24562326935379/25000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block012
