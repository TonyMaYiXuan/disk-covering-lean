module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block013

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 2, 4, 4, 6, 7, 8], [(0,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((3675204482203/3750000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r3 : a 3=a 2 := arc_eq C D P m src _ _ (by rfl)
  have r5 : a 5=a 4 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 4) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-120331/312500) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 4, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 4, 6, 7, 8} : Finset (Fin 9)).card = 7 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 4, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 4 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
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
  have q3 : 1*(t 12) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 true true
    change (t 12) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 13) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 false true
    change (t 13) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 15) + (13/40)*(a 7) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 7 false true
    change (t 15) + (((13/20) : ℚ) : ℝ)/2*a 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 16) + (13/40)*(a 8) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 8 true true
    change (t 16) + (((13/20) : ℚ) : ℝ)/2*a 8 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 7) + (13/20)*(a 2) ≤ (23469/100000) := by
    have u := group_price C D P m src 2 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 2 0 4) + (((13/20) : ℚ) : ℝ)*a 2 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q8 : 1*(t 8) + 1*(t 9) + 1*(t 10) + 1*(t 11) + (13/20)*(a 4) ≤ (23469/100000) := by
    have u := group_price C D P m src 4 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4) + (((13/20) : ℚ) : ℝ)*a 4 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q9 : 1*(t 0) + 1*(t 1) + 1*(t 2) + (9/5)*(t 3) + (4/5)*(t 17) + (17/20)*(a 1) + (17/20)*(a 8) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true true 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 1) + (((8/5) : ℚ) : ℝ)/2*(t 17+t 3) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q10 : 1*(t 0) + 1*(t 1) + 1*(t 2) + (9/5)*(t 3) + (4/5)*(t 17) + (5/4)*(a 1) + (5/4)*(a 8) ≤ (429767/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) true true 6
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 8+a 1) + (((8/5) : ℚ) : ℝ)/2*(t 17+t 3) ≤ (((429767/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q11 : (4/5)*(t 0) + (9/5)*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (17/20)*(a 0) + (17/20)*(a 7) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 7+a 0) + (((8/5) : ℚ) : ℝ)/2*(t 14+t 0) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q12 : (4/5)*(t 0) + (9/5)*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (5/4)*(a 0) + (5/4)*(a 7) ≤ (429767/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false false 6
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((5/2) : ℚ) : ℝ)/2*(a 7+a 0) + (((8/5) : ℚ) : ℝ)/2*(t 14+t 0) ≤ (((429767/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).2; change t 0 ≤ _ at h; linarith only [h]
  have b1 : t 1 ≤ (1/12) := by have h := (step_box C D P m 0 false).2; change t 1 ≤ _ at h; linarith only [h]
  have b2 : t 2 ≤ (1/12) := by have h := (step_box C D P m 1 true).2; change t 2 ≤ _ at h; linarith only [h]
  have b3 : t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).2; change t 3 ≤ _ at h; linarith only [h]
  have b14 : t 14 ≤ (1/12) := by have h := (step_box C D P m 7 true).2; change t 14 ≤ _ at h; linarith only [h]
  have b15 : t 15 ≤ (1/12) := by have h := (step_box C D P m 7 false).2; change t 15 ≤ _ at h; linarith only [h]
  have b16 : t 16 ≤ (1/12) := by have h := (step_box C D P m 8 true).2; change t 16 ≤ _ at h; linarith only [h]
  have b17 : t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).2; change t 17 ≤ _ at h; linarith only [h]
  have b18 : a 0 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).2; change a 0 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : a 7 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).2; change a 7 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : a 8 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).2; change a 8 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (13/20)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (111111/250000)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (111111/250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (111111/250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (111111/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (236111/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (83333/1000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (236111/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (83333/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b14 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b15 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b16 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (3/4000000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (3/4000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (3/4000000)))
      (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (3/4000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(3675204482203/3750000000000) := by linarith only [aggregate,turns]
  have strict : ((3675204482203/3750000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block013
