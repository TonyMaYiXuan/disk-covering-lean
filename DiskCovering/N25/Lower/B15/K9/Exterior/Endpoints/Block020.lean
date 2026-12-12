module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block020

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 1, 3, 4, 5, 6, 7, 8], [(4,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((4985169024031/5000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r2 : a 2=a 1 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-1154817/2500000) := by
    have u := selected_budget C D P m src hB ({0, 1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 8 := by decide
    have hsum : ∑ i ∈ ({0, 1, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 0) + (13/40)*(a 0) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 0 true true
    change (t 0) + (((13/20) : ℚ) : ℝ)/2*a 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 1) + (13/40)*(a 0) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 0 false true
    change (t 1) + (((13/20) : ℚ) : ℝ)/2*a 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 6) + (13/40)*(a 3) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 3 true true
    change (t 6) + (((13/20) : ℚ) : ℝ)/2*a 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 7) + (13/40)*(a 3) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 3 false true
    change (t 7) + (((13/20) : ℚ) : ℝ)/2*a 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 9) + (1/2)*(a 4) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 4 false true
    change (t 9) + ((1 : ℚ) : ℝ)/2*a 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 10) + (1/2)*(a 5) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 5 true true
    change (t 10) + ((1 : ℚ) : ℝ)/2*a 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 12) + (1/10)*(a 6) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 6 true true
    change (t 12) + (((1/5) : ℚ) : ℝ)/2*a 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 13) ≤ (75789/1000000) := by
    have u := half_price C D P m 0 rfl 6 false true
    change (t 13) + ((0 : ℚ) : ℝ)/2*a 6 ≤ (((75789/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 13) + (1/10)*(a 6) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 6 false true
    change (t 13) + (((1/5) : ℚ) : ℝ)/2*a 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 15) + (1/2)*(a 7) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 7 false true
    change (t 15) + ((1 : ℚ) : ℝ)/2*a 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 16) + (1/2)*(a 8) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 8 true true
    change (t 16) + ((1 : ℚ) : ℝ)/2*a 8 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (13/20)*(a 1) ≤ (23469/100000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 4) + (((13/20) : ℚ) : ℝ)*a 1 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q13 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(a 1) ≤ (254989/1000000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 36 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 4) + ((1 : ℚ) : ℝ)*a 1 ≤ (((254989/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q14 : 2*(t 7) + 1*(t 8) + 1*(t 9) + 1*(t 10) + 1*(t 11) + 2*(t 12) + (17/20)*(a 3) + (17/20)*(a 6) ≤ (532711/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 4 2 (by decide) (by decide) (by decide +kernel) true false 9
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 6) + ((4 : ℚ) : ℝ)/2*(t 7+t 12) ≤ (((532711/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q15 : (3/2)*(t 8) + 1*(t 9) + 1*(t 10) + (3/2)*(t 11) + (33/20)*(a 4) + (33/20)*(a 5) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 4 2 (by decide) (by decide) (by decide +kernel) false true 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 4+a 5) + ((1 : ℚ) : ℝ)/2*(t 8+t 11) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : 2*(t 0) + 2*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (17/20)*(a 0) + (17/20)*(a 6) ≤ (532711/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true false 9
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 0) + ((4 : ℚ) : ℝ)/2*(t 13+t 0) ≤ (((532711/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q17 : (3/2)*(t 14) + 1*(t 15) + 1*(t 16) + (3/2)*(t 17) + (33/20)*(a 7) + (33/20)*(a 8) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false true 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 7+a 8) + ((1 : ℚ) : ℝ)/2*(t 14+t 17) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : -t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).1; change _ ≤ t 0 at h; linarith only [h]
  have b7 : -t 7 ≤ (1/12) := by have h := (step_box C D P m 3 false).1; change _ ≤ t 7 at h; linarith only [h]
  have b8 : -t 8 ≤ (1/12) := by have h := (step_box C D P m 4 true).1; change _ ≤ t 8 at h; linarith only [h]
  have b9 : -t 9 ≤ (1/12) := by have h := (step_box C D P m 4 false).1; change _ ≤ t 9 at h; linarith only [h]
  have b10 : -t 10 ≤ (1/12) := by have h := (step_box C D P m 5 true).1; change _ ≤ t 10 at h; linarith only [h]
  have b11 : -t 11 ≤ (1/12) := by have h := (step_box C D P m 5 false).1; change _ ≤ t 11 at h; linarith only [h]
  have b12 : -t 12 ≤ (1/12) := by have h := (step_box C D P m 6 true).1; change _ ≤ t 12 at h; linarith only [h]
  have b13 : -t 13 ≤ (1/12) := by have h := (step_box C D P m 6 false).1; change _ ≤ t 13 at h; linarith only [h]
  have b14 : -t 14 ≤ (1/12) := by have h := (step_box C D P m 7 true).1; change _ ≤ t 14 at h; linarith only [h]
  have b15 : -t 15 ≤ (1/12) := by have h := (step_box C D P m 7 false).1; change _ ≤ t 15 at h; linarith only [h]
  have b16 : -t 16 ≤ (1/12) := by have h := (step_box C D P m 8 true).1; change _ ≤ t 16 at h; linarith only [h]
  have b17 : -t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).1; change _ ≤ t 17 at h; linarith only [h]
  have b18 : -a 0 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).1; change 0 ≤ a 0 at h; linarith only [h]
  have b20 : -a 3 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).1; change 0 ≤ a 3 at h; linarith only [h]
  have b21 : -a 4 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).1; change 0 ≤ a 4 at h; linarith only [h]
  have b22 : -a 5 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).1; change 0 ≤ a 5 at h; linarith only [h]
  have b23 : -a 6 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).1; change 0 ≤ a 6 at h; linarith only [h]
  have b24 : -a 7 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).1; change 0 ≤ a 7 at h; linarith only [h]
  have b25 : -a 8 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).1; change 0 ≤ a 8 at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (734091/1000000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (159091/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (159091/1000000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (96591/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (96591/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (159091/1000000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (1/8)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (34091/1000000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (96591/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (96591/500000)))
      (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (37987/50000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (12013/50000)))
      (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (84091/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (96591/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (84091/200000)))
      (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (96591/250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b7 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b8 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b9 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b10 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b11 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b12 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b13 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b14 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b15 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b16 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (13/40000000)))
      (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (13/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (3/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (7/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(4985169024031/5000000000000) := by linarith only [aggregate,turns]
  have strict : ((4985169024031/5000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block020
