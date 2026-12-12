module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block021

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 1, 3, 4, 4, 6, 7, 8], [(3,2), (7,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((49943407149973/50000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r2 : a 2=a 1 := arc_eq C D P m src _ _ (by rfl)
  have r5 : a 5=a 4 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 3) + -1*(a 4) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-120331/312500) := by
    have u := selected_budget C D P m src hB ({0, 1, 3, 4, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 3, 4, 6, 7, 8} : Finset (Fin 9)).card = 7 := by decide
    have hsum : ∑ i ∈ ({0, 1, 3, 4, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 3 + a 4 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 1) + (21/100)*(a 0) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 0 false true
    change (t 1) + (((21/50) : ℚ) : ℝ)/2*a 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 7) + (13/40)*(a 3) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 3 false true
    change (t 7) + (((13/20) : ℚ) : ℝ)/2*a 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 7) + (1/2)*(a 3) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 3 false true
    change (t 7) + ((1 : ℚ) : ℝ)/2*a 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 11) + (1/10)*(a 4) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 5 false true
    change (t 11) + (((1/5) : ℚ) : ℝ)/2*a 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    rw [r5] at u
    linarith only [u]
  have q5 : 1*(t 12) + (21/100)*(a 6) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 6 true true
    change (t 12) + (((21/50) : ℚ) : ℝ)/2*a 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 15) + (3/4)*(a 7) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 7 false true
    change (t 15) + (((3/2) : ℚ) : ℝ)/2*a 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 16) + (3/4)*(a 8) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 8 true true
    change (t 16) + (((3/2) : ℚ) : ℝ)/2*a 8 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (13/20)*(a 1) ≤ (23469/100000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 4) + (((13/20) : ℚ) : ℝ)*a 1 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q9 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(a 1) ≤ (254989/1000000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 36 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 4) + ((1 : ℚ) : ℝ)*a 1 ≤ (((254989/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q10 : 1*(t 8) + 1*(t 9) + 1*(t 10) + 1*(t 11) + (1/5)*(a 4) ≤ (218313/1000000) := by
    have u := group_price C D P m src 4 2 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4) + (((1/5) : ℚ) : ℝ)*a 4 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q11 : 1*(t 8) + 1*(t 9) + 1*(t 10) + 1*(t 11) + (21/50)*(a 4) ≤ (112247/500000) := by
    have u := group_price C D P m src 4 2 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4) + (((21/50) : ℚ) : ℝ)*a 4 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q12 : (9/5)*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (4/5)*(t 10) + (17/20)*(a 3) + (17/20)*(a 4) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 5) + (((8/5) : ℚ) : ℝ)/2*(t 6+t 10) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r5] at u
    linarith only [u]
  have q13 : (21/10)*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (11/10)*(t 10) + (17/20)*(a 3) + (17/20)*(a 4) ≤ (209363/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false false 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 5) + (((11/5) : ℚ) : ℝ)/2*(t 6+t 10) ≤ (((209363/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r5] at u
    linarith only [u]
  have q14 : (3/2)*(t 0) + (3/2)*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (17/20)*(a 0) + (17/20)*(a 6) ≤ (232951/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true false 8
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 0) + ((3 : ℚ) : ℝ)/2*(t 13+t 0) ≤ (((232951/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q15 : 2*(t 0) + 2*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (17/20)*(a 0) + (17/20)*(a 6) ≤ (532711/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) true false 9
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 0) + ((4 : ℚ) : ℝ)/2*(t 13+t 0) ≤ (((532711/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q16 : (3/2)*(t 14) + 1*(t 15) + 1*(t 16) + (3/2)*(t 17) + (33/20)*(a 7) + (33/20)*(a 8) ≤ (454529/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 7 2 (by decide) (by decide) (by decide +kernel) false true 7
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4 + (((33/10) : ℚ) : ℝ)/2*(a 7+a 8) + ((1 : ℚ) : ℝ)/2*(t 14+t 17) ≤ (((454529/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b0 : -t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).1; change _ ≤ t 0 at h; linarith only [h]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b10 : t 10 ≤ (1/12) := by have h := (step_box C D P m 5 true).2; change t 10 ≤ _ at h; linarith only [h]
  have b13 : -t 13 ≤ (1/12) := by have h := (step_box C D P m 6 false).1; change _ ≤ t 13 at h; linarith only [h]
  have b18 : a 0 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).2; change a 0 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b21 : a 4 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).2; change a 4 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 6 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).2; change a 6 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : a 7 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).2; change a 7 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : a 8 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).2; change a 8 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (130091/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (7013/50000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (17987/50000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (80303/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (80303/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (998701/1000000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (1299/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (6281/40000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (13719/40000))))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (72727/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (89091/200000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (80303/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left b13 (by norm_num : (0 : ℝ) ≤ (1/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (7/20000000)))
      (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (3/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (7/10000000)))
      (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (7/10000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(49943407149973/50000000000000) := by linarith only [aggregate,turns]
  have strict : ((49943407149973/50000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block021
