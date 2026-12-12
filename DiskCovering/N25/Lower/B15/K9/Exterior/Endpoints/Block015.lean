module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block015

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 1, 3, 4, 4, 6, 7, 7], [(0,2), (3,2), (6,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((6247511841/6250000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r2 : a 2=a 1 := arc_eq C D P m src _ _ (by rfl)
  have r5 : a 5=a 4 := arc_eq C D P m src _ _ (by rfl)
  have r8 : a 8=a 7 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 3) + -1*(a 4) + -1*(a 6) + -1*(a 7) ≤ (-770479/2500000) := by
    have u := selected_budget C D P m src hB ({0, 1, 3, 4, 6, 7} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 3, 4, 6, 7} : Finset (Fin 9)).card = 6 := by decide
    have hsum : ∑ i ∈ ({0, 1, 3, 4, 6, 7} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 3 + a 4 + a 6 + a 7 := by simp [a, add_assoc]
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
  have q3 : 1*(t 5) + (21/100)*(a 1) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 2 false true
    change (t 5) + (((21/50) : ℚ) : ℝ)/2*a 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    rw [r2] at u
    linarith only [u]
  have q4 : 1*(t 7) + (1/2)*(a 3) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 3 false true
    change (t 7) + ((1 : ℚ) : ℝ)/2*a 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 7) + (3/4)*(a 3) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 3 false true
    change (t 7) + (((3/2) : ℚ) : ℝ)/2*a 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 11) + (21/100)*(a 4) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 5 false true
    change (t 11) + (((21/50) : ℚ) : ℝ)/2*a 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    rw [r5] at u
    linarith only [u]
  have q7 : 1*(t 13) + (1/2)*(a 6) ≤ (96421/1000000) := by
    have u := half_price C D P m 4 rfl 6 false true
    change (t 13) + ((1 : ℚ) : ℝ)/2*a 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 13) + (3/4)*(a 6) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 6 false true
    change (t 13) + (((3/2) : ℚ) : ℝ)/2*a 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 17) + (21/100)*(a 7) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 8 false true
    change (t 17) + (((21/50) : ℚ) : ℝ)/2*a 8 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    rw [r8] at u
    linarith only [u]
  have q10 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (21/50)*(a 1) ≤ (112247/500000) := by
    have u := group_price C D P m src 1 2 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 4) + (((21/50) : ℚ) : ℝ)*a 1 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q11 : 1*(t 8) + 1*(t 9) + 1*(t 10) + 1*(t 11) + (21/50)*(a 4) ≤ (112247/500000) := by
    have u := group_price C D P m src 4 2 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 4 0 4) + (((21/50) : ℚ) : ℝ)*a 4 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q12 : 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (21/50)*(a 7) ≤ (112247/500000) := by
    have u := group_price C D P m src 7 2 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 4) + (((21/50) : ℚ) : ℝ)*a 7 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q13 : (9/5)*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + (4/5)*(t 4) + (17/20)*(a 0) + (17/20)*(a 1) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 0+a 2) + (((8/5) : ℚ) : ℝ)/2*(t 0+t 4) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r2] at u
    linarith only [u]
  have q14 : (21/10)*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + (11/10)*(t 4) + (17/20)*(a 0) + (17/20)*(a 1) ≤ (209363/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 2 (by decide) (by decide) (by decide +kernel) false false 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 0+a 2) + (((11/5) : ℚ) : ℝ)/2*(t 0+t 4) ≤ (((209363/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r2] at u
    linarith only [u]
  have q15 : (9/5)*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (4/5)*(t 10) + (17/20)*(a 3) + (17/20)*(a 4) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 5) + (((8/5) : ℚ) : ℝ)/2*(t 6+t 10) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r5] at u
    linarith only [u]
  have q16 : (21/10)*(t 6) + 1*(t 7) + 1*(t 8) + 1*(t 9) + (11/10)*(t 10) + (17/20)*(a 3) + (17/20)*(a 4) ≤ (209363/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 3 2 (by decide) (by decide) (by decide +kernel) false false 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 3 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 3+a 5) + (((11/5) : ℚ) : ℝ)/2*(t 6+t 10) ≤ (((209363/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r5] at u
    linarith only [u]
  have q17 : (9/5)*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + (4/5)*(t 16) + (17/20)*(a 6) + (17/20)*(a 7) ≤ (193643/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 6 2 (by decide) (by decide) (by decide +kernel) false false 3
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 8) + (((8/5) : ℚ) : ℝ)/2*(t 12+t 16) ≤ (((193643/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have q18 : (21/10)*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + (11/10)*(t 16) + (17/20)*(a 6) + (17/20)*(a 7) ≤ (209363/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 6 2 (by decide) (by decide) (by decide +kernel) false false 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 4 + (((17/10) : ℚ) : ℝ)/2*(a 6+a 8) + (((11/5) : ℚ) : ℝ)/2*(t 12+t 16) ≤ (((209363/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r8] at u
    linarith only [u]
  have b0 : t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).2; change t 0 ≤ _ at h; linarith only [h]
  have b4 : t 4 ≤ (1/12) := by have h := (step_box C D P m 2 true).2; change t 4 ≤ _ at h; linarith only [h]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b10 : t 10 ≤ (1/12) := by have h := (step_box C D P m 5 true).2; change t 10 ≤ _ at h; linarith only [h]
  have b12 : t 12 ≤ (1/12) := by have h := (step_box C D P m 6 true).2; change t 12 ≤ _ at h; linarith only [h]
  have b16 : t 16 ≤ (1/12) := by have h := (step_box C D P m 8 true).2; change t 16 ≤ _ at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (37/50)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (6/25)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (13/50)))))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (6/25)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (13/50))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (6/25)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (13/50)))))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (1/2)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (166667/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))
      (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (166667/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left b10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left b16 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(6247511841/6250000000) := by linarith only [aggregate,turns]
  have strict : ((6247511841/6250000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.NineExterior.Block015
