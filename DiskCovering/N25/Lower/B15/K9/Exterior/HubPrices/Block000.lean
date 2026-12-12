module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.HubEdges

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.NineExterior.Block000

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 1, 1, 4, 5, 6, 7, 8], [(0,2), (0,3)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((2985041469727/3000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) (star : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.Present C D P m) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  let x := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.x C D P m
  have r2 : a 2=a 1 := arc_eq C D P m src _ _ (by rfl)
  have r3 : a 3=a 1 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-120331/312500) := by
    have u := selected_budget C D P m src hB ({0, 1, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 7 := by decide
    have hsum : ∑ i ∈ ({0, 1, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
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
  have q3 : 1*(t 7) + (1/10)*(a 1) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 3 false true
    change (t 7) + (((1/5) : ℚ) : ℝ)/2*a 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    rw [r3] at u
    linarith only [u]
  have q4 : 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 7) + (1/5)*(a 1) ≤ (218313/1000000) := by
    have u := group_price C D P m src 1 3 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 1 0 6) + (((1/5) : ℚ) : ℝ)*a 1 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q5 : (3/2)*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (1/2)*(t 6) + (17/20)*(a 0) + (17/20)*(a 1) ≤ (362963/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.EndpointCaps.paid C D P m src 0 3 (by decide) (by decide) (by decide +kernel) false false 10
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((17/10) : ℚ) : ℝ)/2*(a 0+a 3) + ((1 : ℚ) : ℝ)/2*(t 0+t 6) ≤ (((362963/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r3] at u
    linarith only [u]
  have q6 : 1*(x 0) + 1*(x 1) + 1*(x 2) + 1*(x 3) + 1*(x 4) + 1*(x 5) + 1*(x 6) ≤ (2737/500) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.perimeter C D P m star
    simp only [Fin.sum_univ_seven] at u
    linarith only [u]
  have q7 : (3/2)*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (1/2)*(t 6) + (17/20)*(a 0) + (17/20)*(a 1) + (-8872687/50000000)*(x 0) ≤ (9275463/50000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.projected C D P m star src (by decide +kernel) false false 10
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((17/10) : ℚ) : ℝ)/2*(a 0+a 3) + ((1 : ℚ) : ℝ)/2*(t 0+t 6) + ((((9275463/50000000) : ℚ) : ℝ)-(((362963/1000000) : ℚ) : ℝ))*x 0 ≤ (((9275463/50000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r3] at u
    linarith only [u]
  have q8 : 1*(t 6) + 1*(t 7) + (1/4)*(a 1) + (-9/50)*(x 1) ≤ (30881/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 3 1 7 (by decide) (by decide)
    change t 6 + t 7 + (((1/4) : ℚ) : ℝ)*a 3 - (((9/50) : ℚ) : ℝ)*x 1 ≤ (((30881/1000000) : ℚ) : ℝ) at u
    rw [r3] at u
    linarith only [u]
  have q9 : 1*(t 8) + 1*(t 9) + (3/4)*(a 4) + (-3/50)*(x 2) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 4 2 14 (by decide) (by decide)
    change t 8 + t 9 + (((3/4) : ℚ) : ℝ)*a 4 - (((3/50) : ℚ) : ℝ)*x 2 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q10 : 1*(t 10) + 1*(t 11) + (3/4)*(a 5) + (-3/50)*(x 3) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 5 3 14 (by decide) (by decide)
    change t 10 + t 11 + (((3/4) : ℚ) : ℝ)*a 5 - (((3/50) : ℚ) : ℝ)*x 3 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q11 : 1*(t 12) + 1*(t 13) + (3/4)*(a 6) + (-3/50)*(x 4) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 6 4 14 (by decide) (by decide)
    change t 12 + t 13 + (((3/4) : ℚ) : ℝ)*a 6 - (((3/50) : ℚ) : ℝ)*x 4 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q12 : 1*(t 14) + 1*(t 15) + (3/4)*(a 7) + (-3/50)*(x 5) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 7 5 14 (by decide) (by decide)
    change t 14 + t 15 + (((3/4) : ℚ) : ℝ)*a 7 - (((3/50) : ℚ) : ℝ)*x 5 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q13 : 1*(t 16) + 1*(t 17) + (3/4)*(a 8) + (-3/50)*(x 6) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 8 6 14 (by decide) (by decide)
    change t 16 + t 17 + (((3/4) : ℚ) : ℝ)*a 8 - (((3/50) : ℚ) : ℝ)*x 6 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have b0 : t 0 ≤ (1/12) := by have h := (step_box C D P m 0 true).2; change t 0 ≤ _ at h; linarith only [h]
  have b2 : t 2 ≤ (1/12) := by have h := (step_box C D P m 1 true).2; change t 2 ≤ _ at h; linarith only [h]
  have b3 : t 3 ≤ (1/12) := by have h := (step_box C D P m 1 false).2; change t 3 ≤ _ at h; linarith only [h]
  have b4 : t 4 ≤ (1/12) := by have h := (step_box C D P m 2 true).2; change t 4 ≤ _ at h; linarith only [h]
  have b5 : t 5 ≤ (1/12) := by have h := (step_box C D P m 2 false).2; change t 5 ≤ _ at h; linarith only [h]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b7 : t 7 ≤ (1/12) := by have h := (step_box C D P m 3 false).2; change t 7 ≤ _ at h; linarith only [h]
  have b18 : a 0 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).2; change a 0 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b25 : -x 0 ≤ 0 := by linarith only [(DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.x_box C D P m star 0).1]
  have b26 : -x 1 ≤ 0 := by linarith only [(DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.x_box C D P m star 1).1]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3/4)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (266667/1000000)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (66667/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (6571/20000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (3/50)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (84529/250000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (333333/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b5 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left b7 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (3/4000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (640577/12500000000000)))
      (mul_le_mul_of_nonneg_left b26 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(2985041469727/3000000000000) := by linarith only [aggregate,turns]
  have strict : ((2985041469727/3000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.NineExterior.Block000
