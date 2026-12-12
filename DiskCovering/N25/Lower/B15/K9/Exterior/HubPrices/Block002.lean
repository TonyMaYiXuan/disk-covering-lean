module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.HubEdges

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.NineExterior.Block002

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 3, 4, 5, 6, 7, 8], [(0,2), (0,3)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((370712594207447/375000000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) (star : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.Present C D P m) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  let x := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.x C D P m
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-673493/1250000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 9 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 7) + (21/100)*(a 3) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 3 false true
    change (t 7) + (((21/50) : ℚ) : ℝ)/2*a 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 16) + (21/100)*(a 8) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 8 true true
    change (t 16) + (((21/50) : ℚ) : ℝ)/2*a 8 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 17) + (3/4)*(a 3) + (3/4)*(a 8) ≤ (49609/125000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true false true true 21 rfl
    change (t 17+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6-(-t 6)) + (((3/2) : ℚ) : ℝ)/2*(a 8+a 3) ≤ (((49609/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q4 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (8/5)*(a 0) + (8/5)*(a 2) ≤ (53729/125000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) false true false true 15 rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6) + (((16/5) : ℚ) : ℝ)/2*(a 0+a 2) ≤ (((53729/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q5 : 1*(x 0) + 1*(x 1) + 1*(x 2) + 1*(x 3) + 1*(x 4) + 1*(x 5) + 1*(x 6) ≤ (2737/500) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.perimeter C D P m star
    simp only [Fin.sum_univ_seven] at u
    linarith only [u]
  have q6 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (11/10)*(t 6) + (11/10)*(t 17) + (17/20)*(a 3) + (17/20)*(a 8) + (-8214491/50000000)*(x 0) ≤ (12721809/50000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.projected C D P m star src (by decide +kernel) true false 4
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6 + (((17/10) : ℚ) : ℝ)/2*(a 8+a 3) + (((11/5) : ℚ) : ℝ)/2*(t 17+t 6) + ((((12721809/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*x 0 ≤ (((12721809/50000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q7 : 1*(t 6) + 1*(t 7) + (1/2)*(a 3) + (-1/10)*(x 1) ≤ (84169/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 3 1 10 (by decide) (by decide)
    change t 6 + t 7 + (((1/2) : ℚ) : ℝ)*a 3 - (((1/10) : ℚ) : ℝ)*x 1 ≤ (((84169/1000000) : ℚ) : ℝ) at u
    linarith only [u]
  have q8 : 1*(t 6) + 1*(t 7) + (1/2)*(a 3) + (-7/50)*(x 1) ≤ (1483/25000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 3 1 11 (by decide) (by decide)
    change t 6 + t 7 + (((1/2) : ℚ) : ℝ)*a 3 - (((7/50) : ℚ) : ℝ)*x 1 ≤ (((1483/25000) : ℚ) : ℝ) at u
    linarith only [u]
  have q9 : 1*(t 8) + 1*(t 9) + (3/4)*(a 4) + (-3/50)*(x 2) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 4 2 14 (by decide) (by decide)
    change t 8 + t 9 + (((3/4) : ℚ) : ℝ)*a 4 - (((3/50) : ℚ) : ℝ)*x 2 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q10 : 1*(t 8) + 1*(t 9) + 1*(a 4) + (-3/50)*(x 2) ≤ (141577/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 4 2 18 (by decide) (by decide)
    change t 8 + t 9 + ((1 : ℚ) : ℝ)*a 4 - (((3/50) : ℚ) : ℝ)*x 2 ≤ (((141577/1000000) : ℚ) : ℝ) at u
    linarith only [u]
  have q11 : 1*(t 10) + 1*(t 11) + (3/4)*(a 5) + (-3/50)*(x 3) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 5 3 14 (by decide) (by decide)
    change t 10 + t 11 + (((3/4) : ℚ) : ℝ)*a 5 - (((3/50) : ℚ) : ℝ)*x 3 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q12 : 1*(t 10) + 1*(t 11) + 1*(a 5) + (-3/50)*(x 3) ≤ (141577/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 5 3 18 (by decide) (by decide)
    change t 10 + t 11 + ((1 : ℚ) : ℝ)*a 5 - (((3/50) : ℚ) : ℝ)*x 3 ≤ (((141577/1000000) : ℚ) : ℝ) at u
    linarith only [u]
  have q13 : 1*(t 12) + 1*(t 13) + (3/4)*(a 6) + (-3/50)*(x 4) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 6 4 14 (by decide) (by decide)
    change t 12 + t 13 + (((3/4) : ℚ) : ℝ)*a 6 - (((3/50) : ℚ) : ℝ)*x 4 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q14 : 1*(t 12) + 1*(t 13) + 1*(a 6) + (-3/50)*(x 4) ≤ (141577/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 6 4 18 (by decide) (by decide)
    change t 12 + t 13 + ((1 : ℚ) : ℝ)*a 6 - (((3/50) : ℚ) : ℝ)*x 4 ≤ (((141577/1000000) : ℚ) : ℝ) at u
    linarith only [u]
  have q15 : 1*(t 14) + 1*(t 15) + (3/4)*(a 7) + (-3/50)*(x 5) ≤ (63141/500000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 7 5 14 (by decide) (by decide)
    change t 14 + t 15 + (((3/4) : ℚ) : ℝ)*a 7 - (((3/50) : ℚ) : ℝ)*x 5 ≤ (((63141/500000) : ℚ) : ℝ) at u
    linarith only [u]
  have q16 : 1*(t 14) + 1*(t 15) + 1*(a 7) + (-3/50)*(x 5) ≤ (141577/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 7 5 18 (by decide) (by decide)
    change t 14 + t 15 + ((1 : ℚ) : ℝ)*a 7 - (((3/50) : ℚ) : ℝ)*x 5 ≤ (((141577/1000000) : ℚ) : ℝ) at u
    linarith only [u]
  have q17 : 1*(t 16) + 1*(t 17) + (1/2)*(a 8) + (-1/10)*(x 6) ≤ (84169/1000000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 8 6 10 (by decide) (by decide)
    change t 16 + t 17 + (((1/2) : ℚ) : ℝ)*a 8 - (((1/10) : ℚ) : ℝ)*x 6 ≤ (((84169/1000000) : ℚ) : ℝ) at u
    linarith only [u]
  have q18 : 1*(t 16) + 1*(t 17) + (1/2)*(a 8) + (-7/50)*(x 6) ≤ (1483/25000) := by
    have u := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubEdges.supported C D P m 8 6 11 (by decide) (by decide)
    change t 16 + t 17 + (((1/2) : ℚ) : ℝ)*a 8 - (((7/50) : ℚ) : ℝ)*x 6 ≤ (((1483/25000) : ℚ) : ℝ) at u
    linarith only [u]
  have b6 : t 6 ≤ (1/12) := by have h := (step_box C D P m 3 true).2; change t 6 ≤ _ at h; linarith only [h]
  have b17 : t 17 ≤ (1/12) := by have h := (step_box C D P m 8 false).2; change t 17 ≤ _ at h; linarith only [h]
  have b18 : -a 0 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).1; change 0 ≤ a 0 at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : -a 2 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).1; change 0 ≤ a 2 at h; linarith only [h]
  have b21 : a 3 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).2; change a 3 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b22 : a 4 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).2; change a 4 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b23 : a 5 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).2; change a 5 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : a 6 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).2; change a 6 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b25 : a 7 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).2; change a 7 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b26 : a 8 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).2; change a 8 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b27 : -x 0 ≤ 0 := by linarith only [(DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths.x_box C D P m star 0).1]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (765771/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (278957/500000)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (278957/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (31237/200000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (478607/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (3/50)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (45651/125000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (47301/1000000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (78957/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (936917/1000000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (63083/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (936917/1000000)))
      (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (63083/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (936917/1000000)))
      (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (63083/1000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (936917/1000000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (63083/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (47301/1000000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (78957/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b6 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left b17 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (765771/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (51/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (1/4000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (1/4000000))))
      (add_le_add (mul_le_mul_of_nonneg_left b26 (by norm_num : (0 : ℝ) ≤ (51/100000000)))
      (mul_le_mul_of_nonneg_left b27 (by norm_num : (0 : ℝ) ≤ (271359/6250000000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(370712594207447/375000000000000) := by linarith only [aggregate,turns]
  have strict : ((370712594207447/375000000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.NineExterior.Block002
