module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularRoles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block033

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![7, 1, 2, 3, 4, 5, 6, 7, 7], [(0,3)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((2489301327299/2500000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r0 : a 0=a 7 := arc_eq C D P m src _ _ (by rfl)
  have r8 : a 8=a 7 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) ≤ (-120331/312500) := by
    have u := selected_budget C D P m src hB ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)).card = 7 := by decide
    have hsum : ∑ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)), arc C D P m i = a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 2) + (3/4)*(a 1) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 1 true true
    change (t 2) + (((3/2) : ℚ) : ℝ)/2*a 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 3) + (3/4)*(a 1) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 1 false true
    change (t 3) + (((3/2) : ℚ) : ℝ)/2*a 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 4) + (3/4)*(a 2) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 2 true true
    change (t 4) + (((3/2) : ℚ) : ℝ)/2*a 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 5) + (3/4)*(a 2) ≤ (7123/62500) := by
    have u := half_price C D P m 5 rfl 2 false true
    change (t 5) + (((3/2) : ℚ) : ℝ)/2*a 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 6) + (21/100)*(a 3) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 3 true true
    change (t 6) + (((21/50) : ℚ) : ℝ)/2*a 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 7) + (21/100)*(a 3) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 3 false true
    change (t 7) + (((21/50) : ℚ) : ℝ)/2*a 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 8) + (13/40)*(a 4) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 4 true true
    change (t 8) + (((13/20) : ℚ) : ℝ)/2*a 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 9) + (13/40)*(a 4) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 4 false true
    change (t 9) + (((13/20) : ℚ) : ℝ)/2*a 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 10) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 true true
    change (t 10) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 11) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 false true
    change (t 11) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q11 : 1*(t 12) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 true true
    change (t 12) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q12 : 1*(t 13) + (13/40)*(a 6) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 6 false true
    change (t 13) + (((13/20) : ℚ) : ℝ)/2*a 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q13 : 1*(t 14) + (1/10)*(a 7) ≤ (76823/1000000) := by
    have u := half_price C D P m 1 rfl 7 true true
    change (t 14) + (((1/5) : ℚ) : ℝ)/2*a 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q14 : 1*(t 0) + 1*(t 1) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (1/5)*(a 7) ≤ (218313/1000000) := by
    have u := group_price C D P m src 7 3 (by decide) (by decide) (by decide +kernel) 33 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 6) + (((1/5) : ℚ) : ℝ)*a 7 ≤ (((218313/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [show step C D P m 18 = t 0 from rfl, show step C D P m 19 = t 1 from rfl] at u
    linarith only [u]
  have q15 : 1*(t 0) + 1*(t 1) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (21/50)*(a 7) ≤ (112247/500000) := by
    have u := group_price C D P m src 7 3 (by decide) (by decide) (by decide +kernel) 34 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 0 6) + (((21/50) : ℚ) : ℝ)*a 7 ≤ (((112247/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [show step C D P m 18 = t 0 from rfl, show step C D P m 19 = t 1 from rfl] at u
    linarith only [u]
  have q16 : 1*(t 0) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (1/5)*(a 7) ≤ (53079/500000) := by
    have u := group_price C D P m src 7 3 (by decide) (by decide) (by decide +kernel) 25 false true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 7 1 4) + (((1/5) : ℚ) : ℝ)*a 7 ≤ (((53079/500000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [show step C D P m 18 = t 0 from rfl] at u
    linarith only [u]
  have q17 : 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(t 6) + (1/2)*(a 3) + (1/2)*(a 7) ≤ (381229/1000000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) false false true true 20 rfl
    change ((-t 0)+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6-(-t 6)) + ((1 : ℚ) : ℝ)/2*(a 0+a 3) ≤ (((381229/1000000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r0] at u
    linarith only [u]
  have q18 : 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(t 6) + (3/4)*(a 3) + (3/4)*(a 7) ≤ (49609/125000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) false false true true 21 rfl
    change ((-t 0)+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6-(-t 6)) + (((3/2) : ℚ) : ℝ)/2*(a 0+a 3) ≤ (((49609/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    rw [r0] at u
    linarith only [u]
  have b18 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 2 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).2; change a 2 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : -a 3 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).1; change 0 ≤ a 3 at h; linarith only [h]
  have b24 : -a 7 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).1; change 0 ≤ a 7 at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (13/20)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (433333/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (433333/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (433333/1000000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (433333/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (433333/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ 1))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (566667/1000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (115909/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (40303/200000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (566667/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (38/125)))
      (add_le_add (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (262667/1000000)))
      (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (9/50000000)))
      (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (1/4000000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(2489301327299/2500000000000) := by linarith only [aggregate,turns]
  have strict : ((2489301327299/2500000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block033
