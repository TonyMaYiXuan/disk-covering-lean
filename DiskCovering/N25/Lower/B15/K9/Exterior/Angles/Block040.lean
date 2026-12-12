module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularRoles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block040

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 3, 4, 5, 6, 7, 8], [(0,3), (5,2)]⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((11952819087631/12500000000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 3) + -1*(a 4) + -1*(a 5) + -1*(a 6) + -1*(a 7) + -1*(a 8) ≤ (-673493/1250000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)).card = 9 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 + a 8 := by simp [a, add_assoc]
    rw [hcard, hsum] at u
    norm_num [Classification.AngularCaps.cap] at u
    linarith only [u]
  have q1 : 1*(t 6) + (21/100)*(a 3) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 3 true true
    change (t 6) + (((21/50) : ℚ) : ℝ)/2*a 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q2 : 1*(t 7) + (21/100)*(a 3) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 3 false true
    change (t 7) + (((21/50) : ℚ) : ℝ)/2*a 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q3 : 1*(t 8) + (21/100)*(a 4) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 4 true true
    change (t 8) + (((21/50) : ℚ) : ℝ)/2*a 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 9) + (21/100)*(a 4) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 4 false true
    change (t 9) + (((21/50) : ℚ) : ℝ)/2*a 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 14) + (21/100)*(a 7) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 7 true true
    change (t 14) + (((21/50) : ℚ) : ℝ)/2*a 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q6 : 1*(t 15) + (21/100)*(a 7) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 7 false true
    change (t 15) + (((21/50) : ℚ) : ℝ)/2*a 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 16) + (21/100)*(a 8) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 8 true true
    change (t 16) + (((21/50) : ℚ) : ℝ)/2*a 8 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 17) + (21/100)*(a 8) ≤ (80157/1000000) := by
    have u := half_price C D P m 2 rfl 8 false true
    change (t 17) + (((21/50) : ℚ) : ℝ)/2*a 8 ≤ (((80157/500000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 17) + (3/4)*(a 3) + (3/4)*(a 8) ≤ (49609/125000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) true false true true 21 rfl
    change (t 17+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6-(-t 6)) + (((3/2) : ℚ) : ℝ)/2*(a 8+a 3) ≤ (((49609/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q10 : 1*(t 0) + 1*(t 1) + 1*(t 2) + 1*(t 3) + 1*(t 4) + 1*(t 5) + (8/5)*(a 0) + (8/5)*(a 2) ≤ (53729/125000) := by
    have u := chord_price C D P m src 0 3 (by decide) (by decide) (by decide +kernel) false true false true 15 rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 0 0 6) + (((16/5) : ℚ) : ℝ)/2*(a 0+a 2) ≤ (((53729/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q11 : 1*(t 9) + 1*(t 10) + 1*(t 11) + 1*(t 12) + 1*(t 13) + 1*(t 14) + (3/4)*(a 4) + (3/4)*(a 7) ≤ (49609/125000) := by
    have u := chord_price C D P m src 5 2 (by decide) (by decide) (by decide +kernel) true false true true 21 rfl
    change (t 9+DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 5 0 4-(-t 14)) + (((3/2) : ℚ) : ℝ)/2*(a 4+a 7) ≤ (((49609/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q12 : 1*(t 10) + 1*(t 11) + 1*(t 12) + 1*(t 13) + (8/5)*(a 5) + (8/5)*(a 6) ≤ (53729/125000) := by
    have u := chord_price C D P m src 5 2 (by decide) (by decide) (by decide +kernel) false true false true 15 rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 5 0 4) + (((16/5) : ℚ) : ℝ)/2*(a 5+a 6) ≤ (((53729/125000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have b18 : a 0 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 0)).2; change a 0 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b19 : a 1 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 1)).2; change a 1 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b20 : a 2 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 2)).2; change a 2 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b21 : -a 3 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 3)).1; change 0 ≤ a 3 at h; linarith only [h]
  have b22 : -a 4 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 4)).1; change 0 ≤ a 4 at h; linarith only [h]
  have b23 : a 5 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 5)).2; change a 5 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b24 : a 6 ≤ (192169/2500000) := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 6)).2; change a 6 ≤ _ at h; norm_num [Classification.AngularCaps.cap] at h; linarith only [h]
  have b25 : -a 7 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 7)).1; change 0 ≤ a 7 at h; linarith only [h]
  have b26 : -a 8 ≤ 0 := by have h := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.share_box C (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m 8)).1; change 0 ≤ a 8 at h; linarith only [h]
  have aggregate := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (717757/1000000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (224299/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (224299/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (224299/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (224299/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (275701/500000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (224299/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (275701/500000)))
      (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (224299/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left b18 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b19 (by norm_num : (0 : ℝ) ≤ (717757/1000000)))
      (mul_le_mul_of_nonneg_left b20 (by norm_num : (0 : ℝ) ≤ (1/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b21 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left b22 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left b23 (by norm_num : (0 : ℝ) ≤ (1/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left b24 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left b25 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left b26 (by norm_num : (0 : ℝ) ≤ (1/12500000))))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(11952819087631/12500000000000) := by linarith only [aggregate,turns]
  have strict : ((11952819087631/12500000000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block040
