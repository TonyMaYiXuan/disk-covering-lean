module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularRoles

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block069

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open scoped BigOperators

def spec : Spec := ⟨![0, 1, 2, 2, 4, 5, 6, 6, 6], []⟩

theorem actual_check : ((fun q : ℚ => decide (q<1))) ((47712573/50000000)) = true := by
  decide +kernel

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : Map)
    (src : Domain C D P m spec) : False := by
  classical
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
  let t := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
  have r3 : a 3=a 2 := arc_eq C D P m src _ _ (by rfl)
  have r7 : a 7=a 6 := arc_eq C D P m src _ _ (by rfl)
  have r8 : a 8=a 6 := arc_eq C D P m src _ _ (by rfl)
  have q0 : -1*(a 0) + -1*(a 1) + -1*(a 2) + -1*(a 4) + -1*(a 5) + -1*(a 6) ≤ (-770479/2500000) := by
    have u := selected_budget C D P m src hB ({0, 1, 2, 4, 5, 6} : Finset (Fin 9)) (by decide +kernel)
    have hcard : ({0, 1, 2, 4, 5, 6} : Finset (Fin 9)).card = 6 := by decide
    have hsum : ∑ i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 9)), arc C D P m i = a 0 + a 1 + a 2 + a 4 + a 5 + a 6 := by simp [a, add_assoc]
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
  have q3 : 1*(t 2) + (13/40)*(a 1) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 1 true true
    change (t 2) + (((13/20) : ℚ) : ℝ)/2*a 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q4 : 1*(t 3) + (13/40)*(a 1) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 1 false true
    change (t 3) + (((13/20) : ℚ) : ℝ)/2*a 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q5 : 1*(t 4) + 1*(t 5) + 1*(t 6) + 1*(t 7) + (13/20)*(a 2) ≤ (23469/100000) := by
    have u := group_price C D P m src 2 2 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 2 0 4) + (((13/20) : ℚ) : ℝ)*a 2 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have q6 : 1*(t 8) + (13/40)*(a 4) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 4 true true
    change (t 8) + (((13/20) : ℚ) : ℝ)/2*a 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q7 : 1*(t 9) + (13/40)*(a 4) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 4 false true
    change (t 9) + (((13/20) : ℚ) : ℝ)/2*a 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q8 : 1*(t 10) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 true true
    change (t 10) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q9 : 1*(t 11) + (13/40)*(a 5) ≤ (171299/2000000) := by
    have u := half_price C D P m 3 rfl 5 false true
    change (t 11) + (((13/20) : ℚ) : ℝ)/2*a 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 at u
    linarith only [u]
  have q10 : 1*(t 12) + 1*(t 13) + 1*(t 14) + 1*(t 15) + 1*(t 16) + 1*(t 17) + (13/20)*(a 6) ≤ (23469/100000) := by
    have u := group_price C D P m src 6 3 (by decide) (by decide) (by decide +kernel) 35 true true rfl
    change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m 6 0 6) + (((13/20) : ℚ) : ℝ)*a 6 ≤ (((23469/100000) : ℚ) : ℝ) at u
    norm_num [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run, Finset.sum_range_succ, Finset.sum_range_zero] at u
    linarith only [u]
  have aggregate := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (13/20)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ 1)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ 1))))))
  have turns := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.winding C D P m
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight] at turns
  norm_num at turns
  have upper : (1:ℝ)≤(47712573/50000000) := by linarith only [aggregate,turns]
  have strict : ((47712573/50000000):ℝ)<1 := by simpa using Rat.cast_lt (K := ℝ).mpr (of_decide_eq_true actual_check)
  exact (not_lt_of_ge upper) strict

end DiskCovering.N25.Lower.B15.K9.Exterior.Angles.NineExterior.Block069
