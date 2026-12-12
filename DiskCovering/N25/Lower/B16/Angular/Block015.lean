module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block015

theorem actual_check : (fun q : ℚ => decide (q<1)) ((123269182031007/125000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [6] (some 2)) : False := by
  classical
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 2=P.arc 1 := P.double_arc_eq 2 domain.2
  have marked : (2 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 2 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  have q2 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  have q3 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  have q4 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  have q5 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  have q6 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  have q7 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  have q8 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  have q9 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  have q10 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  have q11 : (P.X 1+P.Y 1+(P.X 2+P.Y 2))+(((21/50) : ℚ) : ℝ)*P.arc 2 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 2 marked true rfl
  rw [sameArc] at q11
  have q12 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((3 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 6 ear6 true false
  have q13 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((4 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 2 6 ear6 true false
  have q14 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+((1 : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false true
  have box16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have box20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (21/50)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (727273/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (272727/1000000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (727273/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (272727/1000000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (7/50))))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (7/50)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (8/25)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (13/50))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (7/25)))
      (add_le_add (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((123269182031007/125000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (123269182031007/125000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(123269182031007/125000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block015
