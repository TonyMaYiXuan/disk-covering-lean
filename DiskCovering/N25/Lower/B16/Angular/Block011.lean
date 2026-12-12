module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block011

theorem actual_check : (fun q : ℚ => decide (q<1)) ((243728616021897/250000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 3] (some 6)) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear3 : P.Ear 3 := domain.1 3 (by decide)
  have sameArc : P.arc 6=P.arc 5 := P.double_arc_eq 6 domain.2
  have marked : (6 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 6 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.X 2+((0 : ℚ) : ℝ)/2*P.arc 2 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 2 true
  have q2 : P.Y 2+((0 : ℚ) : ℝ)/2*P.arc 2 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 2 false
  have q3 : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 false
  rw [sameArc] at q3
  have q4 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  have q5 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  have q6 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  have q7 : (P.X 5+P.Y 5+(P.X 6+P.Y 6))+(((1/5) : ℚ) : ℝ)*P.arc 6 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 6 marked true rfl
  rw [sameArc] at q7
  have q8 : (P.Y 5+P.X 6)+(((1/5) : ℚ) : ℝ)*P.arc 6 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 6 marked false rfl
  rw [sameArc] at q8
  have q9 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((13/20) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((74857/200000) : ℚ) : ℝ) := by
    exact P.short_price 19 0 ear0 true false true rfl
  have q10 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  have q11 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((16/5) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 0 ear0 false true false rfl
  have q12 : (P.Y 2+(P.X 3+P.Y 3+(P.X 4+P.Y 4))-(-P.X 5))+(((13/20) : ℚ) : ℝ)/2*(P.arc 2+P.arc 5) ≤ (((74857/200000) : ℚ) : ℝ) := by
    exact P.short_price 19 3 ear3 true false true rfl
  have q13 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+(((11/5) : ℚ) : ℝ)/2*(P.arc 3+P.arc 4) ≤ (((370241/1000000) : ℚ) : ℝ) := by
    exact P.short_price 14 3 ear3 false true false rfl
  have box16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have box17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have box18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have box19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have box20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have box21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have box22 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (22541/50000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (140881/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (102459/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (147541/250000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (140667/200000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (59333/200000)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (140881/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (102459/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (147541/250000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (286007/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (9139/62500)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (140881/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (147541/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (102459/250000)))
      (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (1/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (1/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (7/25000000))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((243728616021897/250000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (243728616021897/250000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(243728616021897/250000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block011
