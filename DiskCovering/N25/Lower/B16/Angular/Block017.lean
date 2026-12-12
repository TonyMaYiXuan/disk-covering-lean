module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block017

theorem actual_check : (fun q : ℚ => decide (q<1)) ((1492697497741499/1500000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 3] (some 2)) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear3 : P.Ear 3 := domain.1 3 (by decide)
  have sameArc : P.arc 2=P.arc 1 := P.double_arc_eq 2 domain.2
  have marked : (2 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 2 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.X 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 true
  have q2 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  have q3 : P.X 1+((0 : ℚ) : ℝ)/2*P.arc 1 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 1 true
  have q4 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  have q5 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  have q6 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  have q7 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  have q8 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  have q9 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  have q10 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  have q11 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  have q12 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  have q13 : (P.X 1+P.Y 1+(P.X 2+P.Y 2))+((0 : ℚ) : ℝ)*P.arc 2 ≤ (((108193/500000) : ℚ) : ℝ) := by
    exact P.dual_price 32 2 marked true rfl
  rw [sameArc] at q13
  have q14 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  rw [sameArc] at q14
  have q15 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  have q16 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 false false
  rw [sameArc] at q16
  have q17 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false false
  rw [sameArc] at q17
  have q18 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+((1 : ℚ) : ℝ)/2*(P.arc 2+P.arc 5)+((3 : ℚ) : ℝ)/2*(P.Y 2+P.X 5) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 3 ear3 true false
  rw [sameArc] at q18
  have q19 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+(((17/10) : ℚ) : ℝ)/2*(P.arc 3+P.arc 4)+(((8/5) : ℚ) : ℝ)/2*(P.X 3+P.Y 4) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 3 ear3 false true
  have q20 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+(((5/2) : ℚ) : ℝ)/2*(P.arc 3+P.arc 4)+(((8/5) : ℚ) : ℝ)/2*(P.X 3+P.Y 4) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 3 ear3 false true
  have box2 : P.X 1 ≤ 1/12 := by linarith only [(P.half_box 1).2.1]
  have box3 : P.Y 1 ≤ 1/12 := by linarith only [(P.half_box 1).2.2.2]
  have box6 : -P.X 3 ≤ 1/12 := by linarith only [(P.half_box 3).1]
  have box7 : -P.Y 3 ≤ 1/12 := by linarith only [(P.half_box 3).2.2.1]
  have box8 : -P.X 4 ≤ 1/12 := by linarith only [(P.half_box 4).1]
  have box9 : -P.Y 4 ≤ 1/12 := by linarith only [(P.half_box 4).2.2.1]
  have box16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have box17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have box18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have box19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have box20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have box21 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have box22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (12183/25000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (140463/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (455567/1000000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (351/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (56543/200000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (56543/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (227081/500000)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1)))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (414609/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (585391/1000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (383931/500000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (227081/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (116069/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (351/200000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (5439/25000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (4649/50000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (90973/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (115761/1000000)))
      (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (237633/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box2 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box3 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box6 (by norm_num : (0 : ℝ) ≤ (3/2500000)))
      (mul_le_mul_of_nonneg_left box7 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box8 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box9 (by norm_num : (0 : ℝ) ≤ (3/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (1/4000000)))
      (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (1/4000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (19/40000000)))
      (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (19/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((1492697497741499/1500000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (1492697497741499/1500000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(1492697497741499/1500000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block017
