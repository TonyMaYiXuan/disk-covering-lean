module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.EightOne.Block000

theorem actual_check : (fun q : ℚ => decide (q<1)) ((1483613806808929/1500000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] none) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  have q2 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  have q3 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  have q4 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  have q5 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  have q6 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  have q7 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  have q8 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  have q9 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  have q10 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  have q11 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  have q12 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  have q13 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  have q14 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  have q15 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  have q16 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  have q17 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  have q18 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  have q19 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((16/5) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 0 ear0 false true false rfl
  have q20 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((11/5) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 6 ear6 true false true rfl
  have q21 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((16/5) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 6 ear6 false true false rfl
  have q22 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((16/5) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 6 ear6 false false false rfl
  have box0 : P.X 0 ≤ 1/12 := by linarith only [(P.half_box 0).2.1]
  have box1 : P.Y 0 ≤ 1/12 := by linarith only [(P.half_box 0).2.2.2]
  have box2 : P.X 1 ≤ 1/12 := by linarith only [(P.half_box 1).2.1]
  have box3 : P.Y 1 ≤ 1/12 := by linarith only [(P.half_box 1).2.2.2]
  have box12 : P.X 6 ≤ 1/12 := by linarith only [(P.half_box 6).2.1]
  have box13 : P.Y 6 ≤ 1/12 := by linarith only [(P.half_box 6).2.2.2]
  have box14 : P.X 7 ≤ 1/12 := by linarith only [(P.half_box 7).2.1]
  have box15 : P.Y 7 ≤ 1/12 := by linarith only [(P.half_box 7).2.2.2]
  have box16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have box17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have box18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have box19 : P.arc 3 ≤ (192169/2500000) := by linarith only [(P.arc_box 3).2]
  have box20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have box21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have box22 : P.arc 6 ≤ (192169/2500000) := by linarith only [(P.arc_box 6).2]
  have box23 : P.arc 7 ≤ (192169/2500000) := by linarith only [(P.arc_box 7).2]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (825483/1000000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (227799/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (227799/500000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (227799/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (272201/500000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (498621/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1379/500000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (498621/500000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (1379/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (272201/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (227799/500000)))
      (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (227799/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (13017/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (390513/1000000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (227799/500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (88803/1000000)))
      (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (227799/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (67447/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q22 (by norm_num : (0 : ℝ) ≤ (5339/250000)))
      (mul_le_mul_of_nonneg_left box0 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box1 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box2 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box3 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box12 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box13 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box14 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box15 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (29/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (3/2500000)))
      (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (39/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (7/20000000)))
      (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (7/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (39/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (3/2500000)))
      (mul_le_mul_of_nonneg_left box23 (by norm_num : (0 : ℝ) ≤ (7/8000000)))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((1483613806808929/1500000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (1483613806808929/1500000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(1483613806808929/1500000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B15.K8.One.EightOne.Block000
