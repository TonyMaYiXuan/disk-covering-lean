module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block019

theorem actual_check : (fun q : ℚ => decide (q<1)) ((7339064506213/7500000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 4] none) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear4 : P.Ear 4 := domain.1 4 (by decide)
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  have q2 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  have q3 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  have q4 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  have q5 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  have q6 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  have q7 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  have q8 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  have q9 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 0 ear0 true false
  have q10 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 2 0 ear0 true false
  have q11 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 false true
  have q12 : (P.X 4+P.Y 4+(P.X 5+P.Y 5))+((1 : ℚ) : ℝ)/2*(P.arc 3+P.arc 6)+((3 : ℚ) : ℝ)/2*(P.Y 3+P.X 6) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 4 ear4 true false
  have q13 : (P.X 4+P.Y 4+(P.X 5+P.Y 5))+((1 : ℚ) : ℝ)/2*(P.arc 3+P.arc 6)+((4 : ℚ) : ℝ)/2*(P.Y 3+P.X 6) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 2 4 ear4 true false
  have q14 : (P.X 4+P.Y 4+(P.X 5+P.Y 5))+(((5/2) : ℚ) : ℝ)/2*(P.arc 4+P.arc 5)+((1 : ℚ) : ℝ)/2*(P.X 4+P.Y 5) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 4 ear4 false true
  have box0 : -P.X 0 ≤ 1/12 := by linarith only [(P.half_box 0).1]
  have box1 : -P.Y 0 ≤ 1/12 := by linarith only [(P.half_box 0).2.2.1]
  have box2 : -P.X 1 ≤ 1/12 := by linarith only [(P.half_box 1).1]
  have box3 : -P.Y 1 ≤ 1/12 := by linarith only [(P.half_box 1).2.2.1]
  have box4 : -P.X 2 ≤ 1/12 := by linarith only [(P.half_box 2).1]
  have box7 : -P.Y 3 ≤ 1/12 := by linarith only [(P.half_box 3).2.2.1]
  have box8 : -P.X 4 ≤ 1/12 := by linarith only [(P.half_box 4).1]
  have box9 : -P.Y 4 ≤ 1/12 := by linarith only [(P.half_box 4).2.2.1]
  have box10 : -P.X 5 ≤ 1/12 := by linarith only [(P.half_box 5).1]
  have box11 : -P.Y 5 ≤ 1/12 := by linarith only [(P.half_box 5).2.2.1]
  have box12 : -P.X 6 ≤ 1/12 := by linarith only [(P.half_box 6).1]
  have box15 : -P.Y 7 ≤ 1/12 := by linarith only [(P.half_box 7).2.2.1]
  have box16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have box17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have box18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have box19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have box20 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have box21 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have box22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have box23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (473333/1000000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (78889/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (78889/500000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (78889/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (78889/500000)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ 1)))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (106667/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (21/50)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (78889/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (106667/1000000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (21/50))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (78889/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left box0 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box1 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box2 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box3 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box4 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box7 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box8 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box9 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box10 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box11 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box12 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box15 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box23 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((7339064506213/7500000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (7339064506213/7500000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(7339064506213/7500000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block019
