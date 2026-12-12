module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block014

theorem actual_check : (fun q : ℚ => decide (q<1)) ((9841394050547/10000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 3, 6] (some 0)) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear3 : P.Ear 3 := domain.1 3 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 0 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q1
  have q2 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  have q3 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  have q4 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  have q5 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  have q6 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  have q7 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  have q8 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  have q9 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  have q10 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  have q11 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  have q12 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q12
  have q13 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  have q14 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q14
  have q15 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+((1 : ℚ) : ℝ)/2*(P.arc 2+P.arc 5)+((3 : ℚ) : ℝ)/2*(P.Y 2+P.X 5) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 3 ear3 true false
  have q16 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+((1 : ℚ) : ℝ)/2*(P.arc 2+P.arc 5)+((4 : ℚ) : ℝ)/2*(P.Y 2+P.X 5) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 2 3 ear3 true false
  have q17 : (P.X 3+P.Y 3+(P.X 4+P.Y 4))+(((5/2) : ℚ) : ℝ)/2*(P.arc 3+P.arc 4)+((1 : ℚ) : ℝ)/2*(P.X 3+P.Y 4) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 3 ear3 false true
  have q18 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q18
  have box0 : P.X 0 ≤ 1/12 := by linarith only [(P.half_box 0).2.1]
  have box3 : P.Y 1 ≤ 1/12 := by linarith only [(P.half_box 1).2.2.2]
  have box5 : -P.Y 2 ≤ 1/12 := by linarith only [(P.half_box 2).2.2.1]
  have box6 : -P.X 3 ≤ 1/12 := by linarith only [(P.half_box 3).1]
  have box7 : -P.Y 3 ≤ 1/12 := by linarith only [(P.half_box 3).2.2.1]
  have box8 : -P.X 4 ≤ 1/12 := by linarith only [(P.half_box 4).1]
  have box9 : -P.Y 4 ≤ 1/12 := by linarith only [(P.half_box 4).2.2.1]
  have box10 : -P.X 5 ≤ 1/12 := by linarith only [(P.half_box 5).1]
  have box12 : P.X 6 ≤ 1/12 := by linarith only [(P.half_box 6).2.1]
  have box15 : P.Y 7 ≤ 1/12 := by linarith only [(P.half_box 7).2.2.2]
  have box16 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have box17 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have box18 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have box19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have box20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have box21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (473333/1000000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (83559/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (741881/1000000)))
      (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (97237/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (177603/250000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (78889/500000)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (78889/500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (158397/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (398219/500000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (62219/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (84/125)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (155547/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (1067/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (106667/1000000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (21/50))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (78889/250000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (101781/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left box0 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left box3 (by norm_num : (0 : ℝ) ≤ (1/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box5 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box6 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box7 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box8 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box9 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box10 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box12 (by norm_num : (0 : ℝ) ≤ (1/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left box15 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (51/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (1/6250000)))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((9841394050547/10000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (9841394050547/10000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(9841394050547/10000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block014
