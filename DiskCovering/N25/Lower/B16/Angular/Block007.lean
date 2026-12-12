module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block007

theorem actual_check : (fun q : ℚ => decide (q<1)) ((736452945658679/750000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 3, 6] (some 3)) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear3 : P.Ear 3 := domain.1 3 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 3 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  have q2 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  have q3 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  have q4 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  have q5 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  have q6 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  have q7 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  have q8 : P.X 5+((0 : ℚ) : ℝ)/2*P.arc 5 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 5 true
  have q9 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  have q10 : P.Y 5+((0 : ℚ) : ℝ)/2*P.arc 5 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 5 false
  have q11 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  have q12 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  have q13 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  have q14 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  have q15 : (P.X 2+P.Y 2+(P.X 3+P.Y 3))+(((1/5) : ℚ) : ℝ)*P.arc 3 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 3 marked true rfl
  rw [sameArc] at q15
  have q16 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1) ≤ (((370241/1000000) : ℚ) : ℝ) := by
    exact P.short_price 14 0 ear0 true true false rfl
  have q17 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  have q18 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  have q19 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((16/5) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 6 ear6 false true false rfl
  have q20 : (P.Y 2+(P.X 3+P.Y 3+(P.X 4+P.Y 4))-(-P.X 5))+(((21/50) : ℚ) : ℝ)/2*(P.arc 2+P.arc 5) ≤ (((371369/1000000) : ℚ) : ℝ) := by
    exact P.short_price 18 3 ear3 true false true rfl
  have box10 : P.X 5 ≤ 1/12 := by linarith only [(P.half_box 5).2.1]
  have box12 : -P.X 6 ≤ 1/12 := by linarith only [(P.half_box 6).1]
  have box16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have box17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have box18 : P.arc 2 ≤ (192169/2500000) := by linarith only [(P.arc_box 2).2]
  have box19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have box20 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have box21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have box22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (14099/31250)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (312523/500000)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (1119/125000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (316999/500000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (316999/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (115637/200000)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (91331/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (167379/250000)))
      (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (10921/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (647673/1000000)))
      (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (183001/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (37531/500000)))
      (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (255423/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (82621/250000)))
      (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (82621/250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (167379/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (17759/500000)))
      (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (82621/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (316999/500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (17759/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q20 (by norm_num : (0 : ℝ) ≤ (82621/250000)))
      (mul_le_mul_of_nonneg_left box10 (by norm_num : (0 : ℝ) ≤ (1/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box12 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (1/6250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (13/40000000)))
      (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (21/20000000)))
      (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (9/10000000))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((736452945658679/750000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (736452945658679/750000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(736452945658679/750000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block007
