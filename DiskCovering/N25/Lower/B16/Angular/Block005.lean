module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block005

theorem actual_check : (fun q : ℚ => decide (q<1)) ((9856441182773/10000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 2, 6] none) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear2 : P.Ear 2 := domain.1 2 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  have q2 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  have q3 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  have q4 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  have q5 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  have q6 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  have q7 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  have q8 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  have q9 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  have q10 : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 false
  have q11 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  have q12 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  have q13 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  have q14 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  have q15 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  have q16 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  have q17 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  have q18 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  have q19 : (P.Y 1+(P.X 2+P.Y 2+(P.X 3+P.Y 3))-(-P.X 4))+(((3/2) : ℚ) : ℝ)/2*(P.arc 1+P.arc 4) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 2 ear2 true false true rfl
  have box16 : P.arc 0 ≤ (192169/2500000) := by linarith only [(P.arc_box 0).2]
  have box17 : P.arc 1 ≤ (192169/2500000) := by linarith only [(P.arc_box 1).2]
  have box18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have box19 : -P.arc 3 ≤ 0 := by linarith only [(P.arc_box 3).1]
  have box20 : P.arc 4 ≤ (192169/2500000) := by linarith only [(P.arc_box 4).2]
  have box21 : P.arc 5 ≤ (192169/2500000) := by linarith only [(P.arc_box 5).2]
  have box22 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have box23 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (116747/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (5533/12500)))
      (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (147721/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (5533/12500)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (147721/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (30723/250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (286747/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (30723/250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q14 (by norm_num : (0 : ℝ) ≤ (286747/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q15 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))
      (mul_le_mul_of_nonneg_left q16 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (409639/1000000)))
      (mul_le_mul_of_nonneg_left q18 (by norm_num : (0 : ℝ) ≤ (590361/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (590361/1000000)))
      (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (21/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (21/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (23/40000000)))
      (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (7/20000000)))
      (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (7/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (1/2000000)))
      (mul_le_mul_of_nonneg_left box23 (by norm_num : (0 : ℝ) ≤ (23/40000000))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((9856441182773/10000000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (9856441182773/10000000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(9856441182773/10000000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block005
