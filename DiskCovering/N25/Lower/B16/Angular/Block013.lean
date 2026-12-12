module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular.Block013

theorem actual_check : (fun q : ℚ => decide (q<1)) ((1221658815451/1250000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

/-- The certificate is valid whenever these original ears and this actual support
mask occur, independently of all other interior or peripheral faces. -/
theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 4] (some 3)) : False := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear4 : P.Ear 4 := domain.1 4 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 3 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q1 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  have q2 : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 false
  have q3 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  have q4 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  have q5 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  have q6 : P.Y 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 false
  have q7 : (P.X 2+P.Y 2+(P.X 3+P.Y 3))+((0 : ℚ) : ℝ)*P.arc 3 ≤ (((108193/500000) : ℚ) : ℝ) := by
    exact P.dual_price 32 3 marked true rfl
  rw [sameArc] at q7
  have q8 : (P.Y 2+P.X 3)+((0 : ℚ) : ℝ)*P.arc 3 ≤ (((50889/500000) : ℚ) : ℝ) := by
    exact P.dual_price 24 3 marked false rfl
  rw [sameArc] at q8
  have q9 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((13/20) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((74857/200000) : ℚ) : ℝ) := by
    exact P.short_price 19 0 ear0 true false true rfl
  have q10 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((16/5) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 0 ear0 false true false rfl
  have q11 : (P.Y 3+(P.X 4+P.Y 4+(P.X 5+P.Y 5))-(-P.X 6))+(((13/20) : ℚ) : ℝ)/2*(P.arc 3+P.arc 6) ≤ (((74857/200000) : ℚ) : ℝ) := by
    exact P.short_price 19 4 ear4 true false true rfl
  rw [sameArc] at q11
  have q12 : (P.X 4+P.Y 4+(P.X 5+P.Y 5))+(((16/5) : ℚ) : ℝ)/2*(P.arc 4+P.arc 5) ≤ (((53729/125000) : ℚ) : ℝ) := by
    exact P.short_price 15 4 ear4 false true false rfl
  have box16 : -P.arc 0 ≤ 0 := by linarith only [(P.arc_box 0).1]
  have box17 : -P.arc 1 ≤ 0 := by linarith only [(P.arc_box 1).1]
  have box18 : -P.arc 2 ≤ 0 := by linarith only [(P.arc_box 2).1]
  have box19 : -P.arc 4 ≤ 0 := by linarith only [(P.arc_box 4).1]
  have box20 : -P.arc 5 ≤ 0 := by linarith only [(P.arc_box 5).1]
  have box21 : -P.arc 6 ≤ 0 := by linarith only [(P.arc_box 6).1]
  have box22 : -P.arc 7 ≤ 0 := by linarith only [(P.arc_box 7).1]
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (231111/500000)))
      (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ (288889/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ (89899/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (160101/250000)))
      (mul_le_mul_of_nonneg_left q4 (by norm_num : (0 : ℝ) ≤ (70707/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (929293/1000000)))
      (mul_le_mul_of_nonneg_left q6 (by norm_num : (0 : ℝ) ≤ (288889/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (288889/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q8 (by norm_num : (0 : ℝ) ≤ (711111/1000000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (711111/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q10 (by norm_num : (0 : ℝ) ≤ (288889/1000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (711111/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q12 (by norm_num : (0 : ℝ) ≤ (288889/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left box16 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left box17 (by norm_num : (0 : ℝ) ≤ (1/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left box18 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left box19 (by norm_num : (0 : ℝ) ≤ (1/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left box20 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left box21 (by norm_num : (0 : ℝ) ≤ (41/200000000)))
      (mul_le_mul_of_nonneg_left box22 (by norm_num : (0 : ℝ) ≤ (41/200000000))))))))
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have strict : (((1221658815451/1250000000000) : ℚ) : ℝ) < 1 := by
    exact_mod_cast (of_decide_eq_true actual_check : (1221658815451/1250000000000) < (1 : ℚ))
  push_cast at total strict
  have ub : (1 : ℝ)≤(1221658815451/1250000000000) := by linarith only [total,hw]
  exact (not_lt_of_ge ub) strict

end DiskCovering.N25.Lower.B16.Angular.Block013
