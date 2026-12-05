module

public import DiskCovering.N27.Lower.Candidate.Blocks.AngleFacts

@[expose] public section

namespace DiskCovering.N27.Candidate.MinorantData
open scoped BigOperators

theorem encloses_of_alpha_kappa (e : Fin 105) {k a : ℝ}
    (ha : (pairs e).alphaLo ≤ a ∧ a ≤ (pairs e).alphaHi)
    (hk : (pairs e).kLo ≤ k ∧ k ≤ (pairs e).kHi) :
    (pairs e).Encloses k a :=
  FullAngle.encloses_of_checkTrig pairs actual_trig_check e ha hk

theorem matrix_lower (v : Fin 15 → ℝ) (hzero : v 0 = 0) :
    (1/100000 : ℝ) * ∑ i : Fin 14, (v i.succ)^2 ≤
      ∑ e, (pairs e).coefficient *
        (v (pairs e).right - v (pairs e).left)^2 :=
  FullAngle.matrix_lower_of_check pairs gram actual_check v hzero

end DiskCovering.N27.Candidate.MinorantData
