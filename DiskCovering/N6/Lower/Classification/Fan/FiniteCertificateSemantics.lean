module

public import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificateBounds

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
open scoped BigOperators Matrix
open DiskCovering.Exact.Interval DiskCovering.N6.Lower.Classification.Fan.FiniteIntervals DiskCovering.N6.Lower.Classification.Fan.FourierData

noncomputable section

theorem finite_matrix_lower_of
    (hgate : ∀ t : Tuple, DiskCovering.Energy.Graph.GramDomination.check (matrix t) (certificate t) = true)
    (t : Tuple) (h : Direction → ℝ) :
    (gamma : ℝ)*(∑ i, h i^2) ≤
      -2*(kappa : ℝ)*(-h 0)*(h 3-h 4)+
        ∑ m : Mode, (lower m t : ℝ)*(∑ i, (freq m i : ℝ)*h i)^2 := by
  have hn := DiskCovering.Energy.Graph.GramDomination.check_sound (matrix t) (certificate t) (hgate t) h
  have hquad := DiskCovering.N6.Lower.Energy.QuarticCosine.coefficientMatrix_quadratic freq lower correction t h
  have hc : DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (correction i j : ℝ)) h =
      -2*(kappa : ℝ)*(-h 0)*(h 3-h 4) := by
    norm_num [DiskCovering.Energy.Graph.GramDomination.quad,correction,ear0,ear4,Fin.sum_univ_succ,Fin.succ]
    ring
  have hd : DiskCovering.Energy.Graph.GramDomination.quad (fun i j =>
      ((if i=j then gamma else 0 : ℚ) : ℝ)) h=(gamma : ℝ)*∑ i, h i^2 := by
    simp [DiskCovering.Energy.Graph.GramDomination.quad,pow_two,Finset.mul_sum,mul_assoc,apply_ite,ite_mul]
  have hm : DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (matrix t i j : ℝ)) h =
      DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (coefficientMatrix t i j : ℝ)) h-
        (gamma : ℝ)*∑ i, h i^2 := by
    simpa [matrix,Rat.cast_sub,hd] using
      DiskCovering.Energy.Graph.GramDomination.quad_sub (fun i j => (coefficientMatrix t i j : ℝ))
        (fun i j => ((if i=j then gamma else 0 : ℚ) : ℝ)) h
  change DiskCovering.Energy.Graph.GramDomination.quad (fun i j => (coefficientMatrix t i j : ℝ)) h = _ at hquad
  rw [hm,hquad,hc] at hn
  linarith

end
end DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
