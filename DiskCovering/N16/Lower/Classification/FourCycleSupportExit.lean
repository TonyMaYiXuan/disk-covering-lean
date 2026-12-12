module

public import DiskCovering.N16.Lower.Classification.SmallCycle
public import DiskCovering.N16.Lower.Classification.SmallCycleWinding

@[expose] public section

/-! A real four-cycle of nonzero winding has four distinct support owners.
The repeated-support bound itself is independent of the boundary count. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- The four principal increments are an integral number of turns. -/
theorem fourCycle_coe_sum_zero (s : SmallCycleInput 4) :
    ((∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i)) : ℝ) : Real.Angle) = 0 := by
  have hstep (i : Fin 4) :
      (signedIncrement (s.point i) (s.point (next i)) : Real.Angle) =
        (Complex.arg (pointComplex (s.point (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (s.point i)) : Real.Angle) := by
    unfold signedIncrement
    exact Complex.arg_div_coe_angle (pointComplex_ne_zero (s.point_nonzero (next i)))
      (pointComplex_ne_zero (s.point_nonzero i))
  have hsum :
      ((∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i)) : ℝ) : Real.Angle) =
        ∑ i : Fin 4, ((Complex.arg (pointComplex (s.point (next i))) : Real.Angle) -
          (Complex.arg (pointComplex (s.point i)) : Real.Angle)) := by
    change Real.Angle.coeHom (∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hstep i
  rw [hsum]
  simp [Fin.sum_univ_succ, next]
  abel

/-- Repeated actual supports force zero winding even for B=12. -/
theorem fourCycle_support_injective (s : SmallCycleInput 4)
    (hwind : (∑ i : Fin 4, signedIncrement (s.point i) (s.point (next i))) ≠ 0) :
    Function.Injective s.support := by
  by_contra hrep
  apply hwind
  exact angle_zero_of_abs_lt_two_pi (fourCycle_coe_sum_zero s)
    (fourCycle_of_repeated_support s hrep)

end
end DiskCovering.N16.Lower.Classification
