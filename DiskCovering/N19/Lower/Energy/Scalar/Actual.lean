module

public import DiskCovering.N19.Lower.Energy.Scalar.Foundation
public import DiskCovering.N19.Lower.Energy.Scalar.B14Actual
public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointPayments

@[expose] public section

/-!
The N19 scalar lower-bound goal: the common foundation and all four
whole-family exclusions, binding every finite staircase check to planar
centers, face witnesses, responsibility angles, and the complete row set.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.Actual

open Classification.Model

theorem scalar : ScalarGoal := by
  refine ⟨DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual, ?_⟩
  intro ρ raw filled hfamily
  rcases hfamily with h14 | h7 | h5 | h6
  · exact DiskCovering.N19.Lower.Energy.Scalar.B14Actual.exclude raw h14.1 h14.2.1 h14.2.2.1 h14.2.2.2
  · exact DiskCovering.N19.Lower.Energy.Scalar.StaircasePointPayments.exclude_b12k7 raw filled h7.1 h7.2.2.1 h7.2.2.2
  · exact DiskCovering.N19.Lower.Energy.Scalar.StaircasePointPayments.exclude_b13k5 raw filled h5.1 h5.2.2.1 h5.2.2.2
  · exact DiskCovering.N19.Lower.Energy.Scalar.StaircasePointPayments.exclude_b12k6 raw filled h6.1 h6.2.2.1 h6.2.2.2

end DiskCovering.N19.Lower.Energy.Scalar.Actual
