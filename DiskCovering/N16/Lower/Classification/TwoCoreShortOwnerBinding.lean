module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortRing
public import DiskCovering.N16.Lower.Classification.TwoCoreShortSupport

@[expose] public section

/-! The short angular ring and the closed real edge walk name the same
boundary owners, including across the original index seam. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

theorem twoCoreShortOwner_eq_after (ρ : ℝ) (s : TwoCoreInput ρ)
    (start : Fin s.B) (d : ℕ) (hd : d < s.B) (j : Fin (d+1)) :
    twoCoreShortOwners ρ s start d hd j = twoCoreOwnerAfter ρ s start j.val := by
  apply Fin.ext
  change cyclicTurnIndex s.B start.val j.val false =
    ((finRotate s.B)^[j.val] start).val
  rw [finRotate_iterate_val,cyclicTurnIndex_forward_mod s.B start.val j.val start.isLt (by omega)]

end DiskCovering.N16.Lower.Classification
