module

public import DiskCovering.N23.Lower.Classification.OriginEarBudget

@[expose] public section

namespace DiskCovering.N23.Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- Only selected physical owners need be distinct. Repeated supports in
an unused part of an ear are allowed and receive no second deficit charge. -/
theorem charged_deficit_selected (hz : ShellNeighbors D S)
    (hinj : Function.Injective (chargeOwner D S hz)) :
    (∑ c : Charge D S,((gapCap : ℝ)-D.arc (chargeOwner D S hz c)))≤
      (D.B : ℝ)*(gapCap : ℝ)-1 := by
  have hs : (∑ c : Charge D S,((gapCap : ℝ)-D.arc (chargeOwner D S hz c)))=
      ∑ o ∈ Finset.univ.image (chargeOwner D S hz),((gapCap : ℝ)-D.arc o) := by
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => hinj h
  rw [hs]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (chargeOwner D S hz)))
    (fun o _ _ => sub_nonneg.mpr (D.arc_lt_gapCap o).le)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,D.arc_sum] using hh

end
end DiskCovering.N23.Classification.StrictVoronoiCover.OriginEarStar
