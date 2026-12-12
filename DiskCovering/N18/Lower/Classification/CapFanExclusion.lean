module

public import DiskCovering.N18.Lower.Classification.CaseCover
public import DiskCovering.N18.Lower.Residual.CensusRealization

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (radius)

open DiskCovering.N18.Lower.Classification.Census

noncomputable section

/-- End-to-end exclusion, after the actual geometric cap/fan extraction.
The entire actual forest, including the candidate tree, is consumed. -/
theorem actual_cap_fan_impossible {P : StrictInput radius} {L : RawInnerLabeling P}
    (A : RawCapFanLabeling P L) (hkernel : (⟨L.branch,L.core P⟩ : Kernel)∈kernels) : False :=
  Residual.Forest.CensusDomain.model_impossible P.below (A.model_admissible hkernel)
    (A.modelRealization hkernel)


end
end DiskCovering.N18.Lower.Classification.ActualDisk
