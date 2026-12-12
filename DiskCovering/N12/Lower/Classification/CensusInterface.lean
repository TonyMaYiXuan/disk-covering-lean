module

public import DiskCovering.N12.Lower.Classification.OrbitCheck
public import DiskCovering.N12.Lower.Energy.FamilyTable
public import DiskCovering.N12.Root.Radius

@[expose] public section

/-!
# Stable twelve-disk interface

The radius, actual table identities and legal finite object are imported
from their unique providers.  This interface adds no alternative radius,
surrogate cover, symmetry assumption or certificate-validity premise.

The geometric construction is `Classification.ActualCoverData`; its real
coordinates and witnesses are transported by `Classification.Realization`.
The exhaustive table-membership statement below is consumed by
`Classification/TableRealization` to transport actual competitors into
their original table representatives.
-/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Energy.Metric DiskCovering.N12.Lower.Energy.Inputs.Metric

def CensusGoal : Prop :=
  ∀ (f : Family) (fs : List Face), LegalDisk f.boundary f.interior fs →
    ∃ (k : ℕ) (e : CatalogEntry), (familyTable f)[k]? = some e ∧
      stateCode f.boundary f.interior fs ∈ orbitCodes f.boundary f.interior e.faces


end DiskCovering.N12.Lower.Classification
