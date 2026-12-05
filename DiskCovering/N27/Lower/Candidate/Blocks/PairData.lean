module

public import DiskCovering.N27.Lower.Candidate.ResponseData
public import DiskCovering.N27.Lower.Candidate.MinorantData

@[expose] public section

namespace DiskCovering.N27.Candidate.ResponseBounds

open _root_.DiskCovering.Interval ResponseData

def CoefficientAt (e : Fin 105) : Prop :=
  CheckSubset (kappaBox (MinorantData.pairs e).left (MinorantData.pairs e).right)
    ⟨(MinorantData.pairs e).kLo,(MinorantData.pairs e).kHi⟩

instance (e : Fin 105) : Decidable (CoefficientAt e) := by unfold CoefficientAt; infer_instance

end DiskCovering.N27.Candidate.ResponseBounds
