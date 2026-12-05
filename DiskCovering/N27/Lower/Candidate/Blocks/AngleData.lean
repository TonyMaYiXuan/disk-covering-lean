module

public import DiskCovering.N27.Lower.Candidate.MinorantData

@[expose] public section

namespace DiskCovering.N27.Candidate.MinorantData

open scoped BigOperators

def TrigAt (p : FullAngle.PairBounds) : Prop :=
  RationalTrig.checkCosRadian ((p.alphaLo+p.alphaHi)/2)
    (p.cosLo+(p.alphaHi-p.alphaLo)/2) (p.cosHi-(p.alphaHi-p.alphaLo)/2) = true ∧
  RationalTrig.checkSinRadian ((p.alphaLo+p.alphaHi)/2)
    (p.sinLo+(p.alphaHi-p.alphaLo)/2) (p.sinHi-(p.alphaHi-p.alphaLo)/2) = true

instance (p : FullAngle.PairBounds) : Decidable (TrigAt p) := by unfold TrigAt; infer_instance

def GramAt (i j : Fin 14) : Prop := FullAngle.shiftedMatrix pairs i j =
  ∑ k, gram.pivot k * gram.factor k i * gram.factor k j

instance (i j : Fin 14) : Decidable (GramAt i j) := by unfold GramAt; infer_instance

end DiskCovering.N27.Candidate.MinorantData
