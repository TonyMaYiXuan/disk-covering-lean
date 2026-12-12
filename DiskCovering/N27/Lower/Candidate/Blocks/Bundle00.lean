module

public import DiskCovering.N27.Lower.Candidate.Bundle00
public import DiskCovering.N27.Lower.Candidate.Blocks.IncidenceAll

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.MinorantData
open DiskCovering.N27.Lower.Candidate.MinorantData (factor gram pairs pivot)

open scoped BigOperators

def TrigAt (p : DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) : Prop :=
  Exact.Interval.RationalTrig.checkCosRadian ((p.alphaLo+p.alphaHi)/2)
    (p.cosLo+(p.alphaHi-p.alphaLo)/2) (p.cosHi-(p.alphaHi-p.alphaLo)/2) = true ∧
  Exact.Interval.RationalTrig.checkSinRadian ((p.alphaLo+p.alphaHi)/2)
    (p.sinLo+(p.alphaHi-p.alphaLo)/2) (p.sinHi-(p.alphaHi-p.alphaLo)/2) = true

instance (p : DiskCovering.N27.Lower.Candidate.FullAngle.PairBounds) : Decidable (TrigAt p) := by unfold TrigAt; infer_instance

def GramAt (i j : Fin 14) : Prop := DiskCovering.N27.Lower.Candidate.FullAngle.shiftedMatrix pairs i j =
  ∑ k, gram.pivot k * gram.factor k i * gram.factor k j

instance (i j : Fin 14) : Decidable (GramAt i j) := by unfold GramAt; infer_instance

end DiskCovering.N27.Lower.Candidate.Blocks.MinorantData
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end
