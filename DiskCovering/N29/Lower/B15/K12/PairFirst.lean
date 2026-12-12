module

public import DiskCovering.N29.Lower.B15.K12.PairGraph
meta import DiskCovering.N29.Lower.B15.K12.PairGraph

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair

/-- One permitted four-chord row on the twelve cyclic labelled positions. -/
def specimen : Chords:={{0,2},{2,5},{6,9},{9,11}}
theorem specimen_check : row specimen=true:=by native_decide
theorem specimen_in_domain : specimen⊆shortEdges ∧ specimen.card=4:=by decide +kernel

end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
