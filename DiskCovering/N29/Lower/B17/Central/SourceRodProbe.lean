module

public import DiskCovering.N29.Lower.B17.Central.SourceRodData
meta import DiskCovering.N29.Lower.B17.Central.SourceRodData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods

theorem represented :
    rods (row zeroWord)=unpack zeroEdges ∧ rods (row singleWord)=unpack singleEdges ∧
    zeroEdges.size=151 ∧ singleEdges.size=151 ∧
    (rods (row zeroWord)).card=151 ∧ (rods (row singleWord)).card=151 := by native_decide

end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.SourceRods
