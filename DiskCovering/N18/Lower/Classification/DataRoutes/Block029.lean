module

public import DiskCovering.N18.Lower.Classification.CensusTypes
meta import DiskCovering.N18.Lower.Classification.CensusTypes

@[expose] public section

namespace DiskCovering.N18.Classification.Census
set_option maxRecDepth 1000000

def routes29Payload : CompactData.Payload := ⟨87, "2 1w4 i 0 1 2 3 4 5 6 7 8 9 a b c d e f g h l @j,i i j k 0 1w2 @17,16"⟩

def routes29Decoded := decodeRoutes routes29Payload

def routes29 : Array CensusRoute := routes29Decoded.getD #[]

theorem routes29_valid :
    (routes29Decoded.isSome && (routes29.size == 2)) = true := by native_decide

end DiskCovering.N18.Classification.Census
