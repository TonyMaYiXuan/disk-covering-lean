module

public import DiskCovering.N29.Root.Input

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenJoint
/-- Nine-shell joint table for source key 111112333. Label arithmetic is replayed in Lean. -/
def steps : Vector Nat 9 := #v[1,1,1,1,1,2,3,3,3]
def weights : Vector Int 107 := #v[254,208,203,191,197,196,193,200,203,231,131,116,121,166,128,76,80,78,72,130,122,65,70,71,66,126,139,78,81,88,78,122,40,50,22,59,62,17,57,58,16,60,58,17,52,43,21,116,47,104,33,33,22,69,47,80,36,34,46,37,35,43,38,37,47,32,33,45,39,43,53,34,34,37,31,33,38,57,150,156,49,28,39,36,21,34,34,20,35,38,26,46,56,88,125,216,144,276,325,162,333,325,165,302,157,116,60]
def anchorPrice : Vector Int 16 := #v[-51,-30,-27,-29,-42,-28,-40,-34,-26,-38,-37,-26,-37,-38,-25,-29]
def areaPrice : Vector Int 3 := #v[1,1,6]
def denominator : Nat := 100
end DiskCovering.N29.Lower.B16.Classification.SixteenJoint
