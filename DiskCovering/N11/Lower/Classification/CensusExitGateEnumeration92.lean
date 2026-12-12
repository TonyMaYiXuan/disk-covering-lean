module

public import DiskCovering.N11.Lower.Classification.CensusExitGateEnumeration92Fast
meta import DiskCovering.N11.Lower.Classification.CensusExitGateEnumeration92Fast
public import DiskCovering.N11.Lower.Classification.CensusExitSearchFastBridge
meta import DiskCovering.N11.Lower.Classification.CensusExitSearchFastBridge

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The runtime index is computed natively; elaboration must keep it symbolic.
attribute [local irreducible] censusBuckets

private theorem enumerationCheck_of_decoded (B I fuel : Nat)
    (rows : Array CensusState11) (encoded : Array String)
    (decoded : Array (List (Nat × Nat)))
    (hdecode : Frontier.Frontier11.BucketCodec.decodeTable encoded = some decoded)
    (hsearch : searchFuel (acceptMask B I rows decoded) fuel (initialState B) = true) :
    enumerationCheck B I fuel rows encoded = true := by
  unfold enumerationCheck
  rw [hdecode]
  exact hsearch

theorem decodeTable92_some :
    Frontier.Frontier11.BucketCodec.decodeTable buckets92 = some decodedBuckets92 := by
  native_decide

theorem enumeration92Check11_true : enumeration92Check = true := by
  exact enumerationCheck_of_decoded 9 2 11 actualCensus11.rows92 buckets92
    decodedBuckets92 decodeTable92_some (search92_original_of_fast enumeration92Fast_true)
end DiskCovering.N11.Lower.Classification.ProofTasks
