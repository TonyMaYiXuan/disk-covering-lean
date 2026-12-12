module

public import DiskCovering.N11.Lower.Classification.Frontier.BucketTable

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.Frontier.Frontier11
open DiskCovering.N11.Lower.Classification.Frontier.Frontier11.BucketCodec DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

def buckets92 : Array String := censusBuckets 9 2 actualCensus11.rows92

def buckets92DecodeCheck : Bool :=
  buckets92.all (fun encoded => (decodeBucket encoded).isSome)

def buckets92Bucket (encoded : String) : List (Nat × Nat) :=
  (decodeBucket encoded).getD []

end DiskCovering.N11.Lower.Classification.Frontier.Frontier11
