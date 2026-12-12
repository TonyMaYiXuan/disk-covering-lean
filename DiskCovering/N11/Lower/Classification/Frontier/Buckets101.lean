module

public import DiskCovering.N11.Lower.Classification.Frontier.BucketTable

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.Frontier.Frontier11
open DiskCovering.N11.Lower.Classification.Frontier.Frontier11.BucketCodec DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

def buckets101 : Array String := censusBuckets 10 1 actualCensus11.rows101

def buckets101DecodeCheck : Bool :=
  buckets101.all (fun encoded => (decodeBucket encoded).isSome)

def buckets101Bucket (encoded : String) : List (Nat × Nat) :=
  (decodeBucket encoded).getD []

end DiskCovering.N11.Lower.Classification.Frontier.Frontier11
