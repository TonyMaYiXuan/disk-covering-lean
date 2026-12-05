module

public import DiskCovering.N11.Lower.Classification.Frontier.BucketTable

@[expose] public section

namespace DiskCovering.N11.Frontier11
open BucketCodec DiskCovering.N11.Classification

def buckets92 : Array String := censusBuckets 9 2 actualCensus11.rows92

def buckets92DecodeCheck : Bool :=
  buckets92.all (fun encoded => (decodeBucket encoded).isSome)

def buckets92Bucket (encoded : String) : List (Nat × Nat) :=
  (decodeBucket encoded).getD []

end DiskCovering.N11.Frontier11
