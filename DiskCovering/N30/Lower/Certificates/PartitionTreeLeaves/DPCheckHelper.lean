module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Certificates.PartitionTree
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public meta import DiskCovering.Exact.Certificate.CompactStream
public meta import DiskCovering.N30.Lower.NativeKernel
public meta import DiskCovering.N30.Lower.Certificates.PartitionTree
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00

/-! Shared threaded `K2Memo` shard checker for `PartitionTreeLeaves.DPPart00..07`. -/

namespace DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPCheckHelper

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Memo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (decodeSkelBankS3 checkK3Schema3BundleWithMemo)

@[expose] public section

def dpPart00Pairs : List (Nat × Nat) := [(0, 34), (1, 41), (2, 51)]
def dpPart01Pairs : List (Nat × Nat) := [(0, 2), (1, 7), (2, 23), (3, 38), (4, 48), (5, 54), (6, 62)]
def dpPart02Pairs : List (Nat × Nat) := [(0, 8), (1, 13), (2, 17), (3, 28), (4, 47), (5, 49), (6, 52), (7, 53)]
def dpPart03Pairs : List (Nat × Nat) := [(0, 12), (1, 14), (2, 15), (3, 21), (4, 22), (5, 25), (6, 33), (7, 50), (8, 57)]
def dpPart04Pairs : List (Nat × Nat) := [(0, 3), (1, 16), (2, 24), (3, 29), (4, 32), (5, 55), (6, 58), (7, 60), (8, 63)]
def dpPart05Pairs : List (Nat × Nat) := [(0, 6), (1, 18), (2, 19), (3, 37), (4, 39), (5, 42), (6, 44), (7, 56), (8, 59)]
def dpPart06Pairs : List (Nat × Nat) := [(0, 0), (1, 1), (2, 4), (3, 10), (4, 20), (5, 26), (6, 31), (7, 40), (8, 45)]
def dpPart07Pairs : List (Nat × Nat) := [(0, 5), (1, 9), (2, 11), (3, 27), (4, 30), (5, 35), (6, 36), (7, 43), (8, 46), (9, 61)]

/-- Check all `(localIdx, ptreeIdx)` bundles in one `DPPart` shard against shared
`SkelBank00` with a threaded `VoronoiK2.K2Memo`. -/
def checkDPShardThreaded (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    (pairs.foldlM (fun (memo : K2Memo) (jp : Nat × Nat) =>
      match dpPayloads[jp.1]?.bind (fun p : Payload => p.decode),
            PartitionTree.ptreePayloads[jp.2]?.bind (fun p : Payload => p.decode) with
      | some dp, some pt =>
        match checkK3Schema3BundleWithMemo dp pt sb memo with
        | some (_, _, m') => some m'
        | none => none
      | _, _ => none) (K2Memo.empty 4096 2048)).isSome

end

end DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPCheckHelper
