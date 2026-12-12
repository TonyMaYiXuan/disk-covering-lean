module

public import DiskCovering.N11.Lower.Classification.CensusExitFrontierRuntime
meta import DiskCovering.N11.Lower.Classification.CensusExitFrontierRuntime

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def decodedBuckets92Fast : Array (List (Nat × Nat)) :=
  (Frontier.Frontier11.BucketCodec.decodeTable buckets92).getD #[]

def bucketRowsValid92Fast : Bool :=
  decodedBuckets92Fast.all (fun bucket =>
    bucket.all (fun item =>
      boundCodeCheck 9 2 actualCensus11.rows92 item.1 item.2))

def acceptMaskFast92 : Nat → Bool := fun selected =>
  ((decodedBuckets92Fast[selected % 4093]?).getD []).any fun item =>
    item.1 == selected

theorem bucketRowsValid92Fast_true : bucketRowsValid92Fast = true := by
  native_decide

theorem acceptMaskFast92_sound_pure (selected : Nat)
    (hfast : acceptMaskFast92 selected = true) :
    acceptMask 9 2 actualCensus11.rows92 decodedBuckets92Fast selected = true := by
  unfold acceptMaskFast92 at hfast
  cases hget : decodedBuckets92Fast[selected % 4093]? with
  | none => simp [hget] at hfast
  | some bucket =>
      obtain ⟨hidx, hentry⟩ := Array.getElem?_eq_some_iff.mp hget
      have hvalid := (Array.all_eq_true.mp bucketRowsValid92Fast_true)
        (selected % 4093) hidx
      rw [hget] at hfast
      obtain ⟨item, hmem, hsel⟩ := List.any_eq_true.mp hfast
      have hsel' : item.1 = selected := by
        simpa only [beq_iff_eq] using hsel
      rw [hentry] at hvalid
      have hbound := (List.all_eq_true.mp hvalid) item hmem
      unfold acceptMask
      rw [hget]
      apply List.any_eq_true.mpr
      refine ⟨item, hmem, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      simp [hsel']
      simpa [hsel'] using hbound

end DiskCovering.N11.Lower.Classification.ProofTasks
