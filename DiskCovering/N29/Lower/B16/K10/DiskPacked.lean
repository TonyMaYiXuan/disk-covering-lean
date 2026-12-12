module

public import DiskCovering.N29.Lower.B16.K10.DiskPackedModel
meta import DiskCovering.N29.Lower.B16.K10.DiskPackedModel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk

open DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Packed

set_option maxHeartbeats 100000
set_option maxRecDepth 4096

attribute [local irreducible] pool two checkPacked search seen spent

private theorem fresh_branch (s : Complex) {f : Face} (h : f ∈ branches s) : f ∉ s := by
  unfold branches at h
  unfold selectBranch at h
  cases head : (forced s).head? with
  | some g =>
    simp only [head] at h
    split at h
    · have same : f = g := List.mem_singleton.mp h
      subst g
      have selected : f ∈ forced s := List.mem_of_mem_head? (head ▸ rfl)
      exact (of_decide_eq_true (List.mem_filter.mp selected).2).1
    · simp at h
  | none =>
    simp only [head] at h
    have belong : f ∈ choices s := by
      generalize he : shortfalls s = es at h
      have keep (l : List Face) (hl : l ⊆ choices s) :
          ∀ es : List Face, minimumBranch l
            (es.map fun e => (choices s).filter (fun t => decide (e ⊆ t))) ⊆ choices s := by
        intro es
        induction es generalizing l with
        | nil => exact hl
        | cons e es ih =>
          simp only [minimumBranch, List.map_cons, List.foldl_cons]
          split
          · exact ih _ List.filter_sublist.subset
          · exact ih _ hl
      exact keep _ (fun _ hi => hi) es h
    have pass := (List.mem_filter.mp belong).2
    exact (of_decide_eq_true pass).1

private theorem checkPacked_eq (s : Complex) (n : ℕ) :
    checkPacked s (Catalog.skeleton s) (seen s) (spent s) n = search s n := by
  induction n generalizing s with
  | zero => simp only [checkPacked, search]
  | succ n ih =>
    simp only [checkPacked, search]
    rw [branchingFast_closed, forcedMasks_eq]
    have forget : ((forced s).map encoded).map Prod.fst = forced s := by
      simp [List.map_map, Function.comp_def, encoded]
    rw [forget, List.all_map]
    unfold fits
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro checked f hf <;> specialize checked f hf <;>
      simpa only [Function.comp_apply, encoded, advance_skeleton, advance_seen, advance_spent s f (fresh_branch s hf), ih] using checked

@[no_expose] def packedSearch (s : Complex) (n : ℕ) : Bool :=
  checkFast poolEnc adjEnc boundaryU64 s [] (usedMask s) s.card (Catalog.skeleton s).card (seenU64 s) (spentU64 s) n

private theorem enc_specs_packed :
    poolEnc.toList.map (fun ef => (ef.face, ef.bits.toNat)) = poolShapes ∧
    (∀ i : EdgeIndex, (adjEnc.get i).toList.map (fun ef => (ef.face, ef.bits.toNat)) = adjacent.get i) ∧
    (∀ i : EdgeIndex, ∀ ef ∈ (adjEnc.get i).toList, ef ∈ poolEnc.toList) ∧
    (∀ i : EdgeIndex, (adjEnc.get i).size ≤ 151) ∧
    boundaryU64.toNat = boundaryBits := by native_decide

@[csimp] theorem search_eq_packed : search = packedSearch := by
  funext s n
  unfold packedSearch
  have hfast := checkFast_eq_checkPacked poolEnc adjEnc boundaryU64
    enc_specs_packed.1 (fun _ h => h) enc_specs_packed.2.1 enc_specs_packed.2.2.1
    enc_specs_packed.2.2.2.1 enc_specs_packed.2.2.2.2 s [] n
  dsimp only [List.foldl_nil] at hfast
  exact (checkPacked_eq s n).symm.trans hfast.symm

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
