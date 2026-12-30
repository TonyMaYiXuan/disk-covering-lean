module

public import DiskCovering.N30.Lower.Certificates.PartitionTree
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPCheckHelper
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart00
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart01
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart02
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart03
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart04
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart05
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart06
public import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart07
public import DiskCovering.N30.Lower.Certificates.GlobalOracle
public import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
public import DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
public meta import DiskCovering.N30.Lower.Certificates.PartitionTree
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.SkelBank00
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.PhysPart00
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPCheckHelper
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart00
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart01
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart02
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart03
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart04
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart05
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart06
public meta import DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves.DPPart07
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracle
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracleShared
public meta import DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves

/-!
Isolated `native_decide` guard bank for `PartitionTreeLeaves` (`SkelBank00`,
`PhysPart00`, `DPPart00..DPPart07`) and `GlobalOracleShared`:
- `SkelBank00`: `2,054/2,054` unique `(K, d, c_SS, sid)` skeletons.
- `PhysPart00`: `7/7` active `LEAF_MODE_PHYS` leaves using
  `Bridges.NativePartitionTreeLeaves.physLeafTolDefault7` (`l0` at index `4` uses
  `tol = 184467440737095`; indices `0,1,2,3,5,6` use `1000000000000000`).
- `DPPart00..DPPart07`: `8` shards, `64/64` bundles, `1,039/1,039` active
  `LEAF_MODE_DP` leaves verified via `checkK3Schema3BundleWithMemo` with
  threaded `K2Memo` and shared `SkelBank00`.
- `GlobalOracleShared`: `2/2` shared Hermitian K5 obstructions, concatenated
  with `GlobalOracle.hermitianPayloads` into `globalOracleAllHermitianPayloads`
  (`17 + 1 = 18` payloads covering `20 + 2` K5 obstructions).

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 decodeSkelBankS3 checkK3Schema3BundleWithMemo)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK5 (checkHermitianBundleFromArray)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring (checkPhysLeafOnlineSumPayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkNativeHermitianPayload checkNativeSchurPayload)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound nkK2Memo_empty_sound checkK3Schema3BundleWithMemo_sound
   physLeafTolDefault7 extract_physPart00_default7)

@[expose] public section

/-! ## Section 1: `SkelBank00` (`2,054/2,054` Skeletons) -/

/-- Decodes `SkelBank00.skel_bank_2054` and verifies exact skeleton count `2,054`. -/
def checkSkelBank00 : Bool :=
  match SkelBank00.skel_bank_2054.decode with
  | some arr =>
    match decodeSkelBankS3 arr with
    | some sb => sb.size == 2054
    | none => false
  | none => false

theorem skelBank00_checked : checkSkelBank00 = true := by
  native_decide

theorem skelBank00_exists :
    ∃ (skelData : Array Int) (sb : K2Map (Array Int) SkelS3),
      SkelBank00.skel_bank_2054.decode = some skelData ∧
      decodeSkelBankS3 skelData = some sb ∧
      sb.size = 2054 := by
  have h := skelBank00_checked
  unfold checkSkelBank00 at h
  cases hDec : SkelBank00.skel_bank_2054.decode with
  | none => rw [hDec] at h; cases h
  | some arr =>
    rw [hDec] at h; dsimp only at h
    cases hSb : decodeSkelBankS3 arr with
    | none => rw [hSb] at h; cases h
    | some sb =>
      rw [hSb] at h; dsimp only at h
      exact ⟨arr, sb, rfl, hSb, beq_iff_eq.mp h⟩

/-! ## Section 2: `GlobalOracleShared` (`2/2` Shared K5 Entries) -/

theorem globalOracleShared_checked : GlobalOracleShared.checkShard = true := by
  native_decide

/-- Verifies that `GlobalOracleShared.d4_obstructions20_n30_shared_herm` holds `2` entries. -/
def checkGlobalOracleSharedCount : Bool :=
  match GlobalOracleShared.d4_obstructions20_n30_shared_herm.decode with
  | some arr =>
    checkHermitianBundleFromArray DiskCovering.Energy.Schur.HermitianSchurNative.checkTerms arr ==
      some 2
  | none => false

theorem globalOracleShared_count_ok : checkGlobalOracleSharedCount = true := by
  native_decide

theorem globalOracleShared_herm_all_ok :
    GlobalOracleShared.hermitianPayloads.all checkNativeHermitianPayload = true :=
  globalOracleShared_checked

/-- Combined Hermitian payload array: `GlobalOracle` (`17`) + `GlobalOracleShared` (`1`, `2` certs). -/
def globalOracleAllHermitianPayloads : Array Payload :=
  GlobalOracle.hermitianPayloads ++ GlobalOracleShared.hermitianPayloads

theorem globalOracleAllHermitianPayloads_size :
    globalOracleAllHermitianPayloads.size = 18 := by
  rfl

theorem globalOracleAll_shard_native_ok :
    (globalOracleAllHermitianPayloads.all checkNativeHermitianPayload &&
     GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
     GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true := by
  have hGO : (GlobalOracle.hermitianPayloads.all checkNativeHermitianPayload &&
      GlobalOracle.schurPayloads.all checkNativeSchurPayload &&
      GlobalOracle.oracleCachePayloads.all GlobalOracle.checkOracleCachePayload) = true :=
    GlobalOracle.checked
  simp only [Bool.and_eq_true] at hGO
  unfold globalOracleAllHermitianPayloads
  rw [Array.all_append]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hGO.1.1, globalOracleShared_herm_all_ok⟩, hGO.1.2⟩, hGO.2⟩

/-! ## Section 3: `PhysPart00` (`7/7` Active `LEAF_MODE_PHYS` Leaves) -/

/-- Exact online-K2 check for all `7/7` `PhysPart00` leaves using `physLeafTolDefault7`
(`l0` at index `4` uses `184467440737095`; other `6` use `1000000000000000`). -/
def checkPhysPart00 : Bool :=
  (List.range 7).all fun j =>
    match PhysPart00.payloads[j]? with
    | some p =>
      checkPhysLeafOnlineSumPayload p (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2
    | none => false

theorem physPart00_size : PhysPart00.payloads.size = 7 := by
  rfl

theorem physPart00_checked : checkPhysPart00 = true := by
  native_decide

/-- non-unfolding per-index extractor matching `Bridges.NativePartitionTreeLeaves.physLeaf7_hActive_of_physPart00`. -/
theorem physPart00_default7_all :
    ∀ j : Nat, (hj : j < 7) →
      checkPhysLeafOnlineSumPayload (PhysPart00.payloads[j]'(by rw [physPart00_size]; omega))
        (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2 = true := by
  have hAll : ((List.range 7).all fun j =>
      checkPhysLeafOnlineSumPayload (PhysPart00.payloads.getD j { size := 0, encoded := "" })
        (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2) = true := by
    refine List.all_eq_true.mpr fun j hj => ?_
    have hj7 : j < 7 := List.mem_range.mp hj
    have hjSz : j < PhysPart00.payloads.size := by rw [physPart00_size]; exact hj7
    have hAt := List.all_eq_true.mp physPart00_checked j hj
    rw [Array.getElem?_eq_getElem hjSz] at hAt
    simp only [Array.getD, hjSz, ↓reduceDIte]
    exact hAt
  intro j hj
  have hAt := List.all_eq_true.mp hAll j (List.mem_range.mpr hj)
  have hjSz : j < PhysPart00.payloads.size := by rw [physPart00_size]; exact hj
  simpa [Array.getD, hjSz] using hAt

/-! ## Section 4: `DPPart00..DPPart07` (`8` Shards, `64/64` Bundles, `1,039/1,039` DP Leaves) -/

/-- Exact `(localIdx, ptreeIdx)` bijection between `DPPart00..07` and `PartitionTree.ptreePayloads`. -/
abbrev dpPart00Pairs : List (Nat × Nat) := DPCheckHelper.dpPart00Pairs
abbrev dpPart01Pairs : List (Nat × Nat) := DPCheckHelper.dpPart01Pairs
abbrev dpPart02Pairs : List (Nat × Nat) := DPCheckHelper.dpPart02Pairs
abbrev dpPart03Pairs : List (Nat × Nat) := DPCheckHelper.dpPart03Pairs
abbrev dpPart04Pairs : List (Nat × Nat) := DPCheckHelper.dpPart04Pairs
abbrev dpPart05Pairs : List (Nat × Nat) := DPCheckHelper.dpPart05Pairs
abbrev dpPart06Pairs : List (Nat × Nat) := DPCheckHelper.dpPart06Pairs
abbrev dpPart07Pairs : List (Nat × Nat) := DPCheckHelper.dpPart07Pairs

def dpPartAllPairs : List (Nat × Nat) :=
  dpPart00Pairs ++ dpPart01Pairs ++ dpPart02Pairs ++ dpPart03Pairs ++
  dpPart04Pairs ++ dpPart05Pairs ++ dpPart06Pairs ++ dpPart07Pairs

def checkDPPartAll64Bijection : Bool :=
  (dpPart00Pairs.all fun jp => decide (jp.1 < DPPart00.payloads.size ∧ jp.2 < 64)) &&
  (dpPart01Pairs.all fun jp => decide (jp.1 < DPPart01.payloads.size ∧ jp.2 < 64)) &&
  (dpPart02Pairs.all fun jp => decide (jp.1 < DPPart02.payloads.size ∧ jp.2 < 64)) &&
  (dpPart03Pairs.all fun jp => decide (jp.1 < DPPart03.payloads.size ∧ jp.2 < 64)) &&
  (dpPart04Pairs.all fun jp => decide (jp.1 < DPPart04.payloads.size ∧ jp.2 < 64)) &&
  (dpPart05Pairs.all fun jp => decide (jp.1 < DPPart05.payloads.size ∧ jp.2 < 64)) &&
  (dpPart06Pairs.all fun jp => decide (jp.1 < DPPart06.payloads.size ∧ jp.2 < 64)) &&
  (dpPart07Pairs.all fun jp => decide (jp.1 < DPPart07.payloads.size ∧ jp.2 < 64)) &&
  (dpPartAllPairs.length == 64) &&
  ((List.range 64).all fun pi => (dpPartAllPairs.map Prod.snd).contains pi)

theorem dpPartAll64Bijection_ok : checkDPPartAll64Bijection = true := by
  decide +kernel

/-- Check all `(localIdx, ptreeIdx)` bundles in one `DPPart` shard against shared
`SkelBank00` with a threaded `VoronoiK2.K2Memo`. -/
abbrev checkDPShardThreaded (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) : Bool :=
  DPCheckHelper.checkDPShardThreaded dpPayloads pairs

theorem dpPart00_checked : checkDPShardThreaded DPPart00.payloads dpPart00Pairs = true :=
  DPPart00.checked
theorem dpPart01_checked : checkDPShardThreaded DPPart01.payloads dpPart01Pairs = true :=
  DPPart01.checked
theorem dpPart02_checked : checkDPShardThreaded DPPart02.payloads dpPart02Pairs = true :=
  DPPart02.checked
theorem dpPart03_checked : checkDPShardThreaded DPPart03.payloads dpPart03Pairs = true :=
  DPPart03.checked
theorem dpPart04_checked : checkDPShardThreaded DPPart04.payloads dpPart04Pairs = true :=
  DPPart04.checked
theorem dpPart05_checked : checkDPShardThreaded DPPart05.payloads dpPart05Pairs = true :=
  DPPart05.checked
theorem dpPart06_checked : checkDPShardThreaded DPPart06.payloads dpPart06Pairs = true :=
  DPPart06.checked
theorem dpPart07_checked : checkDPShardThreaded DPPart07.payloads dpPart07Pairs = true :=
  DPPart07.checked

private theorem foldlM_dp_extract (hK2 : VoronoiK2OnlineUbSound)
    (dpPayloads : Array Payload) (sb : K2Map (Array Int) SkelS3) :
    ∀ (L : List (Nat × Nat)) (m0 mFin : K2Memo),
      NKK2MemoSound 218039432 1000000000 m0 →
      L.foldlM (fun (memo : K2Memo) (jp : Nat × Nat) =>
        match dpPayloads[jp.1]?.bind (fun p : Payload => p.decode),
              PartitionTree.ptreePayloads[jp.2]?.bind (fun p : Payload => p.decode) with
        | some dp, some pt =>
          match checkK3Schema3BundleWithMemo dp pt sb memo with
          | some (_, _, m') => some m'
          | none => none
        | _, _ => none) m0 = some mFin →
      ∀ jp ∈ L,
        ∃ (dp pt : Array Int) (pi nChk : Nat) (mIn mOut : K2Memo),
          dpPayloads[jp.1]?.bind (fun p : Payload => p.decode) = some dp ∧
          PartitionTree.ptreePayloads[jp.2]?.bind (fun p : Payload => p.decode) = some pt ∧
          NKK2MemoSound 218039432 1000000000 mIn ∧
          checkK3Schema3BundleWithMemo dp pt sb mIn = some (pi, nChk, mOut) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ hx; cases hx
  | cons hd tl ih =>
    intro m0 mFin hm0 hfold jp hjp
    rw [List.foldlM_cons] at hfold
    have hStepEx : ∃ m1,
        (match dpPayloads[hd.1]?.bind (fun p : Payload => p.decode),
               PartitionTree.ptreePayloads[hd.2]?.bind (fun p : Payload => p.decode) with
         | some dp, some pt =>
           match checkK3Schema3BundleWithMemo dp pt sb m0 with
           | some (_, _, m') => some m'
           | none => none
         | _, _ => none) = some m1 ∧
        tl.foldlM (fun (memo : K2Memo) (jp : Nat × Nat) =>
          match dpPayloads[jp.1]?.bind (fun p : Payload => p.decode),
                PartitionTree.ptreePayloads[jp.2]?.bind (fun p : Payload => p.decode) with
          | some dp, some pt =>
            match checkK3Schema3BundleWithMemo dp pt sb memo with
            | some (_, _, m') => some m'
            | none => none
          | _, _ => none) m1 = some mFin := by
      change Option.bind _ _ = some mFin at hfold
      exact Option.bind_eq_some_iff.mp hfold
    obtain ⟨m1, hStep, hTail⟩ := hStepEx
    cases hDp : dpPayloads[hd.1]?.bind (fun p : Payload => p.decode) with
    | none => rw [hDp] at hStep; cases hStep
    | some dp =>
      rw [hDp] at hStep
      cases hPt : PartitionTree.ptreePayloads[hd.2]?.bind (fun p : Payload => p.decode) with
      | none => rw [hPt] at hStep; cases hStep
      | some pt =>
        rw [hPt] at hStep; dsimp only at hStep
        cases hChk : checkK3Schema3BundleWithMemo dp pt sb m0 with
        | none => rw [hChk] at hStep; cases hStep
        | some triple =>
          rcases triple with ⟨pi, nChk, m1'⟩
          rw [hChk] at hStep; simp only [Option.some.injEq] at hStep; subst hStep
          have hS := checkK3Schema3BundleWithMemo_sound hK2 hm0 hChk
          have hm1 : NKK2MemoSound 218039432 1000000000 m1' := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmFin, _⟩ := hS
            exact hmFin
          rcases List.mem_cons.mp hjp with rfl | hmem
          · exact ⟨dp, pt, pi, nChk, m0, m1', hDp, hPt, hm0, hChk⟩
          · exact ih m1' mFin hm1 hTail jp hmem

/-- Soundness extractor turning any `checkDPShardThreaded ... = true` into per-bundle
`checkK3Schema3BundleWithMemo` certificates with sound input `K2Memo`. -/
theorem checkDPShardThreaded_sound (hK2 : VoronoiK2OnlineUbSound)
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hOk : checkDPShardThreaded dpPayloads pairs = true)
    {jp : Nat × Nat} (hMem : jp ∈ pairs) :
    ∃ (skelData dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
      (pi nChk : Nat) (mIn mOut : K2Memo),
      SkelBank00.skel_bank_2054.decode = some skelData ∧
      decodeSkelBankS3 skelData = some sb ∧
      dpPayloads[jp.1]?.bind (fun p : Payload => p.decode) = some dp ∧
      PartitionTree.ptreePayloads[jp.2]?.bind (fun p : Payload => p.decode) = some pt ∧
      NKK2MemoSound 218039432 1000000000 mIn ∧
      checkK3Schema3BundleWithMemo dp pt sb mIn = some (pi, nChk, mOut) := by
  unfold checkDPShardThreaded DPCheckHelper.checkDPShardThreaded at hOk
  cases hSkDec : SkelBank00.skel_bank_2054.decode with
  | none => rw [hSkDec] at hOk; cases hOk
  | some skelData =>
    rw [hSkDec] at hOk; dsimp only [Option.bind] at hOk
    cases hSb : decodeSkelBankS3 skelData with
    | none => rw [hSb] at hOk; cases hOk
    | some sb =>
      rw [hSb] at hOk; dsimp only at hOk
      obtain ⟨mFin, hmFin⟩ := Option.isSome_iff_exists.mp hOk
      obtain ⟨dp, pt, pi, nChk, mIn, mOut, hDp, hPt, hmIn, hChk⟩ :=
        foldlM_dp_extract hK2 dpPayloads sb pairs (K2Memo.empty 4096 2048) mFin
          (nkK2Memo_empty_sound 218039432 1000000000 4096 2048) hmFin jp hMem
      exact ⟨skelData, dp, pt, sb, pi, nChk, mIn, mOut, rfl, hSb, hDp, hPt, hmIn, hChk⟩

/-- Unified `64/64` bundle verifier (`1,039/1,039` active `LEAF_MODE_DP` leaves):
for every `pi < 64`, yields a verified `checkK3Schema3BundleWithMemo` certificate
against `SkelBank00` and a sound `K2Memo`. -/
theorem dpPart_all64_verified (hK2 : VoronoiK2OnlineUbSound)
    (pi : Nat) (hPi : pi < 64) :
    ∃ (skelData dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
      (piBun nChk : Nat) (mIn mOut : K2Memo),
      SkelBank00.skel_bank_2054.decode = some skelData ∧
      decodeSkelBankS3 skelData = some sb ∧
      PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt ∧
      NKK2MemoSound 218039432 1000000000 mIn ∧
      checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut) := by
  have hBij := dpPartAll64Bijection_ok
  unfold checkDPPartAll64Bijection at hBij
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hBij
  obtain ⟨j, hjMem⟩ := List.mem_map.mp (hBij.2 pi (List.mem_range.mpr hPi))
  rcases hjMem with ⟨hMemAll, hSnd⟩
  have hPair : (j.1, pi) ∈ dpPartAllPairs := by
    rw [← hSnd]; exact hMemAll
  unfold dpPartAllPairs at hPair
  simp only [List.mem_append] at hPair
  have lift {arr : Array Payload} {ps : List (Nat × Nat)}
      (hOk : checkDPShardThreaded arr ps = true) (hm : (j.1, pi) ∈ ps) :
      ∃ (skelData dp pt : Array Int) (sb : K2Map (Array Int) SkelS3)
        (piBun nChk : Nat) (mIn mOut : K2Memo),
        SkelBank00.skel_bank_2054.decode = some skelData ∧
        decodeSkelBankS3 skelData = some sb ∧
        PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt ∧
        NKK2MemoSound 218039432 1000000000 mIn ∧
        checkK3Schema3BundleWithMemo dp pt sb mIn = some (piBun, nChk, mOut) := by
    obtain ⟨sd, dp, pt, sb, piB, nC, mI, mO, hsd, hsb, _, hpt, hmi, hchk⟩ :=
      checkDPShardThreaded_sound hK2 hOk hm
    exact ⟨sd, dp, pt, sb, piB, nC, mI, mO, hsd, hsb, hpt, hmi, hchk⟩
  rcases hPair with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact lift dpPart00_checked h0
  · exact lift dpPart01_checked h1
  · exact lift dpPart02_checked h2
  · exact lift dpPart03_checked h3
  · exact lift dpPart04_checked h4
  · exact lift dpPart05_checked h5
  · exact lift dpPart06_checked h6
  · exact lift dpPart07_checked h7

end

end DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards
