module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchurNative
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
public import DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP

@[expose] public section

/-!
Per-slot shard extractors (avoiding payload unfolding) for all `36` theorem-equipped
certificate shards (`DiskCovering.N30.Lower.Certificates.*`).

Design invariant:
- This module imports no `DiskCovering.N30.Lower.Certificates.*` shard files;
  every lemma is universally parameterized over abstract `CompactStream.Payload`
  values and arrays so irreducible payload literals are never unfolded.
- Every bank extractor matches the exact `checkShard` expression of its target
  shard files definition-for-definition:
  1. `Certificates.RingCover.Part00Online` (`d1_n30_unified_rows`, `VoronoiD1.checkD1RingLeavesFromArray`),
  2. `RingCover.Part01` (`9` typed `VoronoiFrontend` bundles via `checkNKBundle`),
  3. `PartitionTree` (`64` `ptree` + `14` `physLeaf` bundles via `VoronoiK3`),
  4. `GlobalOracle` (`17` `hermitian` + `3` `schur` + `3` `oracleCache` bundles via `VoronoiK5`),
  5. `CyclicDP.Part00..03` (`45` `k301` bundles via `VoronoiK3.checkK301FullFromArray`),
  6. `SectorDP.Part00..07` (`60` `k302` bundles via `VoronoiK3B.checkK302FullFromArray`),
  7. `FlowDuality.Part00..19` (`191` `(bundle, pot)` pairs + `20` hint tables via
     pure-`Bool` `VoronoiK4.Online.checkK4OnlineShard`).
- Composes extracted checks directly with `Bridges.NativeAuxGlobal` and
  `Bridges.NativeCyclicDP` soundness bridges.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.ShardExtract

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Energy.Schur
open DiskCovering.N30.Lower

/-! ### Section 1: Generic O(1) Array, Conjunction & `mapM` Extractors -/

/-- Extract the `i`-th element check from `arr.all f = true` in O(1) without
unfolding any element definition (`attribute [irreducible]`). -/
theorem extract_array_all {α : Type} {arr : Array α} {f : α → Bool}
    (h : arr.all f = true) (i : Nat) (hi : i < arr.size) :
    f arr[i] = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_array_all h i hi

/-- Variant matching an explicit payload symbol `p` via a shallow equality
`heq: arr[i] = p` (proved by `rfl` on `#[p0, p1...]`, never unfolding `p`). -/
theorem extract_array_all_eq {arr : Array Payload} {f : Payload → Bool}
    (h : arr.all f = true) (i : Nat) (hi : i < arr.size) {p : Payload}
    (heq : arr[i] = p) :
    f p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_array_all_eq h i hi heq

/-- Left conjunct extraction from `Bool` `&&`. -/
theorem and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.and_left h

/-- Right conjunct extraction from `Bool` `&&`. -/
theorem and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.and_right h

/-- Direct decode unwrap for a single-payload checker expression. -/
theorem extract_single_match {p : Payload} {chk : Array Int → Bool}
    (h : (match p.decode with | some arr => chk arr | none => false) = true) :
    ∃ arr : Array Int, p.decode = some arr ∧ chk arr = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_single_match h

/-- Extract the `i`-th index predicate from `NativeKernel.IntStream.allIdx n f = true`. -/
theorem allIdxAux_eq_true {n : Nat} {f : Nat → Bool}
    (k : Nat) (h : NativeKernel.IntStream.allIdxAux n k f = true)
    (i : Nat) (hki : k ≤ i) (hin : i < n) : f i = true := by
  have hstep : ∀ (rem j : Nat), n - j = rem →
      NativeKernel.IntStream.allIdxAux n j f = true →
      ∀ (t : Nat), j ≤ t → t < n → f t = true := by
    intro rem
    induction rem with
    | zero =>
      intro j hj _ t hjt htn
      omega
    | succ rem ih =>
      intro j hj hcur t hjt htn
      unfold NativeKernel.IntStream.allIdxAux at hcur
      have hjn : j < n := by omega
      simp only [hjn, ↓reduceIte] at hcur
      cases hfj : f j with
      | false =>
        simp [hfj] at hcur
      | true =>
        simp only [hfj, ↓reduceIte] at hcur
        by_cases hEq : t = j
        · simpa [hEq] using hfj
        · exact ih (j + 1) (by omega) hcur t (by omega) htn
  exact hstep (n - k) k rfl h i hki hin

theorem allIdx_eq_true {n : Nat} {f : Nat → Bool}
    (h : NativeKernel.IntStream.allIdx n f = true) (i : Nat) (hi : i < n) :
    f i = true :=
  allIdxAux_eq_true 0 h i (Nat.zero_le i) hi

private theorem list_mapM_option_spec {α β : Type} {f : α → Option β} :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
      ∃ hlen : ys.length = xs.length,
        ∀ (i : Nat) (hi : i < xs.length),
          f (xs[i]'hi) = some (ys[i]'(by omega)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons x rest ih =>
    intro ys h
    rw [List.mapM_cons] at h
    simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨y, hfx, rest', hrest, rfl⟩
    obtain ⟨hlen, hget⟩ := ih rest' hrest
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hfx
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      simpa using hget j hj

/-- `Array.mapM` on `Option` preserves size and transports elementwise equations. -/
theorem array_mapM_option_spec {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) :
    ∃ hsize : ys.size = xs.size,
      ∀ (i : Nat) (hi : i < xs.size),
        f (xs[i]'hi) = some (ys[i]'(by omega)) := by
  have hlist : xs.toList.mapM f = some ys.toList := by
    have hmap := Array.mapM_eq_mapM_toList (m := Option) (f := f) (xs := xs)
    rw [hmap] at h
    cases hml : xs.toList.mapM f with
    | none => simp [hml] at h
    | some zl =>
      simp only [hml, Functor.map, Option.map_some, Option.some.injEq] at h
      subst h
      rfl
  obtain ⟨hlen, hget⟩ := list_mapM_option_spec xs.toList ys.toList hlist
  have hsize : ys.size = xs.size := by simpa using hlen
  refine ⟨hsize, fun i hi => ?_⟩
  have hli : i < xs.toList.length := by simpa using hi
  simpa using hget i hli

/-! ### Section 2: Bank 1A — `Certificates.RingCover.Part00Online` (`d1_n30_unified_rows`) -/

/-- Exact `Certificates.RingCover.Part00Online.checkShard` extractor into
`Bridges.AuxNative.checkD1RingLeavesFromPayload q30Num q30Den p = true`. -/
theorem extract_ringCoverPart00_d1 {p : Payload}
    (h : (match p.decode with
          | some arr =>
            NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
          | none => false) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkD1RingLeavesFromPayload
      DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.q30Num DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.q30Den p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_ringCoverPart00_d1 h

/-- Composes `Certificates.RingCover.Part00Online.checkShard` directly with
`Bridges.NativeAuxGlobal.nk_checkD1RingLeavesPayload_sound`. -/
theorem extract_ringCoverPart00_d1_sound {p : Payload}
    (h : (match p.decode with
          | some arr =>
            NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
          | none => false) = true) :
    ∃ leaves : List DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.D1RingLeafCert,
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeavesFromPayload p = some leaves ∧
      leaves ≠ [] ∧
      ∀ leaf ∈ leaves,
        DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.checkD1RingLeaf
          DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.q30Num DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.q30Den leaf = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkD1RingLeavesPayload_sound
    DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.q30Num DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.q30Den p h

/-- Composes `Certificates.RingCover.Part00Online.checkShard` plus 40-row coverage directly into
`OneDeep.ExclusionBridge.checkD1LeafBank40RowsFromPayload p = true`. -/
theorem extract_ringCoverPart00_d1_40 {p : Payload}
    (h : (match p.decode with
          | some arr =>
            NativeKernel.VoronoiD1.checkD1RingLeavesFromArray 1000000000 218039432 arr
          | none => false) = true)
    (hCov : (match DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodeD1RingLeavesFromPayload p with
             | some leaves =>
               DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition.d1Clean40RowClasses.all fun row =>
                 !(DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge.rowLeavesFromList leaves row).isEmpty
             | none => false) = true) :
    DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge.checkD1LeafBank40RowsFromPayload p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkD1LeafBank40RowsFromPayload_of_nk p h hCov

/-! ### Section 3: Bank 1B — `RingCover.Part01` (`9` Frontend Bundles) -/

/-- Exact 9-way left-associated conjunction container matching
`RingCover.Part01.checkShard` and `Bridges.AuxNative.checkFrontendSuiteFromPayloads`. -/
abbrev Frontend9Checks := DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.Frontend9Checks

/-- Generic O(1) splitter for a 9-way left-associated `Bool` `&&` chain. -/
theorem extract_frontend9 {b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool}
    (h : (((((((((b0 && b1) && b2) && b3) && b4) && b5) && b6) && b7) && b8) = true)) :
    Frontend9Checks b0 b1 b2 b3 b4 b5 b6 b7 b8 :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_frontend9 h

/-- Exact `RingCover.Part01.checkShard` extractor into
`Bridges.AuxNative.checkFrontendSuiteFromPayloads`. -/
theorem extract_ringCoverPart01_frontend9
    {pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 : Payload}
    (h : (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray pDeepStar &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkGap2BundleFromArray pGap2 &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkOOOBundleFromArray pOOO &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray pShortSep &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkThreeSpan16BundleFromArray pThreeSpan16 &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray pM29Deg &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray pM29No00 &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray pM29OC &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray pOCB18) = true) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkFrontendSuiteFromPayloads
      pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_ringCoverPart01_frontend9 h

/-- Unpacks `RingCover.Part01.checkShard` directly into the 9 individual
`Bridges.AuxNative` payload checks. -/
theorem extract_ringCoverPart01_frontend9_split
    {pDeepStar pGap2 pOOO pShortSep pThreeSpan16 pM29Deg pM29No00 pM29OC pOCB18 : Payload}
    (h : (DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkDeepStarBundleFromArray pDeepStar &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkGap2BundleFromArray pGap2 &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkOOOBundleFromArray pOOO &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkShortSepBundleFromArray pShortSep &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkThreeSpan16BundleFromArray pThreeSpan16 &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkM29DegCapBundleFromArray pM29Deg &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkM29No00BundleFromArray pM29No00 &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkM29OpenChain203FromArray pM29OC &&
          DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.checkNKBundle
            NativeKernel.VoronoiFrontend.checkOpenChainB18FromArray pOCB18) = true) :
    Frontend9Checks
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkDeepStarBundleFromPayload pDeepStar)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkGap2BundleFromPayload pGap2)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOOOBundleFromPayload pOOO)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkShortSepBundleFromPayload pShortSep)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkThreeSpan16BundleFromPayload pThreeSpan16)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29DegCapBundleFromPayload pM29Deg)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29No00BundleFromPayload pM29No00)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkM29OpenChain203FromPayload pM29OC)
      (DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkOpenChainB18FromPayload pOCB18) :=
  extract_frontend9 (extract_ringCoverPart01_frontend9 h)

/-! ### Section 4: Bank 1C — `PartitionTree` (`64` `ptree` + `14` `physLeaf`) -/

/-- Generic partition-tree slot extractor matching `PartitionTree.checkShard`. -/
theorem extract_ptree_bundle
    {ptreePayloads physLeafPayloads : Array Payload}
    {chkPT chkPL : Payload → Bool}
    (h : (ptreePayloads.all chkPT && physLeafPayloads.all chkPL) = true)
    (i : Nat) (hi : i < ptreePayloads.size) {p : Payload} (heq : ptreePayloads[i] = p) :
    chkPT p = true :=
  extract_array_all_eq (and_left h) i hi heq

/-- Generic physical-leaf slot extractor matching `PartitionTree.checkShard`. -/
theorem extract_physleaf_bundle
    {ptreePayloads physLeafPayloads : Array Payload}
    {chkPT chkPL : Payload → Bool}
    (h : (ptreePayloads.all chkPT && physLeafPayloads.all chkPL) = true)
    (i : Nat) (hi : i < physLeafPayloads.size) {p : Payload} (heq : physLeafPayloads[i] = p) :
    chkPL p = true :=
  extract_array_all_eq (and_right h) i hi heq

/-- Exact `PartitionTree.checkShard` extractor for any `ptree` bundle into
`Bridges.AuxNative.checkPartitionTreeBundleFromPayload`. -/
theorem extract_partitionTree_ptree
    {ptreePayloads physLeafPayloads : Array Payload}
    (h : (ptreePayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
            | none => false) &&
          physLeafPayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
            | none => false)) = true)
    (i : Nat) (hi : i < ptreePayloads.size) {p : Payload} (heq : ptreePayloads[i] = p) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPartitionTreeBundleFromPayload p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_partitionTree_ptree h i hi heq

/-- Composes `PartitionTree.checkShard` directly with
`Bridges.NativeAuxGlobal.nk_checkPartitionTreePayload_sound`. -/
theorem extract_partitionTree_ptree_sound
    {ptreePayloads physLeafPayloads : Array Payload}
    (h : (ptreePayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
            | none => false) &&
          physLeafPayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
            | none => false)) = true)
    (i : Nat) (hi : i < ptreePayloads.size) {p : Payload} (heq : ptreePayloads[i] = p) :
    ∃ (b : DiskCovering.N30.Lower.Residual.Bridges.AuxNative.PartitionTreeBundle)
      (obs : List DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafObligation),
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePartitionTreeBundleFromPayload p = some b ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkAllEmptyLeaves b.dom b.skels obs = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPartitionTreePayload_sound p
    (extract_ptree_bundle h i hi heq)

/-- Exact `PartitionTree.checkShard` extractor for any `physLeaf` bundle into
`Bridges.AuxNative.checkPhysLeafFromPayload`. -/
theorem extract_partitionTree_physLeaf
    {ptreePayloads physLeafPayloads : Array Payload}
    (h : (ptreePayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
            | none => false) &&
          physLeafPayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
            | none => false)) = true)
    (i : Nat) (hi : i < physLeafPayloads.size) {p : Payload} (heq : physLeafPayloads[i] = p) :
    DiskCovering.N30.Lower.Residual.Bridges.AuxNative.checkPhysLeafFromPayload p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_partitionTree_physLeaf h i hi heq

/-- Composes `PartitionTree.checkShard` directly with
`Bridges.NativeAuxGlobal.nk_checkPhysLeafPayload_sound`. -/
theorem extract_partitionTree_physLeaf_sound
    {ptreePayloads physLeafPayloads : Array Payload}
    (h : (ptreePayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPartitionTreeBundleFromArray arr
            | none => false) &&
          physLeafPayloads.all (fun p =>
            match p.decode with
            | some arr => NativeKernel.VoronoiK3.checkPhysLeafFromArray arr
            | none => false)) = true)
    (i : Nat) (hi : i < physLeafPayloads.size) {p : Payload} (heq : physLeafPayloads[i] = p) :
    ∃ cert : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.PhysLeafCert,
      DiskCovering.N30.Lower.Residual.Bridges.AuxNative.decodePhysLeafCertFromPayload p = some cert ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.checkPhysLeaf cert = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_checkPhysLeafPayload_sound p
    (extract_physleaf_bundle h i hi heq)

/-! ### Section 5: Bank 2 — `GlobalOracle` (`17` `hermitian` + `3` `schur` + `3` `oracleCache`) -/

/-- Generic Hermitian slot extractor matching `GlobalOracle.checkShard`. -/
theorem extract_hermitian_bundle
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkS chkC : Payload → Bool}
    (h : (hermArr.all chkH && schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p) :
    chkH p = true :=
  extract_array_all_eq (and_left (and_left h)) i hi heq

/-- Generic Schur-RLT slot extractor matching `GlobalOracle.checkShard`. -/
theorem extract_schur_bundle
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkS chkC : Payload → Bool}
    (h : (hermArr.all chkH && schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < schurArr.size) {p : Payload} (heq : schurArr[i] = p) :
    chkS p = true :=
  extract_array_all_eq (and_right (and_left h)) i hi heq

/-- Generic oracle-cache slot extractor matching `GlobalOracle.checkShard`. -/
theorem extract_oracle_cache_bundle
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkS chkC : Payload → Bool}
    (h : (hermArr.all chkH && schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < cacheArr.size) {p : Payload} (heq : cacheArr[i] = p) :
    chkC p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_globalOracle_cache h i hi heq

/-- Exact `GlobalOracle.checkShard` extractor for any Hermitian bundle into
`Bridges.GlobalOracleNative.checkHermitianPayload nkIvOps`. -/
theorem extract_globalOracle_hermitian
    {hermArr schurArr cacheArr : Array Payload}
    {chkS chkC : Payload → Bool}
    (h : (hermArr.all (fun p =>
            match p.decode with
            | some arr =>
              (NativeKernel.VoronoiK5.checkHermitianBundleFromArray
                HermitianSchurNative.checkTerms arr).isSome
            | none => false) &&
          schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p) :
    ∃ cnt : Nat, DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p = some cnt :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_globalOracle_hermitian h i hi heq

/-- Composes `GlobalOracle.checkShard` directly with
`Bridges.NativeAuxGlobal.nk_hermitian_payload_sound`. -/
theorem extract_globalOracle_hermitian_sound
    {hermArr schurArr cacheArr : Array Payload}
    {chkS chkC : Payload → Bool}
    (h : (hermArr.all (fun p =>
            match p.decode with
            | some arr =>
              (NativeKernel.VoronoiK5.checkHermitianBundleFromArray
                HermitianSchurNative.checkTerms arr).isSome
            | none => false) &&
          schurArr.all chkS && cacheArr.all chkC) = true)
    (i : Nat) (hi : i < hermArr.size) {p : Payload} (heq : hermArr[i] = p) :
    ∃ (certs : Array DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert) (cnt : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeHermitianPayload p = some certs ∧
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianPayload DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p = some cnt ∧
      certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList,
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkHermitianCert DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps
          HermitianSchurNative.checkTerms cert = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_hermitian_payload_sound p
    (extract_hermitian_bundle h i hi heq)

/-- Exact `GlobalOracle.checkShard` extractor for any Schur-RLT bundle into
`Bridges.GlobalOracleNative.checkSchurPayload nkIvOps`. -/
theorem extract_globalOracle_schur
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkC : Payload → Bool}
    (h : (hermArr.all chkH &&
          schurArr.all (fun p =>
            match p.decode with
            | some arr =>
              (NativeKernel.VoronoiK5.checkSchurBundleFromArray
                HermitianSchurNative.checkTerms
                HermitianSchurNative.checkSymmetricTable arr).isSome
            | none => false) &&
          cacheArr.all chkC) = true)
    (i : Nat) (hi : i < schurArr.size) {p : Payload} (heq : schurArr[i] = p) :
    ∃ cnt : Nat, DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p = some cnt :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.extract_globalOracle_schur h i hi heq

/-- Composes `GlobalOracle.checkShard` directly with
`Bridges.NativeAuxGlobal.nk_schur_payload_sound`. -/
theorem extract_globalOracle_schur_sound
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkC : Payload → Bool}
    (h : (hermArr.all chkH &&
          schurArr.all (fun p =>
            match p.decode with
            | some arr =>
              (NativeKernel.VoronoiK5.checkSchurBundleFromArray
                HermitianSchurNative.checkTerms
                HermitianSchurNative.checkSymmetricTable arr).isSome
            | none => false) &&
          cacheArr.all chkC) = true)
    (i : Nat) (hi : i < schurArr.size) {p : Payload} (heq : schurArr[i] = p) :
    ∃ (certs : Array DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert) (cnt : Nat),
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.decodeSchurPayload p = some certs ∧
      DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurPayload DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps p = some cnt ∧
      certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList,
        DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative.checkSchurRLTCert DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nkIvOps
          HermitianSchurNative.checkTerms HermitianSchurNative.checkSymmetricTable cert = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal.nk_schur_payload_sound p
    (extract_schur_bundle h i hi heq)

/-- Exact `GlobalOracle.checkShard` extractor for any oracle-cache payload. -/
theorem extract_globalOracle_cache
    {hermArr schurArr cacheArr : Array Payload}
    {chkH chkS : Payload → Bool}
    (h : (hermArr.all chkH && schurArr.all chkS &&
          cacheArr.all (fun p =>
            match p.decode with
            | some arr => !arr.isEmpty && 0 < arr.getD 0 0
            | none => false)) = true)
    (i : Nat) (hi : i < cacheArr.size) {p : Payload} (heq : cacheArr[i] = p) :
    ∃ arr : Array Int, p.decode = some arr ∧ (!arr.isEmpty && 0 < arr.getD 0 0) = true :=
  extract_single_match (extract_oracle_cache_bundle h i hi heq)

/-! ### Section 6: Banks 3 & 4 — `CyclicDP.Part00..03` (`45`) & `SectorDP.Part00..07` (`60`) -/

/-- Generic DP bundle extractor shared by `CyclicDP.Part00..03` and `SectorDP.Part00..07`. -/
theorem extract_dp_bundle {payloads : Array Payload} {chk : Array Int → Bool}
    (h : payloads.all (fun p =>
      match p.decode with
      | some arr => chk arr
      | none => false) = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    ∃ arr : Array Int, p.decode = some arr ∧ chk arr = true :=
  extract_single_match (extract_array_all_eq h i hi heq)

/-- Exact `CyclicDP.Part00..03.checkShard` extractor into
`Bridges.NativeCyclicDP.checkNativePayload p = true`. -/
theorem extract_cyclicDP_bundle {payloads : Array Payload}
    (h : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.checkNativePayload p = true :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.extract_cyclicDP_shard_payload h i hi heq

/-- Composes `CyclicDP.Part00..03.checkShard` directly with
`Bridges.NativeCyclicDP.extract_cyclicDP_shard_sound`. -/
theorem extract_cyclicDP_bundle_sound
    (hSound : DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound)
    {payloads : Array Payload}
    (h : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3.checkK301FullFromArray arr
      | none => false) = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    ∃ (data : Array Int) (cert : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K301FullCert),
      p.decode = some data ∧
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.decodeK301FullCert data = some cert ∧
      DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.K301BundleValid cert :=
  DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.extract_cyclicDP_shard_sound hSound h i hi heq

/-- Exact `SectorDP.Part00..07.checkShard` extractor returning the decoded
array check `VoronoiK3B.checkK302FullFromArray arr = true`. -/
theorem extract_sectorDP_bundle {payloads : Array Payload}
    (h : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3B.checkK302FullFromArray arr
      | none => false) = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    ∃ arr : Array Int,
      p.decode = some arr ∧
      NativeKernel.VoronoiK3B.checkK302FullFromArray arr = true :=
  extract_dp_bundle h i hi heq

/-- Exact `SectorDP.Part00..07.checkShard` extractor retaining the payload-level
`match` form for direct consumption by `SectorDP` bridges. -/
theorem extract_sectorDP_payload {payloads : Array Payload}
    (h : payloads.all (fun p =>
      match p.decode with
      | some arr => NativeKernel.VoronoiK3B.checkK302FullFromArray arr
      | none => false) = true)
    (i : Nat) (hi : i < payloads.size) {p : Payload} (heq : payloads[i] = p) :
    (match p.decode with
     | some arr => NativeKernel.VoronoiK3B.checkK302FullFromArray arr
     | none => false) = true :=
  extract_array_all_eq h i hi heq

/-! ### Section 7: Bank 5 — `FlowDuality.Part00..19` (Pure-`Bool` `checkK4OnlineShard`) -/

/-- Verified pure-`Bool` extraction contract matching every staged
`FlowDuality.Part00..19.checkShard` definition verbatim:
```lean
match bundlePayloads.mapM Payload.decode, potPayloads.mapM Payload.decode, hintPayload.decode with
| some rawBuns, some rawPots, some hintArr =>
    NativeKernel.VoronoiK4.Online.checkK4OnlineShard rawBuns rawPots hintArr
| _, _, _ => false
```
The `4` preserved `k4s` payloads in `Part06`, `Part07`, and `Part14` are marked
`attribute [irreducible]` and are intentionally excluded from `bundlePayloads`
and `potPayloads`; slot `i` always indexes both arrays simultaneously. -/
structure FlowShardVerified
    (bundlePayloads potPayloads : Array Payload) (hintPayload : Payload) : Prop where
  sameSize : bundlePayloads.size = potPayloads.size
  shardOk :
    (match bundlePayloads.mapM Payload.decode,
           potPayloads.mapM Payload.decode,
           hintPayload.decode with
     | some rawBuns, some rawPots, some hintArr =>
         NativeKernel.VoronoiK4.Online.checkK4OnlineShard rawBuns rawPots hintArr
     | _, _, _ => false) = true

/-- Build `FlowShardVerified` directly from a shard's `checked` theorem,
deriving `bundlePayloads.size = potPayloads.size` automatically. -/
theorem FlowShardVerified.ofCheckShard
    {bundlePayloads potPayloads : Array Payload} {hintPayload : Payload}
    (h : (match bundlePayloads.mapM Payload.decode,
                potPayloads.mapM Payload.decode,
                hintPayload.decode with
          | some rawBuns, some rawPots, some hintArr =>
              NativeKernel.VoronoiK4.Online.checkK4OnlineShard rawBuns rawPots hintArr
          | _, _, _ => false) = true) :
    FlowShardVerified bundlePayloads potPayloads hintPayload := by
  refine ⟨?_, h⟩
  cases hb : bundlePayloads.mapM Payload.decode with
  | none => simp [hb] at h
  | some rawBuns =>
    cases hp : potPayloads.mapM Payload.decode with
    | none => simp [hb, hp] at h
    | some rawPots =>
      cases hh : hintPayload.decode with
      | none => simp [hb, hp, hh] at h
      | some hintArr =>
        simp only [hb, hp, hh] at h
        unfold NativeKernel.VoronoiK4.Online.checkK4OnlineShard at h
        split_ifs at h with hne
        have hEqSize : rawBuns.size = rawPots.size := by
          cases hcmp : (rawBuns.size != rawPots.size) with
          | true => simp [hcmp] at hne
          | false =>
            simp only [bne_eq_false_iff_eq] at hcmp
            exact hcmp
        have hbs := (array_mapM_option_spec hb).1
        have hps := (array_mapM_option_spec hp).1
        omega

/-- Shallow slot pairing equality without unfolding irreducible payload literals. -/
theorem extract_flow_pair_spec {bundlePayloads potPayloads : Array Payload}
    (i : Nat) (hbi : i < bundlePayloads.size) (hpi : i < potPayloads.size)
    {bun pot : Payload} (hb : bundlePayloads[i] = bun) (hp : potPayloads[i] = pot) :
    bundlePayloads[i] = bun ∧ potPayloads[i] = pot :=
  ⟨hb, hp⟩

/-- non-unfolding slot extractor for any `FlowDuality.Part00..19` shard:
unpacks `checkK4OnlineShard`, verifies shard-wide `K2` hints, and extracts the
individual `checkK4OnlineBundleBool cache b ps = true` obligation for slot `i`
without unfolding any irreducible payload constant. -/
theorem extract_flow_shard_bundle
    {bundlePayloads potPayloads : Array Payload} {hintPayload : Payload}
    (h : (match bundlePayloads.mapM Payload.decode,
                potPayloads.mapM Payload.decode,
                hintPayload.decode with
          | some rawBuns, some rawPots, some hintArr =>
              NativeKernel.VoronoiK4.Online.checkK4OnlineShard rawBuns rawPots hintArr
          | _, _, _ => false) = true)
    (i : Nat) (hi : i < bundlePayloads.size)
    {bun pot : Payload}
    (hbEq : bundlePayloads[i] = bun)
    (hpEq : potPayloads[i]'(by
      have hsv := (FlowShardVerified.ofCheckShard h).sameSize
      omega) = pot) :
    ∃ (rawBuns rawPots : Array (Array Int)) (hintArr : Array Int)
      (hints : NativeKernel.VoronoiK4.Online.K2HintTable)
      (buns : Array NativeKernel.VoronoiK4.Online.K4RawBundle)
      (potArrs : Array (Array NativeKernel.VoronoiK4.K4PotSlice))
      (cache : NativeKernel.VoronoiK4.Online.K2VerifiedCache)
      (rb rp : Array Int)
      (b : NativeKernel.VoronoiK4.Online.K4RawBundle)
      (ps : Array NativeKernel.VoronoiK4.K4PotSlice),
      bundlePayloads.mapM Payload.decode = some rawBuns ∧
      potPayloads.mapM Payload.decode = some rawPots ∧
      hintPayload.decode = some hintArr ∧
      NativeKernel.VoronoiK4.Online.decodeK2HintTable hintArr = some hints ∧
      rawBuns.mapM NativeKernel.VoronoiK4.Online.decodeK4RawBundle = some buns ∧
      rawPots.mapM NativeKernel.VoronoiK4.decodeK4Pot = some potArrs ∧
      NativeKernel.VoronoiK4.Online.verifyShardK2Hints buns hints = .ok cache ∧
      bun.decode = some rb ∧
      pot.decode = some rp ∧
      NativeKernel.VoronoiK4.Online.decodeK4RawBundle rb = some b ∧
      NativeKernel.VoronoiK4.decodeK4Pot rp = some ps ∧
      NativeKernel.VoronoiK4.Online.checkK4OnlineBundleBool cache b ps = true := by
  have hSame := (FlowShardVerified.ofCheckShard h).sameSize
  cases hrb : bundlePayloads.mapM Payload.decode with
  | none => simp [hrb] at h
  | some rawBuns =>
    cases hrp : potPayloads.mapM Payload.decode with
    | none => simp [hrb, hrp] at h
    | some rawPots =>
      cases hht : hintPayload.decode with
      | none => simp [hrb, hrp, hht] at h
      | some hintArr =>
        simp only [hrb, hrp, hht] at h
        unfold NativeKernel.VoronoiK4.Online.checkK4OnlineShard at h
        split_ifs at h with hne
        cases hdecH : NativeKernel.VoronoiK4.Online.decodeK2HintTable hintArr with
        | none => simp [hdecH] at h
        | some hints =>
          cases hdecB : rawBuns.mapM NativeKernel.VoronoiK4.Online.decodeK4RawBundle with
          | none => simp [hdecH, hdecB] at h
          | some buns =>
            cases hdecP : rawPots.mapM NativeKernel.VoronoiK4.decodeK4Pot with
            | none => simp [hdecH, hdecB, hdecP] at h
            | some potArrs =>
              simp only [hdecH, hdecB, hdecP] at h
              cases hver : NativeKernel.VoronoiK4.Online.verifyShardK2Hints buns hints with
              | error _ => simp [hver] at h
              | ok cache =>
                simp only [hver] at h
                obtain ⟨hRBsz, hRBget⟩ := array_mapM_option_spec hrb
                obtain ⟨hRPsz, hRPget⟩ := array_mapM_option_spec hrp
                obtain ⟨hBsz, hBget⟩ := array_mapM_option_spec hdecB
                obtain ⟨hPsz, hPget⟩ := array_mapM_option_spec hdecP
                have hiP : i < potPayloads.size := by omega
                have hiRB : i < rawBuns.size := by omega
                have hiRP : i < rawPots.size := by omega
                have hiB : i < buns.size := by omega
                have hiPA : i < potArrs.size := by omega
                have hbunDec : bun.decode = some (rawBuns[i]'hiRB) := by
                  simpa [hbEq] using hRBget i hi
                have hpotDec : pot.decode = some (rawPots[i]'hiRP) := by
                  simpa [hpEq] using hRPget i hiP
                have hslot := allIdx_eq_true h i hiB
                have hgetB : buns.getD i default = buns[i]'hiB := by
                  simp [Array.getD, hiB]
                have hgetP : potArrs.getD i default = potArrs[i]'hiPA := by
                  simp [Array.getD, hiPA]
                rw [hgetB, hgetP] at hslot
                exact ⟨rawBuns, rawPots, hintArr, hints, buns, potArrs, cache,
                  rawBuns[i]'hiRB, rawPots[i]'hiRP, buns[i]'hiB, potArrs[i]'hiPA,
                  rfl, rfl, rfl, hdecH, hdecB, hdecP, hver,
                  hbunDec, hpotDec, hBget i hiRB, hPget i hiRP, hslot⟩

end DiskCovering.N30.Lower.Residual.Bridges.ShardExtract
