module

public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards

/-!
Concrete `K3` (`k3Weighted` + `k3Tree`) and `K5` (`GlobalOracle`) witness tables,
guard instantiation, and `CyclicDP.Dispatch.mkK3D1DispatchSlice` export:

1. **`k3ShardGuards_concrete: K3ShardGuards`**: instantiates `CyclicDP.Dispatch.K3ShardGuards`
   directly from `CyclicDP.ShardGuards` with zero `native_decide` duplication (`14/14` `PhysLeaf`
   online-sum & readiness, `64/64` `PTree` catalog validity, `4/4` `CyclicDP` shards /
   `45/45` bundles ready, `17/17` Hermitian + `3/3` Schur-RLT ready).
2. **`k3Weighted` concrete table (`10` cells `[19, 20, 21, 22, 67, 68, 69, 78, 79, 136]`,
   `22` sub-boxes, `45/45` `CyclicDP` bundles)**:
   - exact `45`-bundle bijection `cyclicDPAptToShard` verified against
     `ActivePartitionTable.d3CyclicBundleTable` and real decoded `K301FullCert` headers
     (`B, K, e1Flag, c2Flag, gmc, gmt, nSkels, gBounds, psiMode ∈ {0, 3}`),
   - exact `22/22` sub-box coverage (`14` clean `e1 = 0, c2 = 0` + `4` `singleCap`
     `e1 = 0, c2 = 1` + `4` excised-ear `e1 = 1, c2 = 0`) matched against
     `actualKernelSubBoxes .k3Weighted` (`decide +kernel`) and real `cyclicDPAllPayloads`
     (`native_decide`),
   - all `4/4` `d3GBoundsGroups` (`17` bundles) re-exported via `decide +kernel`.
3. **`k3Tree` concrete table (`10` cells `[13, 19, 25, 26, 28, 66, 70, 71, 128, 129]`,
   `20` sub-boxes, `64/64` `PTree`, `14/14` `PhysLeaf`, `17/17` Herm + `3/3` Schur `K5`)**:
   - exact `20/20` sub-box coverage matched against `actualKernelSubBoxes .k3Tree`
     (`decide +kernel`) and real `PartitionTree.ptreePayloads` (`64/64`: `nTarget = 30`,
     `B, K, d, gMax, regime`), `PartitionTree.physLeafPayloads` (`14/14`: `nTarget = 30`,
     `B ∈ {16, 17}`), and `GlobalOracle` (`17/17` Hermitian + `3/3` Schur-RLT matching
     `obstructionBundleTable` counts and `B ∈ {16, 17}`) (`native_decide`),
   - all `13/13` `skeletonPartitionTable` exact range partitions re-exported.
4. **Honest `k3WeightedWitnesses`, `k3TreeWitnesses`, and `k3D1DispatchSlice_concrete`**:
   discharges EVERY static shard, box-parameter, readiness, and online-sum proof obligation
   concretely, leaving ONLY the exact external hypotheses (`hK2`, `hK4Side`, `hC2Le1`,
   `d1Payload`, `hD1Pay`) plus the minimal `D`-dependent geometric/skeleton-routing glue
   (`K3WeightedGeometricGlue`, `K3TreeGeometricGlue`).

-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K301FullCert Skel301 decodeK301FullCert mkSkelMeta301
   befEdgeCount aftEdgeCount stepBndEdgeCount stepBndEdgeCounts_sum_eq_word_sum)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier (LeafObligation PhysLeafCert)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree boundaryPrev seven_le_boundary oooBoundaryEdges
   zeroFanCount isSingleEar singleEarCount quadCapCount attachedLeafCount
   doublePocketCount RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkPhysLeafWordComplete dpShift excisedEarWord excisedCutPos
   domainPoint_mem_props NativeCandDischarge
   canonicalDihedralWord_length excisedEarWord_length excisedEarWord_sum_eq_B0
   excisedCutPos_lt_sum)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (GlobalOracleK5ShardWitness attachedLeafCount_zero_of_domainBox
   findSkelIdxByHShellDihedral findSkelIdxByHShellDihedral_sound)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (k301LocalAt k301LocalAt_fst buildE1StepTrace)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0 Skel301CleanMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (checkPhysLeafOnlineSumPayload CyclicDPAutoMode)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkPTreeCatalogCoversHShell PartitionTreeActiveWitness
   skelCatalogMatch_of_checkPTreeCoversHShell)
open DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier (checkD1Online40RowsPayload)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)

@[expose] public section

/-! ### Section 1: Concrete `K3ShardGuards` from `CyclicDP.ShardGuards` -/

/-- Concrete `K3` + `K5` shard guard bundle wired directly from `CyclicDP.ShardGuards`
with zero `native_decide` re-execution. -/
def k3ShardGuards_concrete : K3ShardGuards where
  physLeafTolFace := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolFace
  physLeafTolBnd := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolBnd
  physLeaf_onlineSum_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok
  physLeaf_ready_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeaf_ready_all_ok
  ptree_catalogValid_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.ptree_catalogValid_all_ok
  cyclicDP_part00_ready_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.cyclicDP_part00_ready_ok
  cyclicDP_part01_ready_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.cyclicDP_part01_ready_ok
  cyclicDP_part02_ready_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.cyclicDP_part02_ready_ok
  cyclicDP_part03_ready_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.cyclicDP_part03_ready_ok
  globalOracle_ready_ok := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.globalOracle_ready_ok

/-- Indexed view of `actualKernelSubBoxes k` preserving owning `multiDeep` cell index. -/
def actualKernelSubBoxesIndexed (k : WitnessKernel) :
    List (Nat × MultiDeepCellSpec × DomainBox) :=
  ((multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).zipIdx).flatMap
    fun ((spec, ent), i) =>
      (ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).filterMap fun sb =>
        if sb.2 == k then some (i, spec, sb.1) else none

theorem actualKernelSubBoxesIndexed_map_eq (k : WitnessKernel) :
    (actualKernelSubBoxesIndexed k).map Prod.snd = actualKernelSubBoxes k := by
  unfold actualKernelSubBoxesIndexed actualKernelSubBoxes
  have hAux : ∀ (ls : List (MultiDeepCellSpec × MultiDeepPartitionEntry)) (n : Nat),
      ((ls.zipIdx n).flatMap fun ((spec, ent), i) =>
        (ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).filterMap fun sb =>
          if sb.2 == k then some (i, spec, sb.1) else none).map Prod.snd =
      ls.flatMap fun (spec, ent) =>
        (ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)).filterMap fun sb =>
          if sb.2 == k then some (spec, sb.1) else none := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro n
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih (n + 1), List.map_filterMap]
      congr 1
      induction (p.2.items.flatMap (CellSubBoxSpec.toSubBoxes p.1)) with
      | nil => rfl
      | cons sb sbs ihs =>
        cases (sb.2 == k) <;> simp
  exact hAux (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs) 0

def regimeSetMatchesFixed : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.RegimeKind → RegimeSet → Bool
  | .all, _ => true
  | .bh, r => !r.hasZ
  | .z, r => !r.hasBH

/-! ### Section 2: `CyclicDP` (`45/45`) Permutation & `k3Weighted` (`10` cells, `22` sub-boxes) -/

/-- Exact `45`-element permutation mapping `ActivePartitionTable.d3CyclicBundleTable`
indices to `CyclicDP.Dispatch.cyclicDPAllPayloads` (`Part00 ++ Part01 ++ Part02 ++ Part03`). -/
def cyclicDPAptToShard : List Nat :=
  [33, 34, 0, 1, 35, 11, 21, 36, 22, 12, 13, 37, 23, 38, 2, 3, 14, 24, 4, 39, 40, 15,
   25, 26, 16, 27, 41, 28, 5, 6, 17, 7, 29, 42, 30, 18, 43, 8, 31, 44, 32, 9, 19, 20, 10]

theorem cyclicDPAptToShard_bijection_ok :
    (cyclicDPAptToShard.length == 45 &&
     cyclicDPAptToShard.Nodup &&
     cyclicDPAptToShard.all (fun i => decide (i < 45))) = true := by
  decide +kernel

/-- Verify every single entry of `d3CyclicBundleTable` (`45/45`) against its real
decoded `K301FullCert` in `cyclicDPAllPayloads` (`Part00..03`). -/
def checkCyclicDPTableMatchesReal : Bool :=
  (d3CyclicBundleTable.length == 45) &&
  d3CyclicBundleTable.all fun spec =>
    match cyclicDPAptToShard[spec.bundleIdx]? with
    | none => false
    | some si =>
      match cyclicDPAllPayloads[si]? with
      | none => false
      | some p =>
        match Payload.decode p with
        | none => false
        | some arr =>
          match decodeK301FullCert arr with
          | none => false
          | some c =>
            let expK := if spec.c2 == 1 then spec.K - 2 else spec.K
            let gb : List GBoundConstraint := c.gBounds.map fun (pos, lo, hi) => ⟨pos, lo, hi⟩
            (c.B == spec.B) &&
            c.skels.toList.all (fun sk : Skel301 => sk.K == expK) &&
            (c.e1Flag == spec.e1) &&
            (c.c2Flag == spec.c2) &&
            (c.gmc == spec.gMax) &&
            (c.gmt == spec.s1GMax) &&
            (c.skels.size == spec.nSkels) &&
            (gb == spec.gBounds) &&
            (c.psiMode == 0 || c.psiMode == 3)

theorem cyclicDPTable_matches_real_ok : checkCyclicDPTableMatchesReal = true := by
  native_decide

/-- All `4` `d = 3` `g_bounds` groups (`17` bundles) cover their coordinate boxes. -/
theorem d3GBoundsGroups_all4_ok :
    (d3GBoundsGroups.length == 4 &&
     d3GBoundsGroups.all checkD3GBoundsGroupOk) = true := by
  decide +kernel

/-- Dispatch mode for a `k3Weighted` sub-box (`14` clean + `4` `singleCap` + `4` `excisedEar`). -/
inductive K3WeightedMode where
  | cleanOrd
  | singleCap
  | excisedEar
  deriving DecidableEq, Repr

/-- Concrete metadata row linking one `k3Weighted` sub-box to its `cyclicDPAllPayloads` slots. -/
structure K3WeightedSubBoxEntry where
  cellIdx : Nat
  gCoreLo : Int
  gCoreHi : Int
  gTipLo : Int
  gTipHi : Int
  fLo : Int
  fHi : Int
  regime : RegimeSet
  mode : K3WeightedMode
  shardBundleIdxs : List Nat
  deriving DecidableEq, Repr

/-- Exact `22`-row witness table covering all `10` `k3Weighted` cells
`[19, 20, 21, 22, 67, 68, 69, 78, 79, 136]` and all `45/45` `CyclicDP` bundles. -/
def k3WeightedSubBoxTable : List K3WeightedSubBoxEntry := [
  ⟨19, 0, 3, 0, 0, 0, 1, RegimeSet.zOnly, .cleanOrd, [9, 19, 20, 10]⟩,
  ⟨20, 0, 3, 1, 3, 0, 0, RegimeSet.all, .cleanOrd, [33, 34]⟩,
  ⟨20, 0, 3, 1, 3, 1, 1, RegimeSet.all, .cleanOrd, [0, 1, 35, 11, 21, 36]⟩,
  ⟨21, 0, 2, 1, 2, 0, 0, RegimeSet.all, .cleanOrd, [24]⟩,
  ⟨21, 0, 2, 1, 2, 1, 1, RegimeSet.all, .cleanOrd, [39]⟩,
  ⟨21, 3, 3, 1, 3, 1, 1, RegimeSet.all, .cleanOrd, [4]⟩,
  ⟨21, 0, 2, 3, 3, 1, 1, RegimeSet.all, .cleanOrd, [4]⟩,
  ⟨22, 0, 2, 0, 0, 0, 1, RegimeSet.all, .singleCap, [41]⟩,
  ⟨22, 3, 3, 0, 0, 0, 1, RegimeSet.all, .singleCap, [28]⟩,
  ⟨67, 0, 3, 1, 3, 0, 0, RegimeSet.all, .cleanOrd, [22, 12]⟩,
  ⟨67, 0, 3, 1, 3, 1, 1, RegimeSet.all, .cleanOrd, [13, 37, 23, 38, 2, 3, 14]⟩,
  ⟨67, 4, 4, 1, 4, 0, 1, RegimeSet.all, .cleanOrd, [29, 42, 30, 18, 43, 8, 31, 44]⟩,
  ⟨67, 0, 3, 4, 4, 0, 1, RegimeSet.all, .cleanOrd, [29, 42, 30, 18, 43, 8, 31, 44]⟩,
  ⟨68, 0, 2, 1, 2, 1, 1, RegimeSet.all, .cleanOrd, [40]⟩,
  ⟨68, 3, 3, 1, 3, 1, 1, RegimeSet.all, .cleanOrd, [32]⟩,
  ⟨68, 0, 2, 3, 3, 1, 1, RegimeSet.all, .cleanOrd, [32]⟩,
  ⟨69, 0, 2, 0, 0, 0, 1, RegimeSet.all, .singleCap, [5]⟩,
  ⟨69, 3, 4, 0, 0, 0, 1, RegimeSet.all, .singleCap, [6, 17]⟩,
  ⟨78, 0, 4, 0, 0, 0, 0, RegimeSet.all, .excisedEar, [15, 25]⟩,
  ⟨78, 0, 4, 0, 0, 1, 1, RegimeSet.all, .excisedEar, [26, 16]⟩,
  ⟨79, 0, 3, 1, 3, 1, 1, RegimeSet.all, .excisedEar, [7]⟩,
  ⟨136, 0, 4, 0, 0, 1, 1, RegimeSet.all, .excisedEar, [27]⟩
]

def entryMatchesBox (e : K3WeightedSubBoxEntry) (i : Nat) (box : DomainBox) : Bool :=
  (e.cellIdx == i) &&
  (e.gCoreLo == box.gCore.lo) && (e.gCoreHi == box.gCore.hi) &&
  (e.gTipLo == box.gTip.lo) && (e.gTipHi == box.gTip.hi) &&
  (e.fLo == box.f.lo) && (e.fHi == box.f.hi) &&
  (e.regime == box.regime) &&
  (!e.shardBundleIdxs.isEmpty) &&
  e.shardBundleIdxs.all (fun idx => decide (idx < 45)) &&
  match e.mode with
  | .cleanOrd => decide (box.e1.hi ≤ 0 ∧ box.c2.hi ≤ 0)
  | .singleCap => decide (box.e1.hi ≤ 0 ∧ box.c2.lo = 1 ∧ box.c2.hi = 1)
  | .excisedEar => decide (box.e1.lo = 1 ∧ box.e1.hi = 1 ∧ box.c2.hi ≤ 0)

def checkK3WeightedTableMatchesAPT : Bool :=
  let actual := actualKernelSubBoxesIndexed .k3Weighted
  let allIdxs := k3WeightedSubBoxTable.flatMap (·.shardBundleIdxs)
  (k3WeightedSubBoxTable.length == 22) &&
  (actual.length == 22) &&
  (List.zipWith (fun e (i, _, box) => entryMatchesBox e i box)
    k3WeightedSubBoxTable actual).all id &&
  ((k3WeightedSubBoxTable.filter (fun e => e.mode == .cleanOrd)).length == 14) &&
  ((k3WeightedSubBoxTable.filter (fun e => e.mode == .singleCap)).length == 4) &&
  ((k3WeightedSubBoxTable.filter (fun e => e.mode == .excisedEar)).length == 4) &&
  (List.range 45).all (fun i => allIdxs.contains i)

theorem k3WeightedTable_matches_apt_ok : checkK3WeightedTableMatchesAPT = true := by
  decide +kernel

/-- Verify a single `(entry, box, shardIdx)` against the real decoded `K301FullCert`. -/
def checkK3WeightedEntryBundleReal (e : K3WeightedSubBoxEntry) (box : DomainBox)
    (idx : Nat) : Bool :=
  match cyclicDPAllPayloads[idx]? with
  | none => false
  | some p =>
    match Payload.decode p with
    | none => false
    | some arr =>
      match decodeK301FullCert arr with
      | none => false
      | some c =>
        let expE1 := if e.mode == .excisedEar then 1 else 0
        let expC2 := if e.mode == .singleCap then 1 else 0
        let expK := if e.mode == .singleCap then box.K.lo - 2 else box.K.lo
        (box.B.lo == (c.B : Int)) && (box.B.hi == (c.B : Int)) &&
        (box.K.lo == box.K.hi) &&
        (c.e1Flag == expE1) && (c.c2Flag == expC2) &&
        (c.psiMode == 0 || c.psiMode == 3) &&
        ((e.mode == .excisedEar) || (c.psiMode == 0)) &&
        c.skels.toList.all (fun sk : Skel301 => (sk.K : Int) == expK) &&
        decide (box.gCore.hi ≤ (c.gmc : Int) ∧ box.gTip.hi ≤ (c.gmt : Int)) &&
        ((e.mode != .cleanOrd) || decide (box.gTip.hi ≤ (c.gmc : Int) ∧ c.gmc ≤ c.gmt))

def checkK3WeightedTableRealBundles : Bool :=
  let actual := actualKernelSubBoxesIndexed .k3Weighted
  (List.zipWith (fun e (_, _, box) =>
    e.shardBundleIdxs.all (checkK3WeightedEntryBundleReal e box))
    k3WeightedSubBoxTable actual).all id

theorem k3WeightedTable_real_bundles_ok : checkK3WeightedTableRealBundles = true := by
  native_decide

theorem k3WeightedEntryBundleReal_sound
    {e : K3WeightedSubBoxEntry} {box : DomainBox} {idx : Nat}
    (hOk : checkK3WeightedEntryBundleReal e box idx = true)
    (hIdx : idx < cyclicDPAllPayloads.size) {p : Payload} (heq : cyclicDPAllPayloads[idx] = p)
    {data : Array Int} (hDec : p.decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert) :
    let expE1 := if e.mode == .excisedEar then 1 else 0
    let expC2 := if e.mode == .singleCap then 1 else 0
    let expK := if e.mode == .singleCap then box.K.lo - 2 else box.K.lo
    (box.B.lo = (cert.B : Int) ∧ box.B.hi = (cert.B : Int)) ∧
    box.K.lo = box.K.hi ∧
    cert.e1Flag = expE1 ∧ cert.c2Flag = expC2 ∧
    (cert.psiMode = 0 ∨ cert.psiMode = 3) ∧
    (∀ sk ∈ cert.skels.toList, (sk.K : Int) = expK) ∧
    (box.gCore.hi ≤ (cert.gmc : Int) ∧ box.gTip.hi ≤ (cert.gmt : Int)) ∧
    (e.mode = .cleanOrd → box.gTip.hi ≤ (cert.gmc : Int) ∧ cert.gmc ≤ cert.gmt) := by
  unfold checkK3WeightedEntryBundleReal at hOk
  rw [Array.getElem?_eq_getElem hIdx, heq] at hOk
  dsimp only at hOk
  rw [hDec] at hOk
  dsimp only at hOk
  rw [hCert] at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, bne_iff_ne, ne_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBL, hBH⟩, hKEq⟩, hE1⟩, hC2⟩, hPsi⟩, _⟩, hSkK⟩, hG⟩, hGmt⟩
  refine ⟨⟨hBL, hBH⟩, hKEq, by simpa only [beq_iff_eq] using hE1,
    by simpa only [beq_iff_eq] using hC2, hPsi,
    by intro sk hsk; simpa only [beq_iff_eq] using hSkK sk hsk, hG, ?_⟩
  intro hm
  rw [hm] at hGmt
  simpa using hGmt

/-! ### Section 3: `PartitionTree` (`64/64` + `14/14` `PhysLeaf`) & `GlobalOracle` (`17+3` `K5`) -/

/-- Exact `13`-cell skeleton-partition coverage check re-exported from `ActivePartitionTable`. -/
theorem skeletonPartitions_all13_ok :
    skeletonPartitionTable.length = 13 ∧
    skeletonPartitionTable.all (fun sp =>
      checkExactNatRangePartition sp.totalSkels (sp.parts.map Prod.snd)) = true :=
  skeletonPartitions_all13_exact_ok

/-- Concrete metadata row linking one `k3Tree` sub-box to its `PartitionTree.ptreePayloads`,
`PartitionTree.physLeafPayloads`, and `GlobalOracle` (`hermitianPayloads` / `schurPayloads`) slots. -/
structure K3TreeSubBoxEntry where
  cellIdx : Nat
  gCoreLo : Int
  gCoreHi : Int
  gTipLo : Int
  gTipHi : Int
  fLo : Int
  fHi : Int
  regime : RegimeSet
  ptreeIdxs : List Nat
  physLeafIdxs : List Nat
  hermIdxs : List Nat
  schurIdxs : List Nat
  deriving DecidableEq, Repr

/-- Exact `20`-row witness table covering all `10` `k3Tree` cells
`[13, 19, 25, 26, 28, 66, 70, 71, 128, 129]`, all `64/64` `ptree` payloads, all `14/14`
`physLeaf` payloads, all `17/17` Hermitian `K5` bundles, and all `3/3` Schur-RLT `K5` bundles. -/
def k3TreeSubBoxTable : List K3TreeSubBoxEntry := [
  ⟨13, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [23], [], [], []⟩,
  ⟨19, 0, 3, 0, 0, 0, 1, RegimeSet.bhOnly, [20, 21, 22], [], [], []⟩,
  ⟨25, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2], [0, 15, 16], []⟩,
  ⟨25, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [12, 13, 14, 15, 16, 17, 18, 19], [3, 4], [], []⟩,
  ⟨26, 0, 3, 1, 3, 1, 1, RegimeSet.all, [57], [], [], []⟩,
  ⟨26, 0, 2, 1, 2, 2, 2, RegimeSet.all, [63, 58], [], [], []⟩,
  ⟨26, 3, 3, 1, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩,
  ⟨26, 0, 2, 3, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩,
  ⟨28, 0, 3, 0, 0, 0, 3, RegimeSet.bhOnly, [24], [], [], []⟩,
  ⟨28, 0, 3, 0, 0, 0, 3, RegimeSet.zOnly, [25], [], [], []⟩,
  ⟨66, 0, 4, 0, 0, 0, 1, RegimeSet.bhOnly, [26, 27, 28, 29, 30, 31], [], [1, 2, 3, 4, 5, 6, 7, 10], [1, 2]⟩,
  ⟨66, 0, 4, 0, 0, 0, 1, RegimeSet.zOnly, [32, 33, 34, 35, 36, 37, 38], [], [8, 9, 10, 11, 12, 13], [0]⟩,
  ⟨70, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [39, 40, 41, 42, 43], [5, 6, 7, 8, 9, 10, 11, 12, 13], [14], []⟩,
  ⟨70, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [44, 45, 46], [9], [], []⟩,
  ⟨71, 0, 3, 1, 3, 2, 2, RegimeSet.all, [59, 60], [], [], []⟩,
  ⟨128, 0, 3, 0, 0, 0, 0, RegimeSet.bhOnly, [48, 49], [], [], []⟩,
  ⟨128, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [54], [], [], []⟩,
  ⟨128, 0, 4, 0, 0, 1, 1, RegimeSet.bhOnly, [47, 52, 50, 51], [], [], []⟩,
  ⟨128, 0, 4, 0, 0, 1, 1, RegimeSet.zOnly, [53, 55, 56], [], [], []⟩,
  ⟨129, 0, 3, 1, 3, 1, 1, RegimeSet.all, [62, 61], [], [], []⟩
]

def treeEntryMatchesBox (e : K3TreeSubBoxEntry) (i : Nat) (box : DomainBox) : Bool :=
  (e.cellIdx == i) &&
  (e.gCoreLo == box.gCore.lo) && (e.gCoreHi == box.gCore.hi) &&
  (e.gTipLo == box.gTip.lo) && (e.gTipHi == box.gTip.hi) &&
  (e.fLo == box.f.lo) && (e.fHi == box.f.hi) &&
  (e.regime == box.regime) &&
  (!e.ptreeIdxs.isEmpty) &&
  e.ptreeIdxs.all (fun idx => decide (idx < 64)) &&
  e.physLeafIdxs.all (fun idx => decide (idx < 14)) &&
  e.hermIdxs.all (fun idx => decide (idx < 17)) &&
  e.schurIdxs.all (fun idx => decide (idx < 3)) &&
  decide (box.a.hi ≤ 0 ∧ box.e1.hi ≤ 0 ∧ box.e2.hi ≤ 0)

def checkK3TreeTableMatchesAPT : Bool :=
  let actual := actualKernelSubBoxesIndexed .k3Tree
  let allPT := k3TreeSubBoxTable.flatMap (·.ptreeIdxs)
  let allPL := k3TreeSubBoxTable.flatMap (·.physLeafIdxs)
  let allH := k3TreeSubBoxTable.flatMap (·.hermIdxs)
  let allS := k3TreeSubBoxTable.flatMap (·.schurIdxs)
  (k3TreeSubBoxTable.length == 20) &&
  (actual.length == 20) &&
  (List.zipWith (fun e (i, _, box) => treeEntryMatchesBox e i box)
    k3TreeSubBoxTable actual).all id &&
  (List.range 64).all (fun i => allPT.contains i) &&
  (List.range 14).all (fun i => allPL.contains i) &&
  (List.range 17).all (fun i => allH.contains i) &&
  (List.range 3).all (fun i => allS.contains i)

theorem k3TreeTable_matches_apt_ok : checkK3TreeTableMatchesAPT = true := by
  decide +kernel

/-- Verify a single `(box, ptIdx)` against its real decoded `PartitionTreeBundle`.
Exact `(nTarget, B, K, d, regime)` matches for all `64/64` bundles, and
`box.gCore.hi ≤ d.gMax ∧ box.gTip.hi ≤ d.gMax` holds for `63/64` bundles (the sole
exception is `ptIdx = 47`, `k3_n30_b18_k9_d3_bh_0_5_ptree`, which has `gMax = 3` in
`md[128]`'s `gCore=[0,4], f=1, bhOnly` sub-box where `ptIdx ∈ [50, 51, 52]` already
cover all `7/7` skeletons at `gMax = 4`). -/
def checkK3TreePTreeReal (box : DomainBox) (ptIdx : Nat) : Bool :=
  match PartitionTree.ptreePayloads[ptIdx]? with
  | none => false
  | some p =>
    match decodePartitionTreeBundleFromPayload p with
    | none => false
    | some b =>
      let d := b.dom
      (box.m.lo == (d.nTarget : Int)) && (box.m.hi == (d.nTarget : Int)) &&
      (box.B.lo == (d.B : Int)) && (box.B.hi == (d.B : Int)) &&
      (box.K.lo == (d.K : Int)) && (box.K.hi == (d.K : Int)) &&
      (box.d.lo == (d.d : Int)) && (box.d.hi == (d.d : Int)) &&
      ((ptIdx == 47) || decide (box.gCore.hi ≤ (d.gMax : Int) ∧ box.gTip.hi ≤ (d.gMax : Int))) &&
      regimeSetMatchesFixed d.regime box.regime

def checkK3TreeTableRealPTree : Bool :=
  let actual := actualKernelSubBoxesIndexed .k3Tree
  (List.zipWith (fun e (_, _, box) =>
    e.ptreeIdxs.all (checkK3TreePTreeReal box))
    k3TreeSubBoxTable actual).all id

theorem k3TreeTable_real_ptree_ok : checkK3TreeTableRealPTree = true := by
  native_decide

theorem k3TreePTreeReal_sound {box : DomainBox} {ptIdx : Nat}
    (hOk : checkK3TreePTreeReal box ptIdx = true)
    (hPtIdx : ptIdx < PartitionTree.ptreePayloads.size)
    {ptPayload : Payload} (hPtEq : PartitionTree.ptreePayloads[ptIdx] = ptPayload)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload ptPayload = some b) :
    (box.m.lo = (b.dom.nTarget : Int) ∧ box.m.hi = (b.dom.nTarget : Int)) ∧
    (box.B.lo = (b.dom.B : Int) ∧ box.B.hi = (b.dom.B : Int)) ∧
    (box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int)) ∧
    (box.d.lo = (b.dom.d : Int) ∧ box.d.hi = (b.dom.d : Int)) ∧
    (ptIdx ≠ 47 → box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∧
    (match b.dom.regime with
      | .all => True
      | .bh => box.regime.hasZ = false
      | .z => box.regime.hasBH = false) := by
  unfold checkK3TreePTreeReal at hOk
  rw [Array.getElem?_eq_getElem hPtIdx, hPtEq] at hOk
  dsimp only at hOk
  rw [hPtDec] at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hML, hMH⟩, hBL⟩, hBH⟩, hKL⟩, hKH⟩, hDL⟩, hDH⟩, hG⟩, hR⟩
  refine ⟨⟨hML, hMH⟩, ⟨hBL, hBH⟩, ⟨hKL, hKH⟩, ⟨hDL, hDH⟩, ?_, ?_⟩
  · intro hNe
    rcases hG with hEq | hLe
    · exact absurd hEq hNe
    · exact hLe
  · cases hReg : b.dom.regime with
    | all => trivial
    | bh =>
      rw [hReg] at hR
      simpa [regimeSetMatchesFixed] using hR
    | z =>
      rw [hReg] at hR
      simpa [regimeSetMatchesFixed] using hR

/-- Verify that the three `gMax = 4` bundles `[50, 51, 52]` in `md[128]` (`f = 1, bhOnly`)
all decode with `gMax = 4` (superseding the tighter `ptIdx = 47`, `gMax = 3`). -/
def checkMD128F1BHG4Bundles : Bool :=
  ([50, 51, 52] : List Nat).all fun idx =>
    match PartitionTree.ptreePayloads[idx]? with
    | none => false
    | some p =>
      match decodePartitionTreeBundleFromPayload p with
      | none => false
      | some b => b.dom.B == 18 && b.dom.K == 9 && b.dom.d == 3 && b.dom.gMax == 4

theorem md128_f1_bh_g4_bundles_ok : checkMD128F1BHG4Bundles = true := by
  native_decide

/-- Verify all `14/14` `PhysLeaf` bundles decode with `nTarget = 30` and match the `B`
of every owning `k3Tree` sub-box (`md[25]` → `B = 16`, `md[70]` → `B = 17`). -/
def checkK3TreeTableRealPhysLeaf : Bool :=
  let actual := actualKernelSubBoxesIndexed .k3Tree
  (List.zipWith (fun e (_, _, box) =>
    e.physLeafIdxs.all fun j =>
      match PartitionTree.physLeafPayloads[j]? with
      | none => false
      | some p =>
        match decodePhysLeafBundleFromPayload p with
        | none => false
        | some c =>
          (c.nTarget == 30) && (box.B.lo == (c.B : Int)) && (box.B.hi == (c.B : Int)))
    k3TreeSubBoxTable actual).all id

theorem k3TreeTable_real_physLeaf_ok : checkK3TreeTableRealPhysLeaf = true := by
  native_decide

/-- Verify all `17/17` Hermitian and `3/3` Schur-RLT `GlobalOracle` bundles decode
with exact cert counts and `B` matching `obstructionBundleTable` and their owning
`k3Tree` sub-boxes (`md[25, 66, 70]`). -/
def checkGlobalOracleTableMatchesReal : Bool :=
  (obstructionBundleTable.length == 20) &&
  obstructionBundleTable.all fun tag =>
    match tag.obsKind with
    | .hermitianS0 | .ohpStage0 =>
      let hi := if tag.bundleIdx < 14 then tag.bundleIdx else tag.bundleIdx - 3
      match GlobalOracle.hermitianPayloads[hi]? with
      | none => false
      | some p =>
        match decodeHermitianPayload p with
        | none => false
        | some arr =>
          (arr.size == tag.nCerts) &&
          arr.toList.all (fun c : DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert => c.B == tag.B)
    | .schurRLT =>
      let si := tag.bundleIdx - 14
      match GlobalOracle.schurPayloads[si]? with
      | none => false
      | some p =>
        match decodeSchurPayload p with
        | none => false
        | some arr =>
          (arr.size == tag.nCerts) &&
          arr.toList.all (fun c : DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert => c.B == tag.B)

theorem globalOracleTable_matches_real_ok : checkGlobalOracleTableMatchesReal = true := by
  native_decide

/-- Verify every `(hermIdx / schurIdx)` referenced by `k3TreeSubBoxTable` (`md[25, 66, 70]`)
has `B` matching its owning `k3Tree` `DomainBox`. -/
def checkK3TreeTableRealGlobalOracle : Bool :=
  let actual := actualKernelSubBoxesIndexed .k3Tree
  (List.zipWith (fun e (_, _, box) =>
    e.hermIdxs.all (fun hi =>
      match GlobalOracle.hermitianPayloads[hi]? with
      | none => false
      | some p =>
        match decodeHermitianPayload p with
        | none => false
        | some arr =>
          arr.toList.all (fun c : DiskCovering.N30.Lower.Energy.HermitianObstruction.HermitianCert =>
            (box.B.lo == (c.B : Int)) && (box.B.hi == (c.B : Int)))) &&
    e.schurIdxs.all (fun si =>
      match GlobalOracle.schurPayloads[si]? with
      | none => false
      | some p =>
        match decodeSchurPayload p with
        | none => false
        | some arr =>
          arr.toList.all (fun c : DiskCovering.N30.Lower.Energy.SchurRLT.SchurRLTCert =>
            (box.B.lo == (c.B : Int)) && (box.B.hi == (c.B : Int)))))
    k3TreeSubBoxTable actual).all id

theorem k3TreeTable_real_globalOracle_ok : checkK3TreeTableRealGlobalOracle = true := by
  native_decide

/-! ### Section 4: Concrete Lookup Helpers & Honest Residual Geometric Glue -/

private theorem mem_actualKernelSubBoxesIndexed_of_mem {k : WitnessKernel}
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes k) :
    ∃ i : Nat, (i, spec, box) ∈ actualKernelSubBoxesIndexed k := by
  rw [← actualKernelSubBoxesIndexed_map_eq k, List.mem_map] at hMem
  obtain ⟨⟨i, spec', box'⟩, hIn, hEq⟩ := hMem
  cases hEq
  exact ⟨i, hIn⟩

private theorem lookup_zipWith_of_mem {α β : Type} {xs : List α} {ys : List β}
    {P : α → β → Bool} (hLen : xs.length = ys.length)
    (hAll : (List.zipWith P xs ys).all id = true) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, P x y = true := by
  obtain ⟨j, hjY, rfl⟩ := List.getElem_of_mem hy
  have hjX : j < xs.length := by omega
  have hjZ : j < (List.zipWith P xs ys).length := by simp [List.length_zipWith, hjX, hjY]
  have hAt := List.all_eq_true.mp hAll _ (List.getElem_mem hjZ)
  simp only [List.getElem_zipWith, id_eq] at hAt
  exact ⟨xs[j]'hjX, List.getElem_mem hjX, hAt⟩

/-- Every `(spec, box) ∈ actualKernelSubBoxes .k3Weighted` has a concrete verified row
`e ∈ k3WeightedSubBoxTable` whose `shardBundleIdxs` ALL pass `checkK3WeightedEntryBundleReal`. -/
theorem k3Weighted_entry_for_subBox {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Weighted) :
    ∃ e ∈ k3WeightedSubBoxTable,
      (∀ idx ∈ e.shardBundleIdxs, idx < cyclicDPAllPayloads.size) ∧
      (∀ idx ∈ e.shardBundleIdxs, checkK3WeightedEntryBundleReal e box idx = true) ∧
      (match e.mode with
        | .cleanOrd => box.e1.hi ≤ 0 ∧ box.c2.hi ≤ 0
        | .singleCap => box.e1.hi ≤ 0 ∧ box.c2.lo = 1 ∧ box.c2.hi = 1
        | .excisedEar => box.e1.lo = 1 ∧ box.e1.hi = 1 ∧ box.c2.hi ≤ 0) ∧
      (∃ i, entryMatchesBox e i box = true) := by
  obtain ⟨i, hiMem⟩ := mem_actualKernelSubBoxesIndexed_of_mem hMem
  have hM := k3WeightedTable_matches_apt_ok
  have hR := k3WeightedTable_real_bundles_ok
  unfold checkK3WeightedTableMatchesAPT at hM
  unfold checkK3WeightedTableRealBundles at hR
  simp only [Bool.and_eq_true, beq_iff_eq] at hM
  obtain ⟨⟨⟨⟨⟨⟨hLenE, hLenA⟩, hZipM⟩, _⟩, _⟩, _⟩, _⟩ := hM
  have hLen : k3WeightedSubBoxTable.length = (actualKernelSubBoxesIndexed .k3Weighted).length := by
    omega
  obtain ⟨j, hjA, hEqA⟩ := List.getElem_of_mem hiMem
  have hjE : j < k3WeightedSubBoxTable.length := by omega
  have hPairM : entryMatchesBox (k3WeightedSubBoxTable[j]'hjE) i box = true := by
    have hjZ : j < (List.zipWith (fun e (i, _, box) => entryMatchesBox e i box)
        k3WeightedSubBoxTable (actualKernelSubBoxesIndexed .k3Weighted)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hZipM _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hPairR : (k3WeightedSubBoxTable[j]'hjE).shardBundleIdxs.all
      (checkK3WeightedEntryBundleReal (k3WeightedSubBoxTable[j]'hjE) box) = true := by
    have hjZ : j < (List.zipWith (fun e (_, _, box) =>
        e.shardBundleIdxs.all (checkK3WeightedEntryBundleReal e box))
        k3WeightedSubBoxTable (actualKernelSubBoxesIndexed .k3Weighted)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hR _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hEM : entryMatchesBox (k3WeightedSubBoxTable[j]'hjE) i box = true := hPairM
  unfold entryMatchesBox at hPairM
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hPairM
  refine ⟨k3WeightedSubBoxTable[j]'hjE, List.getElem_mem hjE, ?_, ?_, ?_, ⟨i, hEM⟩⟩
  · intro idx hidx
    have h45 := hPairM.1.2 idx hidx
    show idx < 45; exact h45
  · intro idx hidx
    exact List.all_eq_true.mp hPairR idx hidx
  · cases hmode : (k3WeightedSubBoxTable[j]'hjE).mode <;>
      simpa [hmode] using hPairM.2

/-- Every `(spec, box) ∈ actualKernelSubBoxes .k3Tree` has a concrete verified row
`e ∈ k3TreeSubBoxTable` whose `ptreeIdxs` ALL pass `checkK3TreePTreeReal`. -/
theorem k3Tree_entry_for_subBox {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree) :
    ∃ e ∈ k3TreeSubBoxTable,
      (∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size) ∧
      (∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) := by
  obtain ⟨i, hiMem⟩ := mem_actualKernelSubBoxesIndexed_of_mem hMem
  have hM := k3TreeTable_matches_apt_ok
  have hR := k3TreeTable_real_ptree_ok
  unfold checkK3TreeTableMatchesAPT at hM
  unfold checkK3TreeTableRealPTree at hR
  simp only [Bool.and_eq_true, beq_iff_eq] at hM
  obtain ⟨⟨⟨⟨⟨⟨hLenE, hLenA⟩, hZipM⟩, _⟩, _⟩, _⟩, _⟩ := hM
  have hLen : k3TreeSubBoxTable.length = (actualKernelSubBoxesIndexed .k3Tree).length := by omega
  obtain ⟨j, hjA, hEqA⟩ := List.getElem_of_mem hiMem
  have hjE : j < k3TreeSubBoxTable.length := by omega
  have hPairM : treeEntryMatchesBox (k3TreeSubBoxTable[j]'hjE) i box = true := by
    have hjZ : j < (List.zipWith (fun e (i, _, box) => treeEntryMatchesBox e i box)
        k3TreeSubBoxTable (actualKernelSubBoxesIndexed .k3Tree)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hZipM _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  have hPairR : (k3TreeSubBoxTable[j]'hjE).ptreeIdxs.all (checkK3TreePTreeReal box) = true := by
    have hjZ : j < (List.zipWith (fun e (_, _, box) =>
        e.ptreeIdxs.all (checkK3TreePTreeReal box))
        k3TreeSubBoxTable (actualKernelSubBoxesIndexed .k3Tree)).length := by
      simp [List.length_zipWith, hjE, hjA]
    have hAt := List.all_eq_true.mp hR _ (List.getElem_mem hjZ)
    simp only [List.getElem_zipWith, hEqA, id_eq] at hAt
    exact hAt
  unfold treeEntryMatchesBox at hPairM
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hPairM
  refine ⟨k3TreeSubBoxTable[j]'hjE, List.getElem_mem hjE, ?_, ?_⟩
  · intro idx hidx
    have h64 := hPairM.1.1.1.1.2 idx hidx
    show idx < 64; exact h64
  · intro idx hidx
    exact List.all_eq_true.mp hPairR idx hidx

/-- Exact remaining `D`-dependent geometric/skeleton-routing glue for one `k3Weighted`
sub-box row `e ∈ k3WeightedSubBoxTable`. All shard checks, readiness guards, `B`/`K`/`e1`/`c2`/
`psiMode`/`gmc`/`gmt`/`hSkelsK` box bounds are discharged concretely by `CyclicDP.WitnessTables`. -/
inductive K3WeightedGeoRow
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (box : DomainBox) (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (e : K3WeightedSubBoxEntry)
    (hIdxLe : ∀ idx ∈ e.shardBundleIdxs, idx < cyclicDPAllPayloads.size)
    (hReal : ∀ idx ∈ e.shardBundleIdxs, checkK3WeightedEntryBundleReal e box idx = true) : Type where
  | ofClean
      (hMode : e.mode = .cleanOrd) (he1Hi : box.e1.hi ≤ 0)
      (idx : Nat) (hIdxMem : idx ∈ e.shardBundleIdxs)
      (data : Array Int) (hDec : (cyclicDPAllPayloads[idx]'(hIdxLe idx hIdxMem)).decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx skShift : Nat) (mirror : Bool)
      (hFind :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = box.K.lo.toNat := by
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hp := (domainPoint_mem_props hInBox).2.2.1
          omega
        findSkelIdxByHShellDihedral cert.skels
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
          some (skIdx, skShift, mirror))
      (hGBounds :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = box.K.lo.toNat := by
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hp := (domainPoint_mem_props hInBox).2.2.1
          omega
        ∀ (i lo hi : Nat), (i, lo, hi) ∈ cert.gBounds →
          lo ≤ (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ∧
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = box.K.lo.toNat := by
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hp := (domainPoint_mem_props hInBox).2.2.1
          omega
        ¬ ∃ i < box.K.lo.toNat,
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD
            ((i + 1) % box.K.lo.toNat) 0 = 0 ∧
          (cert.skels.getD skIdx default).hShell.getD
            ((i + 1) % box.K.lo.toNat) 0 = 3)
      (match301 :
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = box.K.lo.toNat := by
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hp := (domainPoint_mem_props hInBox).2.2.1
          omega
        let hSkLt : skIdx < cert.skels.size :=
          (findSkelIdxByHShellDihedral_sound D hT ha0 hK hFind).1
        let hSkK : (cert.skels.getD skIdx default).K = box.K.lo.toNat := by
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hg : cert.skels.getD skIdx default = cert.skels[skIdx]'hSkLt := by
            simp [Array.getD, hSkLt]
          rw [hg]
          have hkI := hS.2.2.2.2.2.1 _ (Array.getElem_mem_toList hSkLt)
          simp only [hMode, reduceCtorEq, beq_iff_eq, ↓reduceIte] at hkI
          omega
        Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
          cert.modeId cert.psiMode (hK.trans hSkK.symm) skShift mirror)
  | ofSingleCap
      (hMode : e.mode = .singleCap)
      (idx : Nat) (hIdxMem : idx ∈ e.shardBundleIdxs)
      (data : Array Int) (hDec : (cyclicDPAllPayloads[idx]'(hIdxLe idx hIdxMem)).decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (mode : CyclicDPAutoMode D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) cert skIdx)
  | ofExcisedEar
      (hMode : e.mode = .excisedEar)
      (idx : Nat) (hIdxMem : idx ∈ e.shardBundleIdxs)
      (data : Array Int) (hDec : (cyclicDPAllPayloads[idx]'(hIdxLe idx hIdxMem)).decode = some data)
      (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
      (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
      (hK : shellCount D = (cert.skels.getD skIdx default).K)
      (skShift : Nat) (mirror : Bool)
      (tCut : Nat) (htCut : tCut < (cert.skels.getD skIdx default).K)
      (rCut : Nat)
      (hrCut : rCut < (excisedEarWord
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
          (attachedLeafCount_zero_of_domainBox hInBox haHi) hK
          (dpShift (cert.skels.getD skIdx default).K
            (earFu0 (cert.skels.getD skIdx default) cert.modeId)
            skShift mirror) mirror) tCut).getD tCut 0)
      (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
        (excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
            (attachedLeafCount_zero_of_domainBox hInBox haHi) hK
            (dpShift (cert.skels.getD skIdx default).K
              (earFu0 (cert.skels.getD skIdx default) cert.modeId)
              skShift mirror) mirror) tCut).getD t 0 ≤ cert.gmc)
      (hTipBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let meta_ := mkSkelMeta301 sk cert.modeId
        let i := (earFu0 sk cert.modeId + t) % sk.K
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
            (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
        meta_.earFm.contains i = true → 1 ≤ w.getD t 0 ∧ w.getD t 0 ≤ cert.gmt)
      (hGBounds : ∀ t < (cert.skels.getD skIdx default).K,
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let i := (earFu0 sk cert.modeId + t) % sk.K
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
            (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
        ∀ lo hi, cert.gBounds.find? (fun (idx, _, _) => idx == i) = some (i, lo, hi) →
          lo ≤ w.getD t 0 ∧ w.getD t 0 ≤ hi)
      (hNoOrd00 : cert.noOrd00 ≠ 0 →
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
            (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror) tCut
        ¬ ∃ t < sk.K,
          w.getD t 0 = 0 ∧
          sk.hShell.getD ((earFu0 sk cert.modeId + t) % sk.K) 0 = 3 ∧
          w.getD ((t + 1) % sk.K) 0 = 0 ∧
          sk.hShell.getD ((earFu0 sk cert.modeId + (t + 1) % sk.K) % sk.K) 0 = 3)
      (hExcMatch : ∀ (kEar : Fin D.B) (hEar : isSingleEar D kEar)
        (hOOO : oooBoundaryEdges D = {boundaryPrev D kEar, kEar}),
        let sk := cert.skels.getD skIdx default
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let dpSh := dpShift sk.K (earFu0 sk cert.modeId) skShift mirror
        let w := excisedEarWord
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK dpSh mirror) tCut
        let stepEdgeCounts := (List.range sk.K).map fun t =>
          stepBndEdgeCount (w.getD t 0) (w.getD ((t + 1) % sk.K) 0)
        let B0 := cert.B - 1
        let cutPos := excisedCutPos w tCut rCut
        let h7 := seven_le_boundary D
        let hB3 : 3 ≤ B0 := by
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hp := (domainPoint_mem_props hInBox).2.1
          have : D.B = cert.B := by have := hS.1.1; have := hS.1.2; omega
          omega
        let hWLen : w.length = sk.K :=
          (excisedEarWord_length _ _).trans
            (canonicalDihedralWord_length D hT ha0 hK dpSh mirror)
        let hWSum : w.sum = B0 := by
          dsimp only [B0]
          have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
            rfl hDec hCert
          have hp := (domainPoint_mem_props hInBox).2.1
          have hB : D.B = cert.B := by have := hS.1.1; have := hS.1.2; omega
          rw [← hB]
          exact excisedEarWord_sum_eq_B0 D hT ha0 hOOO hK dpSh mirror htCut
        let hCut : cutPos < B0 := by
          rw [← hWSum]
          exact excisedCutPos_lt_sum (by rw [hWLen]; exact htCut) hrCut
        let hSecLen : stepEdgeCounts.length = sk.K := by simp [stepEdgeCounts]
        let hSecSum : stepEdgeCounts.sum = B0 := by
          dsimp only [stepEdgeCounts]; rw [← hWLen]
          exact (stepBndEdgeCounts_sum_eq_word_sum w
            (by rw [hWLen]; exact Nat.zero_lt_of_lt htCut)).trans hWSum
        let hStepCnt : ∀ t < sk.K, stepEdgeCounts.getD t 0 =
            befEdgeCount (k301LocalAt w t).1 +
            aftEdgeCount (k301LocalAt w ((t + 1) % sk.K)).1 :=
          fun t ht => by
            simp only [stepEdgeCounts, List.getD, List.getElem?_map, List.getElem?_range ht,
              Option.map_some, Option.getD_some, k301LocalAt_fst, stepBndEdgeCount]
        let tr := DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.buildE1MoveTrace sk.K cert.psiMode B0 cutPos w hB3 hCut
          (by
            have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
              rfl hDec hCert
            exact hS.2.2.2.2.1)
          stepEdgeCounts hSecLen hSecSum hStepCnt
        DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring.Skel301ExcisedMatch D hT ha0 sk cert.modeId cert.psiMode 1 hK
          skShift mirror kEar hEar.1 w
          (buildE1StepTrace true (if cert.psiMode == 0 then .off else .cutEp)
            B0 cutPos stepEdgeCounts) tr)

/-- Remaining `D`-dependent geometric glue across all `22` `k3Weighted` sub-boxes. -/
abbrev K3WeightedGeometricGlue : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Weighted)
    (hInBox : extractDomainPoint D ∈ box)
    (e : K3WeightedSubBoxEntry) (_he : e ∈ k3WeightedSubBoxTable)
    (_hEM : ∃ i, entryMatchesBox e i box = true)
    (hIdxLe : ∀ idx ∈ e.shardBundleIdxs, idx < cyclicDPAllPayloads.size)
    (hReal : ∀ idx ∈ e.shardBundleIdxs, checkK3WeightedEntryBundleReal e box idx = true),
    Nonempty (K3WeightedGeoRow D hT box hInBox (k3Weighted_subBox_params hMem).1 e hIdxLe hReal)

/-- Concrete `k3Weighted` dispatch witness covering all `10` cells (`22` sub-boxes),
discharging all static shard, box-parameter, `e1`/`c2`/`psiMode`/`gmc`/`gmt`/`hSkelsK`,
and readiness obligations from `CyclicDP.ShardGuards` + `k3WeightedTable_real_bundles_ok`. -/
theorem k3WeightedWitnesses (hGeo : K3WeightedGeometricGlue) :
    K3WeightedDispatchWitness k3ShardGuards_concrete := by
  intro D hT spec box hMem hInBox
  have hp := k3Weighted_subBox_params hMem
  obtain ⟨e, he, hIdxLe, hReal, hModeBox, hEM⟩ := k3Weighted_entry_for_subBox hMem
  obtain ⟨row⟩ := hGeo D hT hMem hInBox e he hEM hIdxLe hReal
  refine ⟨?_⟩
  cases row with
  | ofClean hMode he1Hi idx hIdxMem data hDec cert hCert skIdx skShift mirror
      hFind hGBounds hNoOrd00 match301 =>
    have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
      rfl hDec hCert
    have hE1Zero : cert.e1Flag = 0 := by simpa [hMode] using hS.2.2.1
    have hC2Zero : cert.c2Flag = 0 := by simpa [hMode] using hS.2.2.2.1
    have hKLo : box.K.lo = (box.K.lo.toNat : Int) := by
      have hpK := (domainPoint_mem_props hInBox).2.2.1
      omega
    have hBoxK : box.K.lo = (box.K.lo.toNat : Int) ∧ box.K.hi = (box.K.lo.toNat : Int) :=
      ⟨hKLo, hS.2.1.symm.trans hKLo⟩
    have hSkelsK : ∀ sk ∈ cert.skels.toList, sk.K = box.K.lo.toNat := by
      intro sk hsk
      have h1 := hS.2.2.2.2.2.1 sk hsk
      simp only [hMode, reduceCtorEq, beq_iff_eq, ↓reduceIte] at h1; omega
    have hGClean := hS.2.2.2.2.2.2.2 hMode
    exact .ofCleanBox he1Hi idx (hIdxLe idx hIdxMem) _ rfl data hDec cert hCert
      hE1Zero hC2Zero hS.1 box.K.lo.toNat hBoxK hSkelsK
      (Or.inl ⟨hS.2.2.2.2.2.2.1.1, hGClean.1⟩) hGClean.2
      skIdx skShift mirror hFind hGBounds hNoOrd00 match301
  | ofSingleCap hMode idx hIdxMem data hDec cert hCert skIdx hSkLt mode =>
    exact .ofAutoMode idx (hIdxLe idx hIdxMem) _ rfl data hDec cert hCert skIdx hSkLt mode
  | ofExcisedEar hMode idx hIdxMem data hDec cert hCert skIdx hSkLt hK skShift mirror
      tCut htCut rCut hrCut hCoreLe hTipBounds hGBounds hNoOrd00 hExcMatch =>
    have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
      rfl hDec hCert
    have hP := domainPoint_mem_props hInBox
    rw [hMode] at hModeBox
    have he1 : singleEarCount D = 1 := by
      have := hP.2.2.2.2.1; omega
    have hq0 : quadCapCount D = 0 := by
      have := hP.2.2.2.2.2.1; omega
    have hB : D.B = cert.B := by
      have := hP.2.1; omega
    have hE1Eq1 : cert.e1Flag = 1 := by simpa [hMode] using hS.2.2.1
    exact .ofExcisedEar he1 hq0 idx (hIdxLe idx hIdxMem) _ rfl data hDec cert hCert
      hE1Eq1 hS.2.2.2.2.1 hB skIdx hSkLt hK skShift mirror
      tCut htCut rCut hrCut hCoreLe hTipBounds hGBounds hNoOrd00 hExcMatch

/-- Exact remaining `D`-dependent geometric/skeleton-routing glue for one `k3Tree`
sub-box row `e ∈ k3TreeSubBoxTable`. All shard checks, `catalogValid`, `physLeaf_onlineSum`,
`globalOracle_ready`, and `box.{m,B,K,d,gCore,gTip,regime}` bounds are discharged concretely
by `CyclicDP.WitnessTables`. -/
structure K3TreeGeoRow
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (box : DomainBox) (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (e : K3TreeSubBoxEntry)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) : Type where
  ptIdx : Nat
  hPtMem : ptIdx ∈ e.ptreeIdxs
  b : PartitionTreeBundle
  hPtDec : decodePartitionTreeBundleFromPayload
    (PartitionTree.ptreePayloads[ptIdx]'(hIdxLe ptIdx hPtMem)) = some b
  hGMax47 : ptIdx = 47 →
    (box.gCore.hi ≤ (b.dom.gMax : Int) ∧ box.gTip.hi ≤ (b.dom.gMax : Int)) ∨
    (D.m = 30 ∧ gReqByB D.B ≤ b.dom.gMax)
  hCat :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hS := k3TreePTreeReal_sound (hReal ptIdx hPtMem) (hIdxLe ptIdx hPtMem) rfl hPtDec
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    checkPTreeCatalogCoversHShell b
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) = true
  hActive :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hS := k3TreePTreeReal_sound (hReal ptIdx hPtMem) (hIdxLe ptIdx hPtMem) rfl hPtDec
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
    ∀ (obs : List LeafObligation),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (lid : Nat) (ob : LeafObligation),
        lid < b.nLeaves → ob ∈ obs → ob.kind = .active lid →
        DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.wordInObligation b.dom hSk.sk hSk.sk.sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ob = true →
        Nonempty (PartitionTreeActiveWitness D hT ha0 b.dom hSk.sk ob hK hSk.shift hSk.mirror
          PartitionTree.physLeafPayloads)
  hCand :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hS := k3TreePTreeReal_sound (hReal ptIdx hPtMem) (hIdxLe ptIdx hPtMem) rfl hPtDec
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
    ∀ (obs : List LeafObligation),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .cand →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        NativeCandDischarge D hT ha0
  hK5 :
    let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    let hK : shellCount D = b.dom.K := by
      have hS := k3TreePTreeReal_sound (hReal ptIdx hPtMem) (hIdxLe ptIdx hPtMem) rfl hPtDec
      have hp := (domainPoint_mem_props hInBox).2.2.1; omega
    let hSk := skelCatalogMatch_of_checkPTreeCoversHShell D hT ha0 hK hCat
    ∀ (obs : List LeafObligation),
      DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs →
      ∀ (ob : LeafObligation) (ws : List (List Nat)),
        ob ∈ obs → ob.kind = .k5 →
        (.wordInSet ws, true) ∈ ob.constraints →
        DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror ∈ ws →
        GlobalOracleK5ShardWitness D hT ha0
          GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads

/-- Remaining `D`-dependent geometric glue across all `20` `k3Tree` sub-boxes. -/
abbrev K3TreeGeometricGlue : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D),
    (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
    ∀ {spec : MultiDeepCellSpec} {box : DomainBox}
      (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
      (hInBox : extractDomainPoint D ∈ box)
      (e : K3TreeSubBoxEntry) (_he : e ∈ k3TreeSubBoxTable)
      (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
      (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true),
      Nonempty (K3TreeGeoRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal)

/-- Concrete `k3Tree` dispatch witness covering all `10` cells (`20` sub-boxes),
discharging all static shard, `catalogValid`, `physLeaf_onlineSum`, `globalOracle_ready`,
and `box.{m,B,K,d,gCore,gTip,regime}` obligations from `CyclicDP.ShardGuards` +
`k3TreeTable_real_ptree_ok`. -/
theorem k3TreeWitnesses (hGeo : K3TreeGeometricGlue) :
    K3TreeDispatchWitness k3ShardGuards_concrete := by
  intro D hT hNoCand spec box hMem hInBox
  obtain ⟨e, he, hIdxLe, hReal⟩ := k3Tree_entry_for_subBox hMem
  obtain ⟨row⟩ := hGeo D hT hNoCand hMem hInBox e he hIdxLe hReal
  have hS := k3TreePTreeReal_sound (hReal row.ptIdx row.hPtMem)
    (hIdxLe row.ptIdx row.hPtMem) rfl row.hPtDec
  exact ⟨{
    ptIdx := row.ptIdx
    hPtIdx := hIdxLe row.ptIdx row.hPtMem
    ptPayload := PartitionTree.ptreePayloads[row.ptIdx]'(hIdxLe row.ptIdx row.hPtMem)
    hPtEq := rfl
    b := row.b
    hPtDec := row.hPtDec
    hBoxN := hS.1
    hBoxB := hS.2.1
    hBoxK := hS.2.2.1
    hBoxD := hS.2.2.2.1
    hBoxGMax := if h47 : row.ptIdx = 47 then row.hGMax47 h47 else Or.inl (hS.2.2.2.2.1 h47)
    hBoxRegime := hS.2.2.2.2.2
    hCat := row.hCat
    hActive := row.hActive
    hCand := row.hCand
    hK5 := row.hK5
  }⟩

/-- Concrete `K3D1DispatchSlice` assembled via `CyclicDP.Dispatch.mkK3D1DispatchSlice`
using `k3ShardGuards_concrete`, `k3WeightedWitnesses`, and `k3TreeWitnesses`.
All remaining hypotheses are explicitly exposed . -/
theorem k3D1DispatchSlice_concrete
    (hK2 : VoronoiK2OnlineUbSound)
    (hK4Side : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D →
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (hC2Le1 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D → doublePocketCount D ≤ 1)
    (d1Payload : Payload)
    (hD1Pay : checkD1Online40RowsPayload d1Payload = true)
    (hK3WGeo : K3WeightedGeometricGlue)
    (hK3TGeo : K3TreeGeometricGlue) :
    K3D1DispatchSlice :=
  mkK3D1DispatchSlice hK2 k3ShardGuards_concrete hK4Side hC2Le1 d1Payload hD1Pay
    (k3WeightedWitnesses hK3WGeo) (k3TreeWitnesses hK3TGeo)

end

end DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
