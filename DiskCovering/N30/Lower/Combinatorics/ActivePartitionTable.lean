module

public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition

@[expose] public section

/-!
Exact `185`-cell active partition table and sub-cell witness catalog for the
`30`-disk residual lower bound, wired into `CoveragePartition`.

Contents:
1. **Six-Bank Live Corpus Registry (`434` bundles)**:
   exact per-bank counts (`221` flow duality, `78` partition trees and physical
   word leaves, `45` cyclic fixed-skeleton DP, `60` two-sector DP, `20`
   geometric obstructions, and `10` single-deep / frontend / `m = 29`
   certificates) with kernel-verified completeness across all `434` entries.
2. **Exact `185`-Cell `actualActivePartitionCerts`**:
   `10` active summary cells and `175` multi-deep (`m = 30, d >= 2`) cells
   (`143` pure flow-duality cells plus `32` multi-kernel cells), expanding
   every flow slice via `flowSliceToDomainBoxes` and tagging every sub-box
   with its actual discharging `WitnessKernel`. Verified by `decide +kernel`
   for alignment (`checkDomainPartitionAligned`), order-independent completeness
   (`checkDomainPartitionComplete`), dispatch tag admissibility
   (`checkDispatchKernelTags`), and bidirectional exactness (`checkBoxUnionExact`).
3. **Sub-Cell Partition Certificates Verified by `decide +kernel`**:
   - Single-deep non-clean `37 ⊔ 17 = 54` exact disjoint row partition.
   - All `23` core-peel flow partitions (`351 = 281 ⊔ 70` core tuples).
   - All `60` two-sector `d = 2` bundles (`a_pairs`, mirror-only exclusions,
     and the `33`-bundle `1,551`-bucket canonical partition across `13` pairs).
   - All `4` `d = 3` coordinate `g_bounds` box partitions (`checkD3GBoundsCover`),
     all `13` clean/ear `d = 3..5` skeleton-range partitions, all `14` physical
     word leaf bundles (`315` pairs), all `20` geometric obstruction bundles
     (`177` certificates covering `335` obstruction leaves), and all `21`
     candidate leaves (`84` embeddings) plus `369` `B = 17, d = 4` leaves.
4. **Master Kernel-Dispatched Export**:
   `no_strict_cover_of_actual_dispatch` and `no_strict_cover_of_actual_certified_cells`
   wiring `actualActivePartitionCerts_complete` directly into `CoveragePartition`.
-/

namespace DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable

open DiskCovering.N30.Root (radius)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition

/-! ### Section 1: Six-Bank Corpus Registry (`434` Live Bundles) -/

/-- Canonical certificate bank identifier across the `434`-bundle corpus. -/
inductive CertBank where
  | flowDuality
  | partitionTree
  | cyclicDP
  | sectorDP
  | globalOracle
  | ringCover
  deriving DecidableEq, Repr

/-- Canonical bundle index within its certificate bank. -/
structure BundleId where
  bank : CertBank
  idx : Nat
  deriving DecidableEq, Repr

/-- Exact number of live formal bundles in each certificate bank. -/
def bankBundleCount : CertBank → Nat
  | .flowDuality => 221
  | .partitionTree => 78
  | .cyclicDP => 45
  | .sectorDP => 60
  | .globalOracle => 20
  | .ringCover => 10

/-- All six certificate banks in canonical order. -/
def allCertBanks : List CertBank :=
  [.flowDuality, .partitionTree, .cyclicDP, .sectorDP, .globalOracle, .ringCover]

/-- Total live formal bundles across all six certificate banks (`434`). -/
def totalLiveBundles : Nat :=
  (allCertBanks.map bankBundleCount).foldl (· + ·) 0

theorem totalLiveBundles_eq_434 : totalLiveBundles = 434 := by
  decide +kernel

/-- Check that a `BundleId` lies strictly within its bank's bounds. -/
def BundleId.inBounds (b : BundleId) : Bool :=
  decide (b.idx < bankBundleCount b.bank)

/-! ### Section 2: Exact `185`-Cell Active Partition Table (`actualActivePartitionCerts`) -/

/-- Exact `10` active summary-cell partition entries (`primaryKernel` + live bundles). -/
structure SummaryCertEntry where
  summaryId : SummaryCellId
  primaryKernel : WitnessKernel
  bundles : List BundleId
  deriving DecidableEq, Repr

/-- Exact flow-duality slice box parameters expanded via `flowSliceToDomainBoxes`. -/
structure K4SliceBoxSpec where
  bundleIdx : Nat
  sliceIdx : Nat
  gMax : Int
  s1GMax : Int
  gThrPrice : Int
  fLo : Int
  fHi : Int
  regimeId : Nat
  deriving DecidableEq, Repr

/-- Exact multi-kernel sub-box specification inside a multi-deep cell. -/
structure MultiSubBoxSpec where
  kernel : WitnessKernel
  gCoreLo : Int
  gCoreHi : Int
  gTipLo : Int
  gTipHi : Int
  fLo : Int
  fHi : Int
  regime : RegimeSet
  bundles : List BundleId
  deriving DecidableEq, Repr

/-- Unified sub-box item inside one of the `175` multi-deep cells. -/
inductive CellSubBoxSpec where
  | k4Slice (s : K4SliceBoxSpec)
  | multi (m : MultiSubBoxSpec)
  deriving DecidableEq, Repr

/-- Expand a `CellSubBoxSpec` inside a parent `MultiDeepCellSpec` into exact
`DomainBox × WitnessKernel` pairs. -/
def CellSubBoxSpec.toSubBoxes (spec : MultiDeepCellSpec) : CellSubBoxSpec → List (DomainBox × WitnessKernel)
  | .k4Slice s =>
      let hasTip : Bool := spec.c1Bucket != .zero
      (flowSliceToDomainBoxes spec.toDomainBox s.gMax s.s1GMax s.gThrPrice s.fLo s.fHi s.regimeId hasTip).map
        (fun bx => (bx, .k4Flow))
  | .multi m =>
      let base := spec.toDomainBox
      let bx : DomainBox := {
        base with
          gCore := ⟨m.gCoreLo, m.gCoreHi⟩
          gTip := ⟨m.gTipLo, m.gTipHi⟩
          f := ⟨m.fLo, m.fHi⟩
          regime := m.regime }
      [(bx, m.kernel)]

/-- Extract all `BundleId` references cited by a `CellSubBoxSpec`. -/
def CellSubBoxSpec.bundles : CellSubBoxSpec → List BundleId
  | .k4Slice s => [⟨.flowDuality, s.bundleIdx⟩]
  | .multi m => m.bundles

/-- Partition record for one of the `175` multi-deep cells (`multiDeepCellSpecs`). -/
structure MultiDeepPartitionEntry where
  primaryKernel : WitnessKernel
  items : List CellSubBoxSpec
  deriving DecidableEq, Repr

/-- Exact `10` active summary-cell certificate entries aligned 1-to-1 with
`CoveragePartition.activeSummaryCells`. -/
def actualSummaryCertSpecs : List SummaryCertEntry := [
  ⟨.m29Outerplanar, .k4Flow, [⟨.flowDuality, 117⟩, ⟨.flowDuality, 118⟩, ⟨.flowDuality, 119⟩, ⟨.flowDuality, 120⟩, ⟨.flowDuality, 121⟩, ⟨.flowDuality, 122⟩, ⟨.flowDuality, 123⟩, ⟨.flowDuality, 124⟩, ⟨.flowDuality, 125⟩, ⟨.flowDuality, 126⟩, ⟨.flowDuality, 127⟩, ⟨.flowDuality, 128⟩, ⟨.flowDuality, 155⟩, ⟨.ringCover, 3⟩, ⟨.ringCover, 4⟩, ⟨.ringCover, 5⟩]⟩,
  ⟨.m29B16K8D5W4, .k4Flow, [⟨.flowDuality, 172⟩]⟩,
  ⟨.topoB151719HConn, .frontend, [⟨.ringCover, 1⟩, ⟨.ringCover, 2⟩, ⟨.ringCover, 6⟩, ⟨.ringCover, 8⟩, ⟨.ringCover, 9⟩, ⟨.flowDuality, 28⟩, ⟨.flowDuality, 29⟩, ⟨.flowDuality, 31⟩, ⟨.flowDuality, 34⟩, ⟨.flowDuality, 38⟩, ⟨.flowDuality, 39⟩, ⟨.flowDuality, 40⟩, ⟨.flowDuality, 41⟩, ⟨.flowDuality, 42⟩, ⟨.flowDuality, 47⟩, ⟨.flowDuality, 48⟩, ⟨.flowDuality, 49⟩, ⟨.flowDuality, 50⟩, ⟨.flowDuality, 56⟩, ⟨.flowDuality, 57⟩, ⟨.flowDuality, 67⟩, ⟨.flowDuality, 68⟩, ⟨.flowDuality, 94⟩, ⟨.flowDuality, 95⟩, ⟨.flowDuality, 96⟩, ⟨.flowDuality, 105⟩, ⟨.flowDuality, 106⟩, ⟨.flowDuality, 107⟩, ⟨.flowDuality, 114⟩, ⟨.flowDuality, 134⟩, ⟨.flowDuality, 135⟩, ⟨.flowDuality, 136⟩, ⟨.flowDuality, 137⟩, ⟨.flowDuality, 143⟩]⟩,
  ⟨.topoB18M3SGe1HConn, .frontend, [⟨.ringCover, 7⟩, ⟨.flowDuality, 76⟩, ⟨.flowDuality, 77⟩, ⟨.flowDuality, 78⟩, ⟨.flowDuality, 79⟩, ⟨.flowDuality, 82⟩, ⟨.flowDuality, 85⟩, ⟨.flowDuality, 86⟩, ⟨.flowDuality, 88⟩, ⟨.flowDuality, 89⟩, ⟨.flowDuality, 90⟩, ⟨.flowDuality, 97⟩, ⟨.flowDuality, 98⟩, ⟨.flowDuality, 99⟩, ⟨.flowDuality, 111⟩, ⟨.flowDuality, 112⟩, ⟨.flowDuality, 138⟩, ⟨.flowDuality, 139⟩, ⟨.flowDuality, 140⟩, ⟨.flowDuality, 141⟩, ⟨.flowDuality, 166⟩, ⟨.flowDuality, 167⟩]⟩,
  ⟨.topoWrittenConsolidation, .frontend, [⟨.ringCover, 6⟩, ⟨.ringCover, 8⟩]⟩,
  ⟨.d1CleanB1516, .oneDeepRing, [⟨.flowDuality, 156⟩]⟩,
  ⟨.d1CleanB1719Main, .oneDeepRing, [⟨.flowDuality, 156⟩]⟩,
  ⟨.d1CleanB1719Missing3, .oneDeepRing, [⟨.ringCover, 0⟩, ⟨.flowDuality, 156⟩]⟩,
  ⟨.d1NoncleanB1719All54, .k4Flow, [⟨.flowDuality, 148⟩, ⟨.flowDuality, 196⟩, ⟨.flowDuality, 197⟩, ⟨.flowDuality, 198⟩, ⟨.flowDuality, 199⟩, ⟨.flowDuality, 200⟩]⟩,
  ⟨.b18E21A1D13, .frontend, [⟨.ringCover, 7⟩]⟩
]

/-- Exact `175` multi-deep cell partition entries aligned 1-to-1 with
`CoveragePartition.multiDeepCellSpecs` (`143` pure flow-duality + `32` multi-kernel). -/
def actualMultiDeepPartitionSpecs : List MultiDeepPartitionEntry := [
  ⟨.k4Flow, [.k4Slice ⟨20, 0, 2, 2, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 0, 2, 2, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 0, 2, 2, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 1, 2, 2, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 1, 2, 2, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 1, 2, 2, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 2, 2, 2, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 2, 2, 2, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 2, 2, 2, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 3, 2, 2, 0, 0, 4, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 3, 2, 2, 0, 0, 4, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 3, 2, 2, 0, 0, 4, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨20, 4, 2, 2, 0, 0, 7, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨15, 0, 3, 0, 0, 0, 0, 0⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [⟨.partitionTree, 26⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨157, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨14, 0, 3, 3, 0, 0, 0, 1⟩, .k4Slice ⟨113, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨159, 0, 3, 3, 3, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 0, 0, 0, 0, RegimeSet.all, [⟨.sectorDP, 8⟩, ⟨.sectorDP, 9⟩, ⟨.sectorDP, 10⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨158, 0, 3, 3, 3, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.sectorDP, 14⟩, ⟨.sectorDP, 15⟩, ⟨.sectorDP, 16⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨110, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Tree, 0, 3, 0, 0, 0, 1, RegimeSet.bhOnly, [⟨.partitionTree, 23⟩, ⟨.partitionTree, 24⟩, ⟨.partitionTree, 25⟩]⟩, .multi ⟨.k3Weighted, 0, 3, 0, 0, 0, 1, RegimeSet.zOnly, [⟨.cyclicDP, 41⟩, ⟨.cyclicDP, 42⟩, ⟨.cyclicDP, 43⟩, ⟨.cyclicDP, 44⟩]⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Weighted, 0, 3, 1, 3, 0, 0, RegimeSet.all, [⟨.flowDuality, 6⟩, ⟨.cyclicDP, 0⟩, ⟨.cyclicDP, 1⟩]⟩, .multi ⟨.k3Weighted, 0, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 0⟩, ⟨.cyclicDP, 2⟩, ⟨.cyclicDP, 3⟩, ⟨.cyclicDP, 4⟩, ⟨.cyclicDP, 5⟩, ⟨.cyclicDP, 6⟩, ⟨.cyclicDP, 7⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨160, 0, 3, 3, 3, 0, 0, 1⟩, .multi ⟨.k3Weighted, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.flowDuality, 8⟩, ⟨.cyclicDP, 17⟩]⟩, .multi ⟨.k3Weighted, 0, 2, 1, 2, 1, 1, RegimeSet.all, [⟨.flowDuality, 9⟩, ⟨.cyclicDP, 19⟩]⟩, .multi ⟨.k3Weighted, 3, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 203⟩, ⟨.cyclicDP, 18⟩]⟩, .multi ⟨.k3Weighted, 0, 2, 3, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 203⟩, ⟨.cyclicDP, 18⟩]⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Weighted, 0, 2, 0, 0, 0, 1, RegimeSet.all, [⟨.flowDuality, 190⟩, ⟨.cyclicDP, 26⟩]⟩, .multi ⟨.k3Weighted, 3, 3, 0, 0, 0, 1, RegimeSet.all, [⟨.flowDuality, 191⟩, ⟨.cyclicDP, 27⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨142, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨30, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Tree, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [⟨.partitionTree, 3⟩, ⟨.partitionTree, 4⟩, ⟨.partitionTree, 5⟩, ⟨.partitionTree, 6⟩, ⟨.partitionTree, 7⟩, ⟨.partitionTree, 8⟩, ⟨.partitionTree, 9⟩, ⟨.partitionTree, 10⟩, ⟨.partitionTree, 11⟩, ⟨.partitionTree, 12⟩, ⟨.partitionTree, 13⟩, ⟨.partitionTree, 14⟩, ⟨.partitionTree, 0⟩, ⟨.partitionTree, 1⟩, ⟨.partitionTree, 2⟩, ⟨.globalOracle, 0⟩, ⟨.globalOracle, 18⟩, ⟨.globalOracle, 19⟩]⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [⟨.partitionTree, 15⟩, ⟨.partitionTree, 16⟩, ⟨.partitionTree, 17⟩, ⟨.partitionTree, 18⟩, ⟨.partitionTree, 19⟩, ⟨.partitionTree, 20⟩, ⟨.partitionTree, 21⟩, ⟨.partitionTree, 22⟩, ⟨.partitionTree, 29⟩, ⟨.partitionTree, 30⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨32, 0, 3, 3, 0, 0, 0, 1⟩, .multi ⟨.k3Tree, 0, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 129⟩, ⟨.partitionTree, 67⟩]⟩, .multi ⟨.k3Tree, 0, 2, 1, 2, 2, 2, RegimeSet.all, [⟨.flowDuality, 133⟩, ⟨.partitionTree, 77⟩, ⟨.partitionTree, 68⟩]⟩, .multi ⟨.k3Tree, 3, 3, 1, 3, 2, 2, RegimeSet.all, [⟨.flowDuality, 161⟩, ⟨.partitionTree, 68⟩]⟩, .multi ⟨.k3Tree, 0, 2, 3, 3, 2, 2, RegimeSet.all, [⟨.flowDuality, 161⟩, ⟨.partitionTree, 68⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨5, 0, 3, 3, 0, 0, 0, 1⟩, .k4Slice ⟨130, 0, 3, 3, 0, 1, 1, 1⟩, .k4Slice ⟨131, 0, 3, 3, 0, 2, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨173, 0, 3, 3, 0, 4, 4, 1⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 3, RegimeSet.bhOnly, [⟨.partitionTree, 27⟩]⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 3, RegimeSet.zOnly, [⟨.partitionTree, 28⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨35, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨35, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨35, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨36, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨36, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨36, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 1, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 1, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 1, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨11, 0, 3, 3, 0, 2, 2, 1⟩, .k4Slice ⟨37, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨12, 0, 3, 3, 0, 2, 2, 1⟩, .k4Slice ⟨37, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨13, 0, 3, 3, 0, 2, 2, 1⟩, .k4Slice ⟨37, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 2, 3, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨33, 2, 3, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨37, 1, 3, 3, 0, 0, 5, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨37, 1, 3, 3, 0, 0, 5, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨37, 1, 3, 3, 0, 0, 5, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨37, 2, 3, 3, 0, 0, 7, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨24, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨24, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨24, 0, 3, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨25, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨25, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨25, 0, 3, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨26, 0, 3, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨26, 0, 3, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨26, 0, 3, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨27, 0, 3, 3, 0, 0, 5, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨51, 0, 4, 3, 4, 0, 0, 1⟩, .k4Slice ⟨52, 0, 4, 3, 3, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 0, 0, 0, 0, RegimeSet.all, [⟨.sectorDP, 36⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨175, 0, 4, 4, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.sectorDP, 0⟩]⟩, .multi ⟨.k3TwoDeep, 3, 3, 1, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 30⟩, ⟨.sectorDP, 33⟩, ⟨.sectorDP, 34⟩, ⟨.sectorDP, 46⟩, ⟨.sectorDP, 48⟩, ⟨.sectorDP, 49⟩, ⟨.sectorDP, 53⟩, ⟨.sectorDP, 55⟩, ⟨.sectorDP, 56⟩]⟩, .multi ⟨.k3TwoDeep, 0, 2, 3, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 30⟩, ⟨.sectorDP, 33⟩, ⟨.sectorDP, 34⟩, ⟨.sectorDP, 46⟩, ⟨.sectorDP, 48⟩, ⟨.sectorDP, 49⟩, ⟨.sectorDP, 53⟩, ⟨.sectorDP, 55⟩, ⟨.sectorDP, 56⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨175, 0, 4, 4, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.sectorDP, 0⟩, ⟨.sectorDP, 1⟩]⟩, .multi ⟨.k3TwoDeep, 3, 3, 1, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 22⟩, ⟨.sectorDP, 23⟩, ⟨.sectorDP, 24⟩, ⟨.sectorDP, 25⟩, ⟨.sectorDP, 26⟩, ⟨.sectorDP, 27⟩, ⟨.sectorDP, 28⟩, ⟨.sectorDP, 29⟩, ⟨.sectorDP, 31⟩, ⟨.sectorDP, 32⟩, ⟨.sectorDP, 37⟩, ⟨.sectorDP, 38⟩, ⟨.sectorDP, 39⟩, ⟨.sectorDP, 40⟩, ⟨.sectorDP, 41⟩, ⟨.sectorDP, 42⟩, ⟨.sectorDP, 43⟩, ⟨.sectorDP, 44⟩, ⟨.sectorDP, 45⟩, ⟨.sectorDP, 47⟩, ⟨.sectorDP, 50⟩, ⟨.sectorDP, 51⟩, ⟨.sectorDP, 52⟩, ⟨.sectorDP, 54⟩]⟩, .multi ⟨.k3TwoDeep, 0, 2, 3, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 22⟩, ⟨.sectorDP, 23⟩, ⟨.sectorDP, 24⟩, ⟨.sectorDP, 25⟩, ⟨.sectorDP, 26⟩, ⟨.sectorDP, 27⟩, ⟨.sectorDP, 28⟩, ⟨.sectorDP, 29⟩, ⟨.sectorDP, 31⟩, ⟨.sectorDP, 32⟩, ⟨.sectorDP, 37⟩, ⟨.sectorDP, 38⟩, ⟨.sectorDP, 39⟩, ⟨.sectorDP, 40⟩, ⟨.sectorDP, 41⟩, ⟨.sectorDP, 42⟩, ⟨.sectorDP, 43⟩, ⟨.sectorDP, 44⟩, ⟨.sectorDP, 45⟩, ⟨.sectorDP, 47⟩, ⟨.sectorDP, 50⟩, ⟨.sectorDP, 51⟩, ⟨.sectorDP, 52⟩, ⟨.sectorDP, 54⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨2, 0, 4, 3, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 0, 0, 0, 0, RegimeSet.all, [⟨.sectorDP, 11⟩, ⟨.sectorDP, 12⟩, ⟨.sectorDP, 13⟩]⟩, .multi ⟨.k3TwoDeep, 3, 3, 0, 0, 0, 0, RegimeSet.all, [⟨.flowDuality, 150⟩, ⟨.sectorDP, 59⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨2, 0, 4, 3, 4, 0, 0, 1⟩, .k4Slice ⟨151, 0, 4, 4, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.sectorDP, 17⟩, ⟨.sectorDP, 18⟩, ⟨.sectorDP, 19⟩]⟩, .multi ⟨.k3TwoDeep, 3, 3, 1, 3, 0, 0, RegimeSet.all, [⟨.flowDuality, 201⟩, ⟨.sectorDP, 57⟩, ⟨.sectorDP, 58⟩]⟩, .multi ⟨.k3TwoDeep, 0, 2, 3, 3, 0, 0, RegimeSet.all, [⟨.flowDuality, 201⟩, ⟨.sectorDP, 57⟩, ⟨.sectorDP, 58⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨2, 0, 4, 3, 4, 0, 0, 1⟩, .k4Slice ⟨3, 0, 3, 3, 0, 0, 0, 1⟩, .k4Slice ⟨206, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Tree, 0, 4, 0, 0, 0, 1, RegimeSet.bhOnly, [⟨.partitionTree, 34⟩, ⟨.partitionTree, 35⟩, ⟨.partitionTree, 36⟩, ⟨.partitionTree, 37⟩, ⟨.partitionTree, 38⟩, ⟨.partitionTree, 39⟩, ⟨.globalOracle, 1⟩, ⟨.globalOracle, 2⟩, ⟨.globalOracle, 3⟩, ⟨.globalOracle, 4⟩, ⟨.globalOracle, 5⟩, ⟨.globalOracle, 6⟩, ⟨.globalOracle, 7⟩, ⟨.globalOracle, 10⟩, ⟨.globalOracle, 15⟩, ⟨.globalOracle, 16⟩]⟩, .multi ⟨.k3Tree, 0, 4, 0, 0, 0, 1, RegimeSet.zOnly, [⟨.partitionTree, 40⟩, ⟨.partitionTree, 41⟩, ⟨.partitionTree, 42⟩, ⟨.partitionTree, 43⟩, ⟨.partitionTree, 44⟩, ⟨.partitionTree, 45⟩, ⟨.partitionTree, 46⟩, ⟨.globalOracle, 8⟩, ⟨.globalOracle, 9⟩, ⟨.globalOracle, 10⟩, ⟨.globalOracle, 11⟩, ⟨.globalOracle, 12⟩, ⟨.globalOracle, 13⟩, ⟨.globalOracle, 14⟩]⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Weighted, 0, 3, 1, 3, 0, 0, RegimeSet.all, [⟨.flowDuality, 7⟩, ⟨.cyclicDP, 8⟩, ⟨.cyclicDP, 9⟩]⟩, .multi ⟨.k3Weighted, 0, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 1⟩, ⟨.cyclicDP, 10⟩, ⟨.cyclicDP, 11⟩, ⟨.cyclicDP, 12⟩, ⟨.cyclicDP, 13⟩, ⟨.cyclicDP, 14⟩, ⟨.cyclicDP, 15⟩, ⟨.cyclicDP, 16⟩]⟩, .multi ⟨.k3Weighted, 4, 4, 1, 4, 0, 1, RegimeSet.all, [⟨.flowDuality, 195⟩, ⟨.cyclicDP, 32⟩, ⟨.cyclicDP, 33⟩, ⟨.cyclicDP, 34⟩, ⟨.cyclicDP, 35⟩, ⟨.cyclicDP, 36⟩, ⟨.cyclicDP, 37⟩, ⟨.cyclicDP, 38⟩, ⟨.cyclicDP, 39⟩]⟩, .multi ⟨.k3Weighted, 0, 3, 4, 4, 0, 1, RegimeSet.all, [⟨.flowDuality, 195⟩, ⟨.cyclicDP, 32⟩, ⟨.cyclicDP, 33⟩, ⟨.cyclicDP, 34⟩, ⟨.cyclicDP, 35⟩, ⟨.cyclicDP, 36⟩, ⟨.cyclicDP, 37⟩, ⟨.cyclicDP, 38⟩, ⟨.cyclicDP, 39⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨146, 0, 2, 2, 0, 0, 0, 1⟩, .k4Slice ⟨153, 0, 3, 3, 3, 0, 0, 1⟩, .k4Slice ⟨195, 0, 4, 4, 4, 0, 1, 1⟩, .multi ⟨.k3Weighted, 0, 2, 1, 2, 1, 1, RegimeSet.all, [⟨.flowDuality, 10⟩, ⟨.cyclicDP, 20⟩]⟩, .multi ⟨.k3Weighted, 3, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 154⟩, ⟨.cyclicDP, 40⟩]⟩, .multi ⟨.k3Weighted, 0, 2, 3, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 154⟩, ⟨.cyclicDP, 40⟩]⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Weighted, 0, 2, 0, 0, 0, 1, RegimeSet.all, [⟨.flowDuality, 192⟩, ⟨.cyclicDP, 28⟩]⟩, .multi ⟨.k3Weighted, 3, 4, 0, 0, 0, 1, RegimeSet.all, [⟨.flowDuality, 193⟩, ⟨.cyclicDP, 29⟩, ⟨.cyclicDP, 30⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨53, 0, 4, 3, 4, 0, 2, 1⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [⟨.partitionTree, 47⟩, ⟨.partitionTree, 48⟩, ⟨.partitionTree, 49⟩, ⟨.partitionTree, 50⟩, ⟨.partitionTree, 52⟩, ⟨.partitionTree, 31⟩, ⟨.partitionTree, 32⟩, ⟨.partitionTree, 33⟩, ⟨.partitionTree, 51⟩, ⟨.partitionTree, 55⟩, ⟨.partitionTree, 73⟩, ⟨.partitionTree, 74⟩, ⟨.partitionTree, 75⟩, ⟨.partitionTree, 76⟩, ⟨.globalOracle, 17⟩]⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [⟨.partitionTree, 53⟩, ⟨.partitionTree, 54⟩, ⟨.partitionTree, 56⟩, ⟨.partitionTree, 55⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨54, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨55, 0, 4, 3, 0, 1, 1, 1⟩, .k4Slice ⟨164, 0, 4, 3, 4, 2, 2, 1⟩, .k4Slice ⟨168, 0, 4, 4, 4, 0, 2, 1⟩, .k4Slice ⟨176, 0, 4, 4, 4, 0, 2, 1⟩, .multi ⟨.k3Tree, 0, 3, 1, 3, 2, 2, RegimeSet.all, [⟨.flowDuality, 132⟩, ⟨.partitionTree, 69⟩, ⟨.partitionTree, 70⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨91, 1, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨58, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨177, 1, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨59, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨177, 1, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨147, 0, 2, 0, 0, 0, 0, 1⟩, .k4Slice ⟨165, 0, 4, 3, 3, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨152, 0, 4, 4, 4, 0, 0, 1⟩, .k4Slice ⟨165, 0, 4, 3, 3, 0, 0, 1⟩, .k4Slice ⟨202, 0, 2, 2, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨152, 0, 4, 4, 4, 0, 0, 1⟩, .k4Slice ⟨165, 0, 4, 3, 3, 0, 0, 1⟩, .k4Slice ⟨202, 0, 2, 2, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3Weighted, 0, 4, 0, 0, 0, 0, RegimeSet.all, [⟨.cyclicDP, 21⟩, ⟨.cyclicDP, 22⟩]⟩, .multi ⟨.k3Weighted, 0, 4, 0, 0, 1, 1, RegimeSet.all, [⟨.cyclicDP, 23⟩, ⟨.cyclicDP, 24⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨179, 0, 4, 4, 4, 0, 1, 1⟩, .k4Slice ⟨183, 0, 4, 3, 0, 0, 0, 1⟩, .multi ⟨.k3Weighted, 0, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.flowDuality, 194⟩, ⟨.cyclicDP, 31⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨60, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨179, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨144, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨144, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨208, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨61, 0, 4, 3, 0, 2, 2, 1⟩, .k4Slice ⟨62, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨63, 0, 4, 3, 0, 0, 2, 1⟩, .k4Slice ⟨92, 1, 4, 3, 0, 0, 2, 1⟩, .k4Slice ⟨177, 2, 4, 4, 4, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨63, 1, 4, 3, 0, 0, 2, 1⟩, .k4Slice ⟨92, 1, 4, 3, 0, 0, 2, 1⟩, .k4Slice ⟨177, 2, 4, 4, 4, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨22, 9, 4, 3, 0, 0, 5, 1⟩]⟩,
  ⟨.frontend, [.multi ⟨.frontend, 0, 4, 0, 0, 0, 0, RegimeSet.all, [⟨.ringCover, 1⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨100, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨180, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨100, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨180, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨162, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨162, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨207, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨162, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨207, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨43, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨101, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨185, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨101, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨185, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨163, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨163, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨209, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨23, 5, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨16, 0, 4, 4, 0, 0, 2, 1⟩, .k4Slice ⟨23, 5, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨16, 0, 4, 4, 0, 0, 2, 1⟩, .k4Slice ⟨23, 5, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨23, 6, 4, 3, 0, 0, 5, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨44, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨44, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨214, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨44, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨214, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨45, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨45, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨217, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨45, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨217, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨46, 0, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨64, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨64, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨215, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨64, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨215, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨65, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨65, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨218, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨65, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨218, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨66, 0, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨102, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨102, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨216, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨102, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨216, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨103, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨103, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨219, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨103, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨219, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨104, 0, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨80, 0, 4, 3, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 3, 0, 0, 0, 0, RegimeSet.all, [⟨.sectorDP, 35⟩]⟩]⟩,
  ⟨.k4Flow, [.multi ⟨.k3TwoDeep, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.sectorDP, 20⟩, ⟨.sectorDP, 21⟩]⟩, .multi ⟨.k3TwoDeep, 3, 4, 1, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 6⟩, ⟨.sectorDP, 7⟩]⟩, .multi ⟨.k3TwoDeep, 0, 2, 3, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 6⟩, ⟨.sectorDP, 7⟩]⟩, .multi ⟨.k3TwoDeep, 0, 4, 4, 4, 0, 0, RegimeSet.all, [⟨.flowDuality, 181⟩, ⟨.sectorDP, 7⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨181, 0, 4, 4, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 1, 2, 0, 0, RegimeSet.all, [⟨.sectorDP, 20⟩, ⟨.sectorDP, 21⟩]⟩, .multi ⟨.k3TwoDeep, 3, 3, 1, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 6⟩]⟩, .multi ⟨.k3TwoDeep, 0, 2, 3, 3, 0, 0, RegimeSet.all, [⟨.sectorDP, 6⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨187, 0, 4, 3, 4, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 3, 0, 0, 0, 0, RegimeSet.all, [⟨.sectorDP, 2⟩, ⟨.sectorDP, 3⟩, ⟨.sectorDP, 4⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨145, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨210, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨81, 0, 4, 3, 4, 0, 0, 1⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 0, RegimeSet.bhOnly, [⟨.partitionTree, 58⟩, ⟨.partitionTree, 59⟩]⟩, .multi ⟨.k3Tree, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [⟨.partitionTree, 64⟩]⟩, .multi ⟨.k3Tree, 0, 4, 0, 0, 1, 1, RegimeSet.bhOnly, [⟨.partitionTree, 57⟩, ⟨.partitionTree, 62⟩, ⟨.partitionTree, 60⟩, ⟨.partitionTree, 61⟩]⟩, .multi ⟨.k3Tree, 0, 4, 0, 0, 1, 1, RegimeSet.zOnly, [⟨.partitionTree, 63⟩, ⟨.partitionTree, 65⟩, ⟨.partitionTree, 66⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨4, 0, 4, 3, 4, 1, 1, 1⟩, .k4Slice ⟨92, 2, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨115, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨176, 1, 4, 4, 4, 0, 1, 1⟩, .multi ⟨.k3Tree, 0, 3, 1, 3, 1, 1, RegimeSet.all, [⟨.partitionTree, 72⟩, ⟨.partitionTree, 71⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨92, 2, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨93, 1, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨116, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨176, 1, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨169, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨170, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨177, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨171, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨177, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨174, 0, 4, 3, 3, 0, 0, 1⟩, .multi ⟨.k3TwoDeep, 0, 2, 0, 0, 0, 0, RegimeSet.all, [⟨.flowDuality, 149⟩, ⟨.sectorDP, 5⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨174, 0, 4, 3, 3, 0, 0, 1⟩, .k4Slice ⟨188, 0, 2, 2, 0, 0, 0, 1⟩, .k4Slice ⟨211, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨83, 0, 4, 3, 0, 0, 0, 1⟩, .multi ⟨.k3Weighted, 0, 4, 0, 0, 1, 1, RegimeSet.all, [⟨.cyclicDP, 25⟩]⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨84, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨182, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨91, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨92, 3, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨182, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨22, 6, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨69, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨108, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨189, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨108, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨189, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨184, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨184, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨212, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨70, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨109, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨186, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨109, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨186, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨23, 4, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨71, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨71, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨204, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨71, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨204, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨178, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨178, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨213, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨72, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨72, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨205, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨72, 0, 4, 3, 0, 0, 1, 1⟩, .k4Slice ⟨205, 0, 4, 4, 4, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨73, 0, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨87, 0, 4, 3, 0, 0, 2, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨74, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨74, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨220, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨74, 0, 4, 3, 0, 0, 0, 1⟩, .k4Slice ⟨220, 0, 4, 4, 4, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨75, 0, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨21, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨17, 0, 4, 4, 0, 0, 0, 1⟩, .k4Slice ⟨21, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨17, 0, 4, 4, 0, 0, 0, 1⟩, .k4Slice ⟨21, 0, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨21, 1, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨22, 10, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨18, 0, 4, 4, 0, 0, 0, 1⟩, .k4Slice ⟨22, 10, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨18, 0, 4, 4, 0, 0, 0, 1⟩, .k4Slice ⟨22, 10, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨22, 7, 4, 3, 0, 0, 1, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨23, 8, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨19, 0, 4, 4, 0, 0, 0, 1⟩, .k4Slice ⟨23, 8, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨19, 0, 4, 4, 0, 0, 0, 1⟩, .k4Slice ⟨23, 8, 4, 3, 0, 0, 0, 1⟩]⟩,
  ⟨.k4Flow, [.k4Slice ⟨23, 7, 4, 3, 0, 0, 1, 1⟩]⟩
]

/-- Concrete `185`-entry active partition certificate list (`10` summary cells
followed by `175` multi-deep cells with exact sub-boxes and discharging kernels). -/
def actualActivePartitionCerts : List CellCertificate :=
  actualSummaryCertSpecs.map (fun s => ⟨.summary s.summaryId, s.primaryKernel, []⟩) ++
  (multiDeepCellSpecs.zip actualMultiDeepPartitionSpecs).map fun (spec, ent) =>
    ⟨.multiDeep spec, ent.primaryKernel, ent.items.flatMap (CellSubBoxSpec.toSubBoxes spec)⟩

/-- Exact bidirectional box-union check across all `175` multi-deep cells. -/
def checkAllMultiDeepBoxesExact (certs : List CellCertificate) : Bool :=
  let mdCerts := certs.drop activeSummaryCells.length
  decide (mdCerts.length = multiDeepCellSpecs.length) &&
  (multiDeepCellSpecs.zip mdCerts).all fun (spec, cert) =>
    decide (cert.cellId = .multiDeep spec) &&
    checkBoxUnionExact spec.toDomainBox (cert.subBoxes.map Prod.fst)

theorem actualActivePartitionCerts_length : actualActivePartitionCerts.length = 185 := by
  decide +kernel

theorem actualActivePartitionCerts_aligned :
    checkDomainPartitionAligned actualActivePartitionCerts = true := by
  decide +kernel

theorem actualActivePartitionCerts_complete :
    checkDomainPartitionComplete actualActivePartitionCerts = true := by
  decide +kernel

theorem actualActivePartitionCerts_tags :
    checkDispatchKernelTags actualActivePartitionCerts = true := by
  decide +kernel

theorem actualActivePartitionCerts_exact_boxes :
    checkAllMultiDeepBoxesExact actualActivePartitionCerts = true := by
  decide +kernel

/-- Check that every live bundle across all `6` banks (`434` bundles) is
referenced by at least one entry of the `185`-cell partition table, and every
referenced `BundleId` is strictly in-bounds. -/
def allReferencedBundles : List BundleId :=
  actualSummaryCertSpecs.flatMap SummaryCertEntry.bundles ++
  actualMultiDeepPartitionSpecs.flatMap (fun ent => ent.items.flatMap CellSubBoxSpec.bundles)

def checkAll434BundlesAccounted : Bool :=
  allReferencedBundles.all BundleId.inBounds &&
  allCertBanks.all fun b =>
    let idxs := (allReferencedBundles.filter (fun x => x.bank == b)).map BundleId.idx
    (List.range (bankBundleCount b)).all fun i => idxs.contains i

theorem all434Bundles_accounted_ok : checkAll434BundlesAccounted = true := by
  decide +kernel

/-! ### Section 3: Exact Single-Deep Non-Clean `37 ⊔ 17 = 54` Partition -/

/-- Exact `8`-tuple combinatorial row key `(B, e1, e2, a, k*, h, c1, c2)` for
single-deep non-clean boundary configurations at `B ∈ {17, 18, 19}`. -/
structure D1NoncleanRowKey where
  B : Nat
  e1 : Nat
  e2 : Nat
  a : Nat
  kStar : Nat
  h : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

/-- Exact `37` single-deep non-clean rows discharged by flow duality. -/
def d1NoncleanFlow37 : List D1NoncleanRowKey := [
  ⟨17,1,0,0,6,6,6,0⟩, ⟨17,0,0,1,7,4,4,0⟩, ⟨17,0,0,1,8,3,3,0⟩, ⟨17,0,0,1,9,2,2,0⟩,
  ⟨17,1,0,0,6,6,4,1⟩, ⟨17,0,0,1,6,5,5,0⟩, ⟨17,1,0,0,7,5,3,1⟩, ⟨17,1,0,0,7,5,5,0⟩,
  ⟨17,1,0,0,8,4,2,1⟩, ⟨17,1,0,0,8,4,4,0⟩, ⟨17,1,0,1,6,5,5,0⟩, ⟨17,1,0,1,7,4,4,0⟩,
  ⟨17,2,0,0,6,6,4,1⟩, ⟨17,2,0,0,7,5,3,1⟩, ⟨18,0,0,1,5,5,5,0⟩, ⟨18,0,0,1,6,4,4,0⟩,
  ⟨18,0,0,1,7,3,3,0⟩, ⟨18,0,0,1,8,2,2,0⟩, ⟨18,1,0,0,5,6,4,1⟩, ⟨18,1,0,0,6,5,3,1⟩,
  ⟨18,1,0,0,6,5,5,0⟩, ⟨18,1,0,0,7,4,2,1⟩, ⟨18,1,0,0,7,4,4,0⟩, ⟨18,1,0,0,8,3,1,1⟩,
  ⟨18,1,0,0,8,3,3,0⟩, ⟨18,2,0,0,5,6,4,1⟩, ⟨18,2,0,0,6,5,3,1⟩, ⟨18,2,0,0,6,5,5,0⟩,
  ⟨18,2,0,0,7,4,2,1⟩, ⟨18,2,0,0,7,4,4,0⟩, ⟨18,2,0,0,8,3,3,0⟩, ⟨19,1,0,0,5,5,5,0⟩,
  ⟨19,1,0,0,6,4,4,0⟩, ⟨19,1,0,0,7,3,3,0⟩, ⟨19,2,0,0,5,5,5,0⟩, ⟨19,2,0,0,6,4,4,0⟩,
  ⟨19,2,0,0,7,3,3,0⟩
]

/-- Exact `17` single-deep non-clean rows discharged by the open-chain bound. -/
def d1NoncleanOpenChain17 : List D1NoncleanRowKey := [
  ⟨17,0,0,1,10,1,1,0⟩, ⟨17,0,0,1,11,0,0,0⟩, ⟨17,1,0,1,8,3,3,0⟩, ⟨17,1,0,1,9,2,2,0⟩,
  ⟨17,1,0,1,10,1,1,0⟩, ⟨17,1,0,1,11,0,0,0⟩, ⟨17,2,0,0,6,6,6,0⟩, ⟨17,2,0,0,7,5,5,0⟩,
  ⟨17,2,0,1,6,5,5,0⟩, ⟨17,2,0,1,7,4,4,0⟩, ⟨17,2,0,1,8,3,3,0⟩, ⟨17,2,0,1,9,2,2,0⟩,
  ⟨17,2,0,1,10,1,1,0⟩, ⟨17,2,0,1,11,0,0,0⟩, ⟨18,0,0,1,9,1,1,0⟩, ⟨18,0,0,1,10,0,0,0⟩,
  ⟨18,2,0,0,8,3,1,1⟩
]

/-- Complete `54`-row single-deep non-clean universe (`37 ⊔ 17 = 54`). -/
def d1NoncleanAll54 : List D1NoncleanRowKey := [
  ⟨17,0,0,1,6,5,5,0⟩, ⟨17,0,0,1,7,4,4,0⟩, ⟨17,0,0,1,8,3,3,0⟩, ⟨17,0,0,1,9,2,2,0⟩,
  ⟨17,0,0,1,10,1,1,0⟩, ⟨17,0,0,1,11,0,0,0⟩, ⟨17,1,0,0,6,6,4,1⟩, ⟨17,1,0,0,6,6,6,0⟩,
  ⟨17,1,0,0,7,5,3,1⟩, ⟨17,1,0,0,7,5,5,0⟩, ⟨17,1,0,0,8,4,2,1⟩, ⟨17,1,0,0,8,4,4,0⟩,
  ⟨17,1,0,1,6,5,5,0⟩, ⟨17,1,0,1,7,4,4,0⟩, ⟨17,1,0,1,8,3,3,0⟩, ⟨17,1,0,1,9,2,2,0⟩,
  ⟨17,1,0,1,10,1,1,0⟩, ⟨17,1,0,1,11,0,0,0⟩, ⟨17,2,0,0,6,6,4,1⟩, ⟨17,2,0,0,6,6,6,0⟩,
  ⟨17,2,0,0,7,5,3,1⟩, ⟨17,2,0,0,7,5,5,0⟩, ⟨17,2,0,1,6,5,5,0⟩, ⟨17,2,0,1,7,4,4,0⟩,
  ⟨17,2,0,1,8,3,3,0⟩, ⟨17,2,0,1,9,2,2,0⟩, ⟨17,2,0,1,10,1,1,0⟩, ⟨17,2,0,1,11,0,0,0⟩,
  ⟨18,0,0,1,5,5,5,0⟩, ⟨18,0,0,1,6,4,4,0⟩, ⟨18,0,0,1,7,3,3,0⟩, ⟨18,0,0,1,8,2,2,0⟩,
  ⟨18,0,0,1,9,1,1,0⟩, ⟨18,0,0,1,10,0,0,0⟩, ⟨18,1,0,0,5,6,4,1⟩, ⟨18,1,0,0,6,5,3,1⟩,
  ⟨18,1,0,0,6,5,5,0⟩, ⟨18,1,0,0,7,4,2,1⟩, ⟨18,1,0,0,7,4,4,0⟩, ⟨18,1,0,0,8,3,1,1⟩,
  ⟨18,1,0,0,8,3,3,0⟩, ⟨18,2,0,0,5,6,4,1⟩, ⟨18,2,0,0,6,5,3,1⟩, ⟨18,2,0,0,6,5,5,0⟩,
  ⟨18,2,0,0,7,4,2,1⟩, ⟨18,2,0,0,7,4,4,0⟩, ⟨18,2,0,0,8,3,1,1⟩, ⟨18,2,0,0,8,3,3,0⟩,
  ⟨19,1,0,0,5,5,5,0⟩, ⟨19,1,0,0,6,4,4,0⟩, ⟨19,1,0,0,7,3,3,0⟩, ⟨19,2,0,0,5,5,5,0⟩,
  ⟨19,2,0,0,6,4,4,0⟩, ⟨19,2,0,0,7,3,3,0⟩
]

theorem d1Nonclean_37_17_partition_ok :
    d1NoncleanAll54.length = 54 ∧
    d1NoncleanFlow37.length = 37 ∧
    d1NoncleanOpenChain17.length = 17 ∧
    checkExactDisjointPeel d1NoncleanAll54 d1NoncleanFlow37 d1NoncleanOpenChain17 = true ∧
    checkDiscretePartitionUnion d1NoncleanAll54 [d1NoncleanFlow37, d1NoncleanOpenChain17] true = true := by
  decide +kernel

/-! ### Section 4: Exact `23` Core-Peel Flow Partitions (`351 = 281 ⊔ 70` Tuples) -/

/-- Exact core-peel flow partition record `(parent = peeled ⊔ excl)` for one
peel-enabled flow-duality bundle. -/
structure CorePeelRecord where
  bundleIdx : Nat
  B : Nat
  K : Nat
  d : Nat
  e1 : Nat
  c2 : Nat
  fLo : Nat
  fHi : Nat
  gMax : Nat
  gThrPrice : Nat
  parentTuples : List (List Nat)
  peeledTuples : List (List Nat)
  exclTuples : List (List Nat)
  deriving DecidableEq, Repr

def corePeelTable : List CorePeelRecord := [
  ⟨0, 16, 11, 3, 0, 0, 1, 1, 3, 0,
    [[0,1,3,6], [0,1,4,5], [0,2,2,6], [0,2,3,5], [0,2,4,4], [0,3,3,4]],
    [[0,1,3,6], [0,1,4,5], [0,2,2,6]],
    [[0,2,3,5], [0,2,4,4], [0,3,3,4]]⟩,
  ⟨1, 17, 10, 3, 0, 0, 1, 1, 3, 0,
    [[0,1,2,6], [0,1,3,5], [0,1,4,4], [0,2,2,5], [0,2,3,4], [0,3,3,3]],
    [[0,1,2,6]],
    [[0,1,3,5], [0,1,4,4], [0,2,2,5], [0,2,3,4], [0,3,3,3]]⟩,
  ⟨6, 16, 11, 3, 0, 0, 0, 0, 3, 0,
    [[1,2,1,7], [1,2,2,6], [1,2,3,5], [1,2,4,4], [1,2,5,3], [1,3,0,7], [1,3,1,6], [1,3,2,5], [1,3,3,4], [1,3,4,3], [1,4,0,6], [1,4,1,5], [1,4,2,4], [1,5,0,5]],
    [[1,2,1,7], [1,2,2,6], [1,2,4,4], [1,2,5,3], [1,3,0,7], [1,3,1,6], [1,3,4,3], [1,4,0,6]],
    [[1,2,3,5], [1,3,2,5], [1,3,3,4], [1,4,1,5], [1,4,2,4], [1,5,0,5]]⟩,
  ⟨7, 17, 10, 3, 0, 0, 0, 0, 3, 0,
    [[1,2,0,7], [1,2,1,6], [1,2,2,5], [1,2,3,4], [1,2,4,3], [1,2,5,2], [1,3,0,6], [1,3,1,5], [1,3,2,4], [1,3,3,3], [1,4,0,5], [1,4,1,4]],
    [[1,2,0,7], [1,2,1,6], [1,2,4,3], [1,2,5,2], [1,3,0,6]],
    [[1,2,2,5], [1,2,3,4], [1,3,1,5], [1,3,2,4], [1,3,3,3], [1,4,0,5], [1,4,1,4]]⟩,
  ⟨8, 16, 11, 3, 0, 0, 0, 0, 2, 0,
    [[1,2,1,3], [1,2,1,4], [1,2,1,5], [1,2,1,6], [1,2,2,3], [1,2,2,4], [1,2,2,5], [1,2,3,3], [1,2,3,4], [1,2,4,3], [1,3,0,3], [1,3,0,4], [1,3,0,5], [1,3,0,6], [1,3,1,3], [1,3,1,4], [1,3,1,5], [1,3,2,3], [1,3,2,4], [1,3,3,3], [1,4,0,4], [1,4,0,5], [1,4,1,4]],
    [[1,2,1,3], [1,2,1,4], [1,2,1,5], [1,2,1,6], [1,2,2,3], [1,2,2,4], [1,2,2,5], [1,2,3,3], [1,2,3,4], [1,2,4,3], [1,3,0,3], [1,3,0,4], [1,3,0,5], [1,3,0,6], [1,3,1,3], [1,3,1,4], [1,3,1,5], [1,3,2,3], [1,3,3,3], [1,4,0,4], [1,4,0,5]],
    [[1,3,2,4], [1,4,1,4]]⟩,
  ⟨9, 16, 11, 3, 0, 0, 1, 1, 2, 0,
    [[0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,4,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,3,3], [0,2,3,4], [0,3,3,3]],
    [[0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,4,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,3,3]],
    [[0,2,3,4], [0,3,3,3]]⟩,
  ⟨10, 17, 10, 3, 0, 0, 1, 1, 2, 0,
    [[0,1,1,4], [0,1,1,5], [0,1,1,6], [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,3,3], [0,1,3,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,3,3]],
    [[0,1,1,4], [0,1,1,5], [0,1,1,6], [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,3,3], [0,1,3,4], [0,2,2,2], [0,2,2,3]],
    [[0,2,2,4], [0,2,3,3]]⟩,
  ⟨129, 16, 10, 4, 0, 0, 1, 1, 3, 0,
    [[2,0,1,2,6], [2,0,1,3,5], [2,0,1,4,4], [2,0,1,5,3], [2,0,2,2,5], [2,0,2,3,4], [2,0,2,4,3], [2,0,2,5,2], [2,0,3,3,3], [2,0,3,4,2], [2,1,1,2,5], [2,1,1,3,4], [2,1,1,4,3], [2,1,2,2,4], [2,1,2,3,3], [2,1,2,4,2], [2,1,3,3,2], [2,2,1,2,4], [2,2,1,3,3], [2,2,2,2,3], [2,2,2,3,2], [2,3,1,2,3], [2,3,2,2,2]],
    [[2,0,1,2,6], [2,0,1,3,5], [2,0,1,4,4], [2,0,1,5,3], [2,0,2,2,5], [2,0,2,4,3], [2,0,2,5,2], [2,0,3,4,2], [2,1,1,2,5], [2,1,1,3,4], [2,1,1,4,3], [2,1,2,4,2], [2,1,3,3,2], [2,2,1,2,4], [2,2,1,3,3], [2,2,2,2,3], [2,2,2,3,2], [2,3,1,2,3], [2,3,2,2,2]],
    [[2,0,2,3,4], [2,0,3,3,3], [2,1,2,2,4], [2,1,2,3,3]]⟩,
  ⟨132, 17, 9, 4, 0, 0, 2, 2, 4, 0,
    [[3,0,1,1,6], [3,0,1,2,5], [3,0,1,3,4], [3,0,1,4,3], [3,0,1,5,2], [3,0,2,0,6], [3,0,2,1,5], [3,0,2,2,4], [3,0,2,3,3], [3,0,2,4,2], [3,0,3,0,5], [3,0,3,1,4], [3,0,3,2,3], [3,0,4,0,4], [3,1,1,1,5], [3,1,1,2,4], [3,1,1,3,3], [3,1,1,4,2], [3,1,1,5,1], [3,1,2,1,4], [3,1,2,2,3], [3,1,2,3,2], [3,1,3,1,3], [3,2,1,2,3], [3,2,1,3,2], [3,2,1,4,1], [3,2,2,2,2], [3,3,1,3,1]],
    [[3,0,1,1,6], [3,0,1,2,5], [3,0,1,3,4], [3,0,1,4,3], [3,0,1,5,2], [3,0,2,0,6], [3,0,2,1,5], [3,0,2,2,4], [3,0,2,3,3], [3,0,2,4,2], [3,0,3,0,5], [3,0,3,1,4], [3,0,4,0,4], [3,1,1,1,5], [3,1,1,2,4], [3,1,1,3,3], [3,1,1,4,2], [3,1,1,5,1], [3,1,2,1,4], [3,1,2,3,2], [3,2,1,3,2], [3,2,1,4,1], [3,3,1,3,1]],
    [[3,0,3,2,3], [3,1,2,2,3], [3,1,3,1,3], [3,2,1,2,3], [3,2,2,2,2]]⟩,
  ⟨133, 16, 10, 4, 0, 0, 2, 2, 3, 0,
    [[3,0,2,1,6], [3,0,2,2,5], [3,0,2,3,4], [3,0,2,4,3], [3,0,2,5,2], [3,0,3,1,5], [3,0,3,2,4], [3,0,3,3,3], [3,0,4,1,4], [3,1,1,1,6], [3,1,1,2,5], [3,1,1,3,4], [3,1,1,4,3], [3,1,1,5,2], [3,1,2,1,5], [3,1,2,2,4], [3,1,2,3,3], [3,1,2,4,2], [3,1,3,1,4], [3,1,3,2,3], [3,2,1,2,4], [3,2,1,3,3], [3,2,1,4,2], [3,2,2,2,3], [3,2,2,3,2], [3,3,1,3,2]],
    [[3,0,2,1,6], [3,0,2,2,5], [3,0,2,3,4], [3,0,2,4,3], [3,0,2,5,2], [3,0,3,1,5], [3,0,4,1,4], [3,1,1,1,6], [3,1,1,2,5], [3,1,1,3,4], [3,1,1,4,3], [3,1,1,5,2], [3,1,2,1,5], [3,1,2,4,2], [3,2,1,4,2], [3,3,1,3,2]],
    [[3,0,3,2,4], [3,0,3,3,3], [3,1,2,2,4], [3,1,2,3,3], [3,1,3,1,4], [3,1,3,2,3], [3,2,1,2,4], [3,2,1,3,3], [3,2,2,2,3], [3,2,2,3,2]]⟩,
  ⟨149, 18, 10, 2, 1, 1, 0, 0, 2, 0,
    [[0,2,6], [0,3,5], [0,4,4]],
    [[0,2,6], [0,3,5]],
    [[0,4,4]]⟩,
  ⟨150, 17, 11, 2, 0, 1, 0, 0, 3, 3,
    [[0,2,7], [0,3,6], [0,4,5]],
    [[0,2,7], [0,3,6]],
    [[0,4,5]]⟩,
  ⟨154, 17, 10, 3, 0, 0, 1, 1, 3, 3,
    [[0,1,1,4], [0,1,1,5], [0,1,1,6], [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,3,3], [0,1,3,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,3,3]],
    [[0,1,1,4], [0,1,1,5], [0,1,1,6], [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,3,3], [0,1,3,4], [0,2,2,2], [0,2,2,3], [0,2,2,4]],
    [[0,2,3,3]]⟩,
  ⟨161, 16, 10, 4, 0, 0, 2, 2, 3, 3,
    [[3,0,2,1,6], [3,0,2,2,5], [3,0,2,3,4], [3,0,2,4,3], [3,0,2,5,2], [3,0,3,1,5], [3,0,3,2,4], [3,0,3,3,3], [3,0,4,1,4], [3,1,1,1,6], [3,1,1,2,5], [3,1,1,3,4], [3,1,1,4,3], [3,1,1,5,2], [3,1,2,1,5], [3,1,2,2,4], [3,1,2,3,3], [3,1,2,4,2], [3,1,3,1,4], [3,1,3,2,3], [3,2,1,2,4], [3,2,1,3,3], [3,2,1,4,2], [3,2,2,2,3], [3,2,2,3,2], [3,3,1,3,2]],
    [[3,0,2,1,6], [3,0,2,2,5], [3,0,2,3,4], [3,0,2,4,3], [3,0,2,5,2], [3,0,3,1,5], [3,0,3,2,4], [3,0,3,3,3], [3,0,4,1,4], [3,1,1,1,6], [3,1,1,2,5], [3,1,1,3,4], [3,1,1,4,3], [3,1,1,5,2], [3,1,2,1,5], [3,1,2,2,4], [3,1,2,3,3], [3,1,2,4,2], [3,1,3,1,4], [3,2,1,2,4], [3,2,1,3,3], [3,2,1,4,2], [3,2,2,3,2], [3,3,1,3,2]],
    [[3,1,3,2,3], [3,2,2,2,3]]⟩,
  ⟨181, 18, 10, 2, 0, 0, 0, 0, 4, 4,
    [[0,2,3], [0,2,4], [0,2,5], [0,2,6], [0,3,3], [0,3,4], [0,3,5], [0,3,6], [0,4,4], [0,4,5]],
    [[0,2,3], [0,2,4], [0,2,5], [0,2,6], [0,3,3], [0,3,4], [0,3,5], [0,3,6], [0,4,4]],
    [[0,4,5]]⟩,
  ⟨190, 16, 11, 3, 0, 1, 0, 1, 2, 0,
    [[0,1,2,6], [0,1,3,5], [0,1,4,4], [0,2,2,5], [0,2,3,4], [0,3,3,3], [1,2,1,6], [1,2,2,5], [1,2,3,4], [1,2,4,3], [1,3,0,6], [1,3,1,5], [1,3,2,4], [1,3,3,3], [1,4,0,5], [1,4,1,4]],
    [[0,1,2,6], [0,1,3,5], [0,1,4,4], [0,2,2,5], [1,2,1,6], [1,2,2,5], [1,2,3,4], [1,2,4,3], [1,3,0,6], [1,3,1,5], [1,3,3,3], [1,4,0,5]],
    [[0,2,3,4], [0,3,3,3], [1,3,2,4], [1,4,1,4]]⟩,
  ⟨191, 16, 11, 3, 0, 1, 0, 1, 3, 3,
    [[0,1,2,6], [0,1,3,5], [0,1,4,4], [0,2,2,5], [0,2,3,4], [0,3,3,3], [1,2,1,6], [1,2,2,5], [1,2,3,4], [1,2,4,3], [1,3,0,6], [1,3,1,5], [1,3,2,4], [1,3,3,3], [1,4,0,5], [1,4,1,4]],
    [[0,1,2,6], [0,1,3,5], [0,1,4,4], [0,2,2,5], [0,2,3,4], [1,2,1,6], [1,2,2,5], [1,2,3,4], [1,2,4,3], [1,3,0,6], [1,3,1,5], [1,3,2,4], [1,3,3,3], [1,4,0,5], [1,4,1,4]],
    [[0,3,3,3]]⟩,
  ⟨192, 17, 10, 3, 0, 1, 0, 1, 2, 0,
    [[0,1,1,6], [0,1,2,5], [0,1,3,4], [0,2,2,4], [0,2,3,3], [1,2,0,6], [1,2,1,5], [1,2,2,4], [1,2,3,3], [1,2,4,2], [1,3,0,5], [1,3,1,4], [1,3,2,3], [1,4,0,4]],
    [[0,1,1,6], [0,1,2,5], [1,2,0,6], [1,2,1,5], [1,2,2,4], [1,2,3,3], [1,2,4,2], [1,3,0,5], [1,3,1,4], [1,3,2,3], [1,4,0,4]],
    [[0,1,3,4], [0,2,2,4], [0,2,3,3]]⟩,
  ⟨193, 17, 10, 3, 0, 1, 0, 1, 4, 3,
    [[0,1,1,6], [0,1,2,5], [0,1,3,4], [0,2,2,4], [0,2,3,3], [1,2,0,6], [1,2,1,5], [1,2,2,4], [1,2,3,3], [1,2,4,2], [1,3,0,5], [1,3,1,4], [1,3,2,3], [1,4,0,4]],
    [[0,1,1,6], [0,1,2,5], [0,1,3,4], [1,2,0,6], [1,2,1,5], [1,2,2,4], [1,2,3,3], [1,2,4,2], [1,3,0,5], [1,3,1,4], [1,3,2,3], [1,4,0,4]],
    [[0,2,2,4], [0,2,3,3]]⟩,
  ⟨194, 17, 10, 3, 1, 0, 1, 1, 4, 0,
    [[0,1,3,5], [0,1,4,4], [0,2,2,5], [0,2,3,4], [0,3,3,3]],
    [[0,1,3,5], [0,1,4,4], [0,2,2,5]],
    [[0,2,3,4], [0,3,3,3]]⟩,
  ⟨195, 17, 10, 3, 0, 0, 0, 1, 4, 4,
    [[0,1,1,4], [0,1,1,5], [0,1,1,6], [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,4,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,3,3], [0,2,3,4], [0,3,3,3], [1,2,0,4], [1,2,0,5], [1,2,0,6], [1,2,0,7], [1,2,1,3], [1,2,1,4], [1,2,1,5], [1,2,1,6], [1,2,2,2], [1,2,2,3], [1,2,2,4], [1,2,2,5], [1,2,3,2], [1,2,3,3], [1,2,3,4], [1,2,4,2], [1,2,4,3], [1,2,5,2], [1,3,0,3], [1,3,0,4], [1,3,0,5], [1,3,0,6], [1,3,1,3], [1,3,1,4], [1,3,1,5], [1,3,2,3], [1,3,2,4], [1,3,3,3], [1,4,0,4], [1,4,0,5], [1,4,1,4]],
    [[0,1,1,4], [0,1,1,5], [0,1,1,6], [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,4,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,3,3], [1,2,0,4], [1,2,0,5], [1,2,0,6], [1,2,0,7], [1,2,1,3], [1,2,1,4], [1,2,1,5], [1,2,1,6], [1,2,2,2], [1,2,2,3], [1,2,2,4], [1,2,2,5], [1,2,3,2], [1,2,3,3], [1,2,3,4], [1,2,4,2], [1,2,4,3], [1,2,5,2], [1,3,0,3], [1,3,0,4], [1,3,0,5], [1,3,0,6], [1,3,1,3], [1,3,1,4], [1,3,1,5], [1,3,2,3], [1,3,2,4], [1,3,3,3], [1,4,0,4], [1,4,0,5]],
    [[0,2,3,4], [0,3,3,3], [1,4,1,4]]⟩,
  ⟨201, 17, 11, 2, 0, 1, 0, 0, 3, 3,
    [[0,2,6], [0,3,5], [0,4,4]],
    [[0,2,6]],
    [[0,3,5], [0,4,4]]⟩,
  ⟨203, 16, 11, 3, 0, 0, 1, 1, 3, 3,
    [[0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,4,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,3,3], [0,2,3,4], [0,3,3,3]],
    [[0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,4,4], [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,3,3], [0,2,3,4]],
    [[0,3,3,3]]⟩
]

theorem all23_corePeel_disjoint_ok :
    corePeelTable.length = 23 ∧
    (corePeelTable.map (fun r => r.parentTuples.length)).foldl (· + ·) 0 = 351 ∧
    (corePeelTable.map (fun r => r.peeledTuples.length)).foldl (· + ·) 0 = 281 ∧
    (corePeelTable.map (fun r => r.exclTuples.length)).foldl (· + ·) 0 = 70 ∧
    corePeelTable.all (fun r =>
      checkExactDisjointPeel r.parentTuples r.peeledTuples r.exclTuples &&
      checkPeelPartition r.parentTuples r.exclTuples [r.exclTuples]) = true := by
  decide +kernel

/-! ### Section 5: Exact `60` Two-Sector `d = 2` Bundles, `a_pairs`, Mirror Exclusions & `1,551`-Bucket Split -/

/-- Exact metadata for one of the `60` two-sector `d = 2` DP bundles. -/
structure D2BundleSpec where
  bundleIdx : Nat
  B : Nat
  K : Nat
  e1 : Nat
  gMax : Nat
  s1GMax : Nat
  gMinMax : Nat
  allowC4 : Nat
  allowC6 : Nat
  aPairs : List (Nat × Nat)
  nBuckets : Nat
  nExcl : Nat
  nonMirExcl : Nat
  isMirrorOnlyExcl : Bool
  isCanonicalSplit : Bool
  deriving DecidableEq, Repr

def d2BundleTable : List D2BundleSpec := [
  ⟨0, 17, 11, 0, 2, 2, 0, 1, 0, [(2,4), (2,5), (2,6), (2,7), (3,3), (3,4), (3,5), (3,6), (3,7), (4,4), (4,6), (4,7), (5,5), (5,6)], 766, 0, 0, false, false⟩,
  ⟨1, 17, 11, 0, 2, 2, 0, 1, 0, [(4,5)], 72, 0, 0, false, false⟩,
  ⟨2, 18, 10, 0, 3, 3, 0, 0, 1, [(2,6)], 160, 0, 0, false, false⟩,
  ⟨3, 18, 10, 0, 3, 3, 0, 0, 1, [(3,5)], 208, 0, 0, false, false⟩,
  ⟨4, 18, 10, 0, 3, 3, 0, 0, 1, [(4,4)], 120, 0, 0, false, false⟩,
  ⟨5, 18, 10, 1, 2, 2, 0, 0, 1, [(4,4)], 18, 0, 0, false, false⟩,
  ⟨6, 18, 10, 0, 4, 3, 3, 1, 0, [(2,3), (2,4), (2,5), (2,6), (2,7), (3,3), (3,4), (3,5), (3,6), (3,7), (4,4), (4,6), (5,5)], 3438, 0, 0, false, false⟩,
  ⟨7, 18, 10, 0, 4, 4, 3, 1, 0, [(4,5)], 371, 0, 0, false, false⟩,
  ⟨8, 16, 12, 0, 2, 2, 0, 0, 1, [(3,7)], 54, 27, 0, true, false⟩,
  ⟨9, 16, 12, 0, 2, 2, 0, 0, 1, [(4,6)], 63, 32, 0, true, false⟩,
  ⟨10, 16, 12, 0, 2, 2, 0, 0, 1, [(5,5)], 51, 0, 0, false, false⟩,
  ⟨11, 17, 11, 0, 2, 2, 0, 0, 1, [(2,7)], 38, 20, 0, true, false⟩,
  ⟨12, 17, 11, 0, 2, 2, 0, 0, 1, [(3,6)], 44, 23, 0, true, false⟩,
  ⟨13, 17, 11, 0, 2, 2, 0, 0, 1, [(4,5)], 45, 23, 0, true, false⟩,
  ⟨14, 16, 12, 0, 2, 2, 0, 1, 1, [(2,7)], 54, 27, 0, true, false⟩,
  ⟨15, 16, 12, 0, 2, 2, 0, 1, 1, [(3,6)], 66, 33, 0, true, false⟩,
  ⟨16, 16, 12, 0, 2, 2, 0, 1, 1, [(4,5)], 75, 38, 0, true, false⟩,
  ⟨17, 17, 11, 0, 2, 2, 0, 1, 1, [(2,6)], 53, 27, 0, true, false⟩,
  ⟨18, 17, 11, 0, 2, 2, 0, 1, 1, [(3,5)], 59, 30, 0, true, false⟩,
  ⟨19, 17, 11, 0, 2, 2, 0, 1, 1, [(4,4)], 45, 0, 0, false, false⟩,
  ⟨20, 18, 10, 0, 2, 2, 0, 1, 1, [(2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (3,3), (3,4), (3,5), (3,6), (3,7)], 309, 0, 0, false, false⟩,
  ⟨21, 18, 10, 0, 2, 2, 0, 1, 1, [(4,4), (4,5), (4,6), (5,5)], 50, 0, 0, false, false⟩,
  ⟨22, 17, 11, 0, 3, 3, 3, 1, 0, [(2,4)], 75, 85, 44, false, true⟩,
  ⟨23, 17, 11, 0, 3, 3, 3, 1, 0, [(2,5)], 80, 80, 36, false, true⟩,
  ⟨24, 17, 11, 0, 3, 3, 3, 1, 0, [(2,6)], 80, 80, 36, false, true⟩,
  ⟨25, 17, 11, 0, 3, 3, 3, 1, 0, [(2,7)], 43, 117, 92, false, true⟩,
  ⟨26, 17, 11, 0, 3, 3, 3, 1, 0, [(3,3)], 76, 40, 40, false, true⟩,
  ⟨27, 17, 11, 0, 3, 3, 3, 1, 0, [(3,4)], 111, 125, 64, false, true⟩,
  ⟨28, 17, 11, 0, 3, 3, 3, 1, 0, [(3,5)], 106, 130, 70, false, true⟩,
  ⟨29, 17, 11, 0, 3, 3, 3, 1, 0, [(3,6)], 53, 154, 123, false, true⟩,
  ⟨30, 17, 11, 0, 3, 3, 3, 1, 0, [(3,7)], 23, 137, 128, false, true⟩,
  ⟨31, 17, 11, 0, 3, 3, 3, 1, 0, [(4,4)], 86, 34, 34, false, true⟩,
  ⟨32, 17, 11, 0, 3, 3, 3, 1, 0, [(4,5)], 65, 171, 136, false, true⟩,
  ⟨33, 17, 11, 0, 3, 3, 3, 1, 0, [(4,6)], 38, 169, 152, false, true⟩,
  ⟨34, 17, 11, 0, 3, 3, 3, 1, 0, [(5,5)], 39, 77, 77, false, true⟩,
  ⟨35, 18, 10, 0, 4, 4, 0, 0, 0, [(4,6), (5,5)], 507, 0, 0, false, false⟩,
  ⟨36, 17, 11, 0, 2, 2, 0, 0, 0, [(2,9), (3,8), (4,7), (5,6)], 133, 0, 0, false, false⟩,
  ⟨37, 17, 11, 0, 3, 3, 3, 1, 0, [(2,4)], 25, 135, 116, false, true⟩,
  ⟨38, 17, 11, 0, 3, 3, 3, 1, 0, [(2,5)], 20, 140, 124, false, true⟩,
  ⟨39, 17, 11, 0, 3, 3, 3, 1, 0, [(2,6)], 20, 140, 124, false, true⟩,
  ⟨40, 17, 11, 0, 3, 3, 3, 1, 0, [(3,3)], 40, 76, 76, false, true⟩,
  ⟨41, 17, 11, 0, 3, 3, 3, 1, 0, [(3,4)], 36, 200, 172, false, true⟩,
  ⟨42, 17, 11, 0, 3, 3, 3, 1, 0, [(4,4)], 34, 86, 86, false, true⟩,
  ⟨43, 17, 11, 0, 3, 3, 3, 1, 0, [(2,7)], 13, 147, 137, false, true⟩,
  ⟨44, 17, 11, 0, 3, 3, 3, 1, 0, [(3,5)], 36, 200, 172, false, true⟩,
  ⟨45, 17, 11, 0, 3, 3, 3, 1, 0, [(3,6)], 27, 180, 158, false, true⟩,
  ⟨46, 17, 11, 0, 3, 3, 3, 1, 0, [(3,7)], 10, 150, 143, false, true⟩,
  ⟨47, 17, 11, 0, 3, 3, 3, 1, 0, [(4,5)], 33, 203, 177, false, true⟩,
  ⟨48, 17, 11, 0, 3, 3, 3, 1, 0, [(4,6)], 20, 187, 172, false, true⟩,
  ⟨49, 17, 11, 0, 3, 3, 3, 1, 0, [(5,5)], 25, 91, 91, false, true⟩,
  ⟨50, 17, 11, 0, 3, 3, 3, 1, 0, [(2,7)], 44, 116, 91, false, true⟩,
  ⟨51, 17, 11, 0, 3, 3, 3, 1, 0, [(3,5)], 5, 231, 230, false, true⟩,
  ⟨52, 17, 11, 0, 3, 3, 3, 1, 0, [(3,6)], 49, 158, 133, false, true⟩,
  ⟨53, 17, 11, 0, 3, 3, 3, 1, 0, [(3,7)], 67, 93, 49, false, true⟩,
  ⟨54, 17, 11, 0, 3, 3, 3, 1, 0, [(4,5)], 49, 187, 159, false, true⟩,
  ⟨55, 17, 11, 0, 3, 3, 3, 1, 0, [(4,6)], 71, 136, 90, false, true⟩,
  ⟨56, 17, 11, 0, 3, 3, 3, 1, 0, [(5,5)], 52, 64, 64, false, true⟩,
  ⟨57, 17, 11, 0, 3, 3, 3, 1, 1, [(3,5)], 147, 89, 0, true, false⟩,
  ⟨58, 17, 11, 0, 3, 3, 3, 1, 1, [(4,4)], 120, 0, 0, false, false⟩,
  ⟨59, 17, 11, 0, 3, 3, 3, 0, 1, [(4,5)], 147, 89, 0, true, false⟩
]

/-- Feasibility test for placing `e` pocket tips on a sector of `a` core edges. -/
def sectorEarFeasible (e a allowC4 allowC6 : Nat) : Bool :=
  let maxN6 := if allowC6 != 0 then e / 2 else 0
  (List.range (maxN6 + 1)).any fun n6 =>
    let rem := e - 2 * n6
    (rem == 0 || allowC4 != 0) && decide (n6 + rem ≤ a)

/-- Exact `d = 2` bucket enumerator for `z_mode = 1` matching the two-sector DP. -/
def enumerateD2Buckets (aPairs : List (Nat × Nat)) (B gMaxCore gMaxTip gMinMax allowC4 allowC6 e1Flag : Nat) :
    List D2Bucket :=
  let B0 := B - e1Flag
  let KTotal := 30 - B - 2
  aPairs.flatMap fun (a0, a1) =>
    let eTot := KTotal - a0 - a1
    (List.range (gMaxCore + 1)).flatMap fun gX =>
      (List.range (gMaxCore + 1)).flatMap fun gY =>
        if gX > gY && a0 == a1 then []
        else if B0 < gX + gY then []
        else
          let rem := B0 - gX - gY
          (List.range (rem + 1)).filterMap fun L0 =>
            let L1 := rem - L0
            if a0 == a1 && gX == gY && L0 > L1 then none
            else
              let ok := (List.range (eTot + 1)).any fun e0 =>
                let e1v := eTot - e0
                sectorEarFeasible e0 a0 allowC4 allowC6 &&
                sectorEarFeasible e1v a1 allowC4 allowC6 &&
                decide (L0 ≤ (a0 - 1) * gMaxCore + e0 * gMaxTip) &&
                decide (L1 ≤ (a1 - 1) * gMaxCore + e1v * gMaxTip) &&
                (decide (gMinMax == 0) || decide (gMinMax ≤ gX) || decide (gMinMax ≤ gY) ||
                  (decide (2 ≤ a0) && decide (gMinMax ≤ L0) && decide (gMinMax ≤ gMaxCore)) ||
                  (decide (2 ≤ a1) && decide (gMinMax ≤ L1) && decide (gMinMax ≤ gMaxCore)) ||
                  (decide (1 ≤ e0) && decide (gMinMax ≤ L0) && decide (gMinMax ≤ gMaxTip)) ||
                  (decide (1 ≤ e1v) && decide (gMinMax ≤ L1) && decide (gMinMax ≤ gMaxTip)))
              if ok then some ⟨a0, a1, L0, L1, gX, gY⟩ else none

/-- Check that a `d = 2` mirror-only bundle's exact `enumerateD2Buckets` universe
splits cleanly into canonical (`gX ≤ gY`) covered buckets and strict-mirror
excluded buckets (`gX > gY`), with exact counts matching `nBuckets` and `nExcl`. -/
def checkD2MirrorBundleCounts (e : D2BundleSpec) : Bool :=
  let req := enumerateD2Buckets e.aPairs e.B e.gMax e.s1GMax e.gMinMax e.allowC4 e.allowC6 e.e1
  let cov := req.filter D2Bucket.isCanonical
  let exc := req.filter (fun b => !b.isCanonical)
  decide (cov.length = e.nBuckets) && decide (exc.length = e.nExcl) &&
  decide (cov.length + exc.length = req.length)

/-- Exact `13`-pair canonical-bucket ownership partition for the `33`
`B = 17, d = 2, g = 3, c1 ≥ 1` split bundles (`1,551` canonical buckets). -/
structure D2SplitPairPartition where
  a0 : Nat
  a1 : Nat
  canonCount : Nat
  bundleIdxs : List Nat
  expectedCounts : List Nat
  owners : List Nat
  deriving DecidableEq, Repr

def d2Split33Table : List D2SplitPairPartition := [
  ⟨2, 4, 100, [22,37], [75,25], [0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1]⟩,
  ⟨2, 5, 100, [23,38], [80,20], [0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1]⟩,
  ⟨2, 6, 100, [24,39], [80,20], [0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1]⟩,
  ⟨2, 7, 100, [25,43,50], [43,13,44], [0,0,0,2,1,0,0,0,0,1,0,0,2,2,2,0,2,0,0,2,0,0,2,2,2,2,2,0,2,2,0,0,2,2,2,2,2,2,2,2,0,0,0,2,2,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,0,1,0,2,2,2,2,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1]⟩,
  ⟨3, 3, 116, [26,40], [76,40], [0,0,0,0,1,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,1,1,0,0,1,0,1,1,0,1,0,1,1,1,0,1,1,1,1]⟩,
  ⟨3, 4, 147, [27,41], [111,36], [0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,1,0,1,1,0,0,1,0,1,0,1,1,1,0,1,0,1,1,1,0,1,1]⟩,
  ⟨3, 5, 147, [28,44,51], [106,36,5], [0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,0,0,0,2,2,0,0,0,0,1,0,0,0,0,2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,1,0,1,1,0,0,1,0,1,0,1,1,1,0,1,0,1,1,1,0,1,1]⟩,
  ⟨3, 6, 129, [29,45,52], [53,27,49], [0,0,0,0,1,0,1,0,1,1,0,0,0,2,1,2,2,0,1,1,0,0,0,2,1,2,2,2,2,1,0,0,0,2,1,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,0,1,0,2,2,2,2,0,0,0,0,1,0,1,0,1,2,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,1,0,1,1]⟩,
  ⟨3, 7, 100, [30,46,53], [23,10,67], [0,0,0,2,1,0,1,0,1,1,0,2,2,2,2,2,2,2,2,1,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,0,0,0,1,0,2,2,2,2,0,0,0,0,1,0,1,0,1,1]⟩,
  ⟨4, 4, 120, [31,42], [86,34], [0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,1,1,1,0,1,1,1,1,1]⟩,
  ⟨4, 5, 147, [32,47,54], [65,33,49], [0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,0,1,0,1,1,0,0,0,0,1,2,0,2,2,1,0,0,0,0,1,2,2,2,2,2,0,0,0,0,1,2,2,2,2,2,0,0,0,0,2,2,2,2,2,2,0,0,0,2,2,2,2,2,2,2,0,0,0,2,2,2,2,2,2,2,0,0,0,2,1,2,2,2,2,2,0,0,0,0,1,2,2,2,2,2,0,0,0,0,1,0,2,2,2,2,0,0,0,1,0,1,0,1,2,0,0,1,0,1,0,1,1,1,0,1,0,1,1,1,0,1,1]⟩,
  ⟨4, 6, 129, [33,48,55], [38,20,71], [0,0,0,0,1,0,1,0,1,1,0,0,0,2,1,0,1,0,1,1,0,2,2,2,2,2,1,2,1,1,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,0,0,2,2,2,2,2,2,2,0,0,0,0,1,0,2,0,2,2,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,1,0,1,1]⟩,
  ⟨5, 5, 116, [34,49,56], [39,25,52], [0,0,0,0,1,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,1,0,0,0,2,1,2,1,0,1,1,0,0,2,2,2,2,2,2,2,1,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,0,2,2,2,2,2,2,0,2,2,2,2,2,0,0,2,2,2,2,0,0,1,2,2,2,0,0,1,0,1,2,0,1,0,1,1,1,0,1,1,1,1]⟩
]

/-- Canonical `d = 2` buckets sorted lexicographically by `(L0, L1, gX, gY)`, matching
the exact index order of `d2Split33Table.owners`. -/
def enumCanonByL (a0 a1 : Nat) : List D2Bucket :=
  ((enumerateD2Buckets [(a0, a1)] 17 3 3 3 1 0 0).filter D2Bucket.isCanonical).mergeSort fun a b =>
    if a.L0 != b.L0 then a.L0 < b.L0
    else if a.L1 != b.L1 then a.L1 < b.L1
    else if a.gX != b.gX then a.gX < b.gX
    else a.gY ≤ b.gY

theorem enumCanonByL_perm (a0 a1 : Nat) :
    List.Perm (enumCanonByL a0 a1)
      ((enumerateD2Buckets [(a0, a1)] 17 3 3 3 1 0 0).filter D2Bucket.isCanonical) :=
  List.mergeSort_perm _ _

/-- Check linear-time exactness of a `D2SplitPairPartition`:
`owners.length = canonCount`, every owner index is in-range, and the exact
per-bundle bucket counts match the `33` live bundles. -/
def checkD2SplitPairExact (sp : D2SplitPairPartition) : Bool :=
  let nParts := sp.bundleIdxs.length
  let reqCanon := (enumerateD2Buckets [(sp.a0, sp.a1)] 17 3 3 3 1 0 0).filter D2Bucket.isCanonical
  decide (reqCanon.length = sp.canonCount) &&
  decide (sp.owners.length = sp.canonCount) &&
  decide (sp.expectedCounts.length = nParts) &&
  sp.owners.all (fun o => decide (o < nParts)) &&
  (List.range nParts).all fun p =>
    decide ((sp.owners.filter (fun o => o == p)).length = sp.expectedCounts.getD p 0) &&
    match d2BundleTable[sp.bundleIdxs.getD p 0]? with
    | none => false
    | some b => decide (b.nBuckets = sp.expectedCounts.getD p 0)

/-- Verify exact `d = 2` pair coverage across all `d = 2` multi-bundle cells. -/
def checkD2LegalPairPartitions : Bool :=
  checkDiscretePartitionUnion [(3,7),(4,6),(5,5)] [[(3,7)],[(4,6)],[(5,5)]] true &&
  checkDiscretePartitionUnion [(2,7),(3,6),(4,5)] [[(2,7)],[(3,6)],[(4,5)]] true &&
  checkDiscretePartitionUnion [(2,6),(3,5),(4,4)] [[(2,6)],[(3,5)],[(4,4)]] true &&
  checkDiscretePartitionUnion [(2,6),(3,5),(4,4)] [[(2,6),(3,5)],[(4,4)]] true &&
  checkDiscretePartitionUnion [(2,9),(3,8),(4,7),(5,6)] [[(2,9),(3,8),(4,7),(5,6)]] true &&
  checkDiscretePartitionUnion [(4,6),(5,5)] [[(4,6),(5,5)]] true &&
  checkDiscretePartitionUnion
    [(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),(4,4),(4,5),(4,6),(5,5)]
    (d2Split33Table.map fun sp => [(sp.a0, sp.a1)]) true

theorem d2BundleTable_summary_ok :
    d2BundleTable.length = 60 ∧
    (d2BundleTable.filter (fun e => !e.isCanonicalSplit && !e.isMirrorOnlyExcl)).length = 15 ∧
    (d2BundleTable.filter D2BundleSpec.isMirrorOnlyExcl).length = 12 ∧
    (d2BundleTable.filter D2BundleSpec.isCanonicalSplit).length = 33 ∧
    (d2BundleTable.filter (fun e => !e.isCanonicalSplit)).all (fun e => e.nonMirExcl == 0) = true ∧
    checkD2LegalPairPartitions = true := by
  decide +kernel

theorem d2Mirror12_exact_counts_ok :
    (d2BundleTable.filter D2BundleSpec.isMirrorOnlyExcl).all checkD2MirrorBundleCounts = true := by
  decide +kernel

theorem d2Split33_1551_exact_ok :
    d2Split33Table.length = 13 ∧
    (d2Split33Table.map (fun sp => sp.bundleIdxs.length)).foldl (· + ·) 0 = 33 ∧
    (d2Split33Table.map D2SplitPairPartition.canonCount).foldl (· + ·) 0 = 1551 ∧
    d2Split33Table.all checkD2SplitPairExact = true := by
  decide +kernel

/-- Check symmetric mirror coverage (`checkD2BucketSymCover`) on a mirror-only
`d = 2` bundle whose covered set is `gX ≤ gY` and excluded set is `gX > gY`. -/
def checkD2MirrorBundleSymCover (e : D2BundleSpec) : Bool :=
  let req := enumerateD2Buckets e.aPairs e.B e.gMax e.s1GMax e.gMinMax e.allowC4 e.allowC6 e.e1
  checkD2BucketSymCover req (req.filter D2Bucket.isCanonical) (req.filter (fun b => !b.isCanonical))

theorem d2Mirror12_symCover_all_ok :
    (d2BundleTable.filter D2BundleSpec.isMirrorOnlyExcl).all checkD2MirrorBundleSymCover = true := by
  decide +kernel

/-- Partition a list by an aligned owner-index vector: bucket `i` goes to part `owners[i]`. -/
def selectOwned {α : Type} (xs : List α) (owners : List Nat) (partIdx : Nat) : List α :=
  (xs.zip owners).filterMap fun (x, o) => if o == partIdx then some x else none

private theorem mem_selectOwned_of_getElem {α : Type} : ∀ (xs : List α) (os : List Nat) (i : Nat),
    (hlen : xs.length = os.length) → ∀ (hi : i < xs.length),
    xs[i] ∈ selectOwned xs os (os[i]'(by omega))
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, hlen, _ => nomatch hlen
  | [], _ :: _, _, hlen, _ => nomatch hlen
  | x :: xs, o :: os, 0, _, _ => by
      simp [selectOwned]
  | x :: xs, o :: os, i + 1, hlen, hi => by
      have hlen' : xs.length = os.length := by simpa using hlen
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have ih := mem_selectOwned_of_getElem xs os i hlen' hi'
      unfold selectOwned
      simp only [List.zip_cons_cons, List.filterMap_cons]
      split
      · exact ih
      · exact List.mem_cons_of_mem _ ih

/-- Distinct elements belong to at most one part under `selectOwned`. -/
theorem selectOwned_unique {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (os : List Nat) (p₁ p₂ : Nat) (x : α),
    xs.Nodup → x ∈ selectOwned xs os p₁ → x ∈ selectOwned xs os p₂ → p₁ = p₂
  | [], _, _, _, _, _, h1, _ => by simp [selectOwned] at h1
  | _, [], _, _, _, _, h1, _ => by simp [selectOwned] at h1
  | a :: xs, o :: os, p₁, p₂, x, hnd, h1, h2 => by
      rw [List.nodup_cons] at hnd
      have hsub : ∀ p y, y ∈ selectOwned xs os p → y ∈ xs := by
        intro p y hy
        simp only [selectOwned, List.mem_filterMap] at hy
        rcases hy with ⟨⟨z, oz⟩, hz, hopt⟩
        by_cases hpeq : (oz == p) = true
        · simp only [hpeq, ↓reduceIte, Option.some.injEq] at hopt
          subst hopt
          exact (List.of_mem_zip hz).1
        · simp [hpeq] at hopt
      unfold selectOwned at h1 h2
      simp only [List.zip_cons_cons, List.filterMap_cons] at h1 h2
      by_cases h1o : (o == p₁) = true <;> by_cases h2o : (o == p₂) = true
      · simp only [beq_iff_eq] at h1o h2o; omega
      · simp only [h1o, ↓reduceIte, List.mem_cons] at h1
        simp only [h2o, Bool.false_eq_true, ↓reduceIte] at h2
        rcases h1 with rfl | h1'
        · exact (hnd.1 (hsub p₂ x h2)).elim
        · exact selectOwned_unique xs os p₁ p₂ x hnd.2 h1' h2
      · simp only [h1o, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [h2o, ↓reduceIte, List.mem_cons] at h2
        rcases h2 with rfl | h2'
        · exact (hnd.1 (hsub p₁ x h1)).elim
        · exact selectOwned_unique xs os p₁ p₂ x hnd.2 h1 h2'
      · simp only [h1o, h2o, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact selectOwned_unique xs os p₁ p₂ x hnd.2 h1 h2

/-- **Soundness of `checkD2SplitPairExact`**: every canonical bucket of pair
`(sp.a0, sp.a1)` belongs to at least one part `p < sp.bundleIdxs.length` under
`selectOwned`, and for distinct buckets the assignment is unique. -/
theorem checkD2SplitPairExact_sound {sp : D2SplitPairPartition}
    (h : checkD2SplitPairExact sp = true) :
    let reqCanon := (enumerateD2Buckets [(sp.a0, sp.a1)] 17 3 3 3 1 0 0).filter D2Bucket.isCanonical
    ∀ b ∈ reqCanon, ∃ p < sp.bundleIdxs.length, b ∈ selectOwned reqCanon sp.owners p := by
  unfold checkD2SplitPairExact at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro reqCanon b hb
  have hlen : reqCanon.length = sp.owners.length := h.1.1.1.1.trans h.1.1.1.2.symm
  rw [List.mem_iff_getElem] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have hio : i < sp.owners.length := by omega
  have hlt : sp.owners[i]'hio < sp.bundleIdxs.length := h.1.2 (sp.owners[i]'hio) (List.getElem_mem hio)
  exact ⟨sp.owners[i]'hio, hlt, mem_selectOwned_of_getElem reqCanon sp.owners i hlen hi⟩

theorem checkD2SplitPairExact_sound_byL {sp : D2SplitPairPartition}
    (h : checkD2SplitPairExact sp = true) :
    let reqCanon := enumCanonByL sp.a0 sp.a1
    ∀ b ∈ reqCanon, ∃ p < sp.bundleIdxs.length, b ∈ selectOwned reqCanon sp.owners p := by
  unfold checkD2SplitPairExact at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro reqCanon b hb
  have hlen : reqCanon.length = sp.owners.length :=
    ((enumCanonByL_perm sp.a0 sp.a1).length_eq.trans h.1.1.1.1).trans h.1.1.1.2.symm
  rw [List.mem_iff_getElem] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have hio : i < sp.owners.length := by omega
  have hlt : sp.owners[i]'hio < sp.bundleIdxs.length := h.1.2 (sp.owners[i]'hio) (List.getElem_mem hio)
  exact ⟨sp.owners[i]'hio, hlt, mem_selectOwned_of_getElem reqCanon sp.owners i hlen hi⟩

/-! ### Section 6: `d = 3..5` Skeleton, `g_bounds`, Physical-Leaf, Obstruction & Candidate Tables -/

/-- Exact metadata for all `45` cyclic fixed-skeleton `d = 3` DP bundles. -/
structure D3CyclicBundleSpec where
  bundleIdx : Nat
  B : Nat
  K : Nat
  cSS : Nat
  c2 : Nat
  e1 : Nat
  gMax : Nat
  s1GMax : Nat
  nSkels : Nat
  gBounds : List GBoundConstraint
  deriving DecidableEq, Repr

def d3CyclicBundleTable : List D3CyclicBundleSpec := [
  ⟨0, 16, 11, 1, 0, 0, 3, 3, 71, []⟩,
  ⟨1, 16, 11, 1, 0, 0, 3, 3, 6, []⟩,
  ⟨2, 16, 11, 1, 0, 0, 3, 3, 17, []⟩,
  ⟨3, 16, 11, 1, 0, 0, 3, 3, 2, []⟩,
  ⟨4, 16, 11, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,0,0⟩]⟩,
  ⟨5, 16, 11, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,1,1⟩]⟩,
  ⟨6, 16, 11, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,2,3⟩]⟩,
  ⟨7, 16, 11, 1, 0, 0, 3, 3, 1, [⟨0,1,3⟩]⟩,
  ⟨8, 17, 10, 1, 0, 0, 3, 3, 71, []⟩,
  ⟨9, 17, 10, 1, 0, 0, 3, 3, 4, []⟩,
  ⟨10, 17, 10, 1, 0, 0, 3, 3, 26, []⟩,
  ⟨11, 17, 10, 1, 0, 0, 3, 3, 3, []⟩,
  ⟨12, 17, 10, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,0,0⟩]⟩,
  ⟨13, 17, 10, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,1,3⟩, ⟨1,1,1⟩]⟩,
  ⟨14, 17, 10, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,1,3⟩, ⟨1,2,2⟩]⟩,
  ⟨15, 17, 10, 1, 0, 0, 3, 3, 1, [⟨0,0,0⟩, ⟨2,1,3⟩, ⟨1,3,3⟩]⟩,
  ⟨16, 17, 10, 1, 0, 0, 3, 3, 1, [⟨0,1,3⟩]⟩,
  ⟨17, 16, 11, 2, 0, 0, 2, 2, 76, []⟩,
  ⟨18, 16, 11, 2, 0, 0, 3, 3, 8, []⟩,
  ⟨19, 16, 11, 2, 0, 0, 2, 2, 44, []⟩,
  ⟨20, 17, 10, 2, 0, 0, 2, 2, 32, []⟩,
  ⟨21, 17, 10, 0, 0, 1, 4, 4, 19, []⟩,
  ⟨22, 17, 10, 0, 0, 1, 4, 4, 1, []⟩,
  ⟨23, 17, 10, 0, 0, 1, 4, 4, 3, []⟩,
  ⟨24, 17, 10, 0, 0, 1, 4, 4, 1, []⟩,
  ⟨25, 18, 9, 0, 0, 1, 4, 4, 5, []⟩,
  ⟨26, 16, 11, 0, 1, 0, 2, 2, 4, []⟩,
  ⟨27, 16, 11, 0, 1, 0, 3, 3, 1, []⟩,
  ⟨28, 17, 10, 0, 1, 0, 2, 2, 1, []⟩,
  ⟨29, 17, 10, 0, 1, 0, 4, 4, 1, []⟩,
  ⟨30, 17, 10, 0, 1, 0, 4, 4, 1, []⟩,
  ⟨31, 17, 10, 1, 0, 1, 4, 3, 11, []⟩,
  ⟨32, 17, 10, 1, 0, 0, 4, 4, 13, []⟩,
  ⟨33, 17, 10, 1, 0, 0, 4, 4, 2, []⟩,
  ⟨34, 17, 10, 1, 0, 0, 4, 4, 1, [⟨0,0,0⟩, ⟨2,0,0⟩]⟩,
  ⟨35, 17, 10, 1, 0, 0, 4, 4, 1, [⟨0,0,0⟩, ⟨2,1,4⟩, ⟨1,1,1⟩]⟩,
  ⟨36, 17, 10, 1, 0, 0, 4, 4, 1, [⟨0,0,0⟩, ⟨2,1,4⟩, ⟨1,2,2⟩]⟩,
  ⟨37, 17, 10, 1, 0, 0, 4, 4, 1, [⟨0,0,0⟩, ⟨2,1,4⟩, ⟨1,3,3⟩]⟩,
  ⟨38, 17, 10, 1, 0, 0, 4, 4, 1, [⟨0,0,0⟩, ⟨2,1,4⟩, ⟨1,4,4⟩]⟩,
  ⟨39, 17, 10, 1, 0, 0, 4, 4, 1, [⟨0,1,4⟩]⟩,
  ⟨40, 17, 10, 2, 0, 0, 3, 3, 16, []⟩,
  ⟨41, 16, 11, 0, 0, 0, 3, 3, 24, []⟩,
  ⟨42, 16, 11, 0, 0, 0, 3, 3, 25, []⟩,
  ⟨43, 16, 11, 0, 0, 0, 3, 3, 1, [⟨3,0,0⟩]⟩,
  ⟨44, 16, 11, 0, 0, 0, 3, 3, 1, [⟨3,1,3⟩]⟩
]

/-- Exact `4` `d = 3` `g_bounds` coordinate-box split groups (`17` bundles). -/
structure D3GBoundsGroup where
  B : Nat
  K : Nat
  cSS : Nat
  sid : Nat
  gMaxReq : Int
  isTip : List Bool
  bundleIdxs : List Nat
  deriving DecidableEq, Repr

def d3GBoundsGroups : List D3GBoundsGroup := [
  ⟨16, 11, 1, 7, 3, [false,true,false,false,false,false,false,false,false,false,false], [4,5,6,7]⟩,
  ⟨17, 10, 1, 6, 3, [false,true,false,false,false,false,false,false,false,false], [12,13,14,15,16]⟩,
  ⟨17, 10, 1, 6, 4, [false,true,false,false,false,false,false,false,false,false], [34,35,36,37,38,39]⟩,
  ⟨16, 11, 0, 9, 3, [false,false,false,false,false,false,false,false,false,false,false], [43,44]⟩
]

def checkD3GBoundsGroupOk (g : D3GBoundsGroup) : Bool :=
  let slices := g.bundleIdxs.map fun idx =>
    match d3CyclicBundleTable[idx]? with
    | none => []
    | some b => b.gBounds
  checkD3GBoundsCover g.isTip g.gMaxReq slices

theorem d3GBounds_all4_groups_ok :
    d3CyclicBundleTable.length = 45 ∧
    (d3CyclicBundleTable.filter (fun b => !b.gBounds.isEmpty)).length = 17 ∧
    d3GBoundsGroups.length = 4 ∧
    d3GBoundsGroups.all checkD3GBoundsGroupOk = true := by
  decide +kernel

/-- Closed-interval run-length range partition checker on `[0, total - 1]`. -/
def insertSortedRange (r : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [r]
  | x :: xs => if r.1 ≤ x.1 then r :: x :: xs else x :: insertSortedRange r xs

def sortRanges (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  rs.foldl (fun acc r => insertSortedRange r acc) []

def checkContiguousFrom : Nat → List (Nat × Nat) → Nat → Bool
  | cur, [], target => decide (cur = target)
  | cur, (lo, hi) :: rest, target =>
      decide (lo = cur) && decide (lo ≤ hi) && checkContiguousFrom (hi + 1) rest target

/-- Check that a collection of closed-interval lists forms an exact disjoint
partition of `{0, 1..., total - 1}` in `O(k^2)` range steps (`k ≪ total`). -/
def checkExactNatRangePartition (total : Nat) (parts : List (List (Nat × Nat))) : Bool :=
  checkContiguousFrom 0 (sortRanges (parts.flatMap id)) total

private theorem mem_insertSortedRange_iff (r x : Nat × Nat) :
    ∀ rs : List (Nat × Nat), x ∈ insertSortedRange r rs ↔ x = r ∨ x ∈ rs
  | [] => by simp [insertSortedRange]
  | y :: ys => by
      unfold insertSortedRange
      split
      · simp
      · simp only [List.mem_cons, mem_insertSortedRange_iff r x ys]
        constructor
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)

private theorem mem_sortRanges_fold (rs acc : List (Nat × Nat)) (x : Nat × Nat) :
    x ∈ rs.foldl (fun a r => insertSortedRange r a) acc ↔ x ∈ rs ∨ x ∈ acc := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rest ih =>
      simp only [List.foldl_cons, List.mem_cons, ih, mem_insertSortedRange_iff]
      constructor
      · rintro (hm | rfl | ha)
        · exact Or.inl (Or.inr hm)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ha
      · rintro ((rfl | hm) | ha)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hm
        · exact Or.inr (Or.inr ha)

private theorem mem_sortRanges_iff (rs : List (Nat × Nat)) (x : Nat × Nat) :
    x ∈ sortRanges rs ↔ x ∈ rs := by
  simpa [sortRanges] using mem_sortRanges_fold rs [] x

private theorem checkContiguousFrom_sound : ∀ (cur target : Nat) (rs : List (Nat × Nat)),
    checkContiguousFrom cur rs target = true →
    ∀ x, cur ≤ x → x < target → ∃ r ∈ rs, r.1 ≤ x ∧ x ≤ r.2
  | cur, target, [], h, x, hge, hlt => by
      simp only [checkContiguousFrom, decide_eq_true_eq] at h
      omega
  | cur, target, (lo, hi) :: rest, h, x, hge, hlt => by
      simp only [checkContiguousFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hx : x ≤ hi
      · exact ⟨(lo, hi), List.mem_cons_self, by omega, hx⟩
      · obtain ⟨r, hr, h1, h2⟩ := checkContiguousFrom_sound (hi + 1) target rest h.2 x (by omega) hlt
        exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩

/-- **Soundness of `checkExactNatRangePartition`**: every skeleton index `x < total`
belongs to at least one range `r ∈ p` for some part `p ∈ parts`. -/
theorem checkExactNatRangePartition_sound {total : Nat} {parts : List (List (Nat × Nat))}
    (h : checkExactNatRangePartition total parts = true) :
    ∀ x < total, ∃ p ∈ parts, ∃ r ∈ p, r.1 ≤ x ∧ x ≤ r.2 := by
  intro x hx
  obtain ⟨r, hr, h1, h2⟩ := checkContiguousFrom_sound 0 total (sortRanges (parts.flatMap id)) h x (Nat.zero_le x) hx
  rw [mem_sortRanges_iff, List.mem_flatMap] at hr
  obtain ⟨p, hp, hrp⟩ := hr
  exact ⟨p, hp, r, hrp, h1, h2⟩

/-- Exact skeleton-ID partition record across `d = 3..5` clean and single-ear cells. -/
structure SkeletonPartitionSpec where
  B : Nat
  K : Nat
  d : Nat
  cSS : Nat
  regime : RegimeSet
  totalSkels : Nat
  bank : CertBank
  parts : List (Nat × List (Nat × Nat))
  deriving DecidableEq, Repr

def skeletonPartitionTable : List SkeletonPartitionSpec := [
  ⟨16, 11, 3, 0, RegimeSet.bhOnly, 50, .partitionTree, [(23, [(0, 43), (46, 49)]), (24, [(44, 44)]), (25, [(45, 45)])]⟩,
  ⟨16, 11, 3, 0, RegimeSet.zOnly, 50, .cyclicDP, [(41, [(0, 8), (10, 24)]), (42, [(25, 49)]), (43, [(9, 9)])]⟩,
  ⟨16, 10, 4, 0, RegimeSet.bhOnly, 320, .partitionTree, [(3, [(112, 112), (117, 117), (170, 171), (174, 176), (190, 191), (194, 196), (198, 198), (204, 205), (208, 209), (211, 215), (217, 217), (220, 220), (222, 223), (237, 237), (240, 240), (246, 246), (249, 249), (255, 255), (283, 285), (287, 288), (298, 298), (302, 302), (305, 306), (308, 308)]), (4, [(0, 111), (113, 116), (118, 169), (172, 173), (177, 189), (192, 193), (197, 197), (200, 203), (206, 207), (210, 210), (216, 216), (218, 219), (221, 221), (224, 236), (238, 239), (241, 245), (247, 248), (250, 254), (256, 282), (286, 286), (289, 297), (301, 301), (309, 310), (316, 317), (319, 319)]), (5, [(299, 299)]), (6, [(303, 303)]), (7, [(304, 304)]), (8, [(311, 311)]), (9, [(312, 312)]), (10, [(313, 313)]), (11, [(314, 314)]), (12, [(318, 318)]), (13, [(199, 199)]), (14, [(300, 300), (307, 307), (315, 315)])]⟩,
  ⟨16, 10, 4, 0, RegimeSet.zOnly, 320, .partitionTree, [(15, [(16, 16), (36, 37), (75, 75), (83, 83), (94, 95), (107, 107), (112, 112), (115, 115), (117, 117), (121, 121), (136, 136), (165, 165), (170, 171), (175, 176), (190, 191), (194, 194), (196, 196), (198, 200), (204, 205), (209, 209), (211, 215), (217, 218), (221, 223), (246, 246), (249, 249), (251, 251), (255, 255), (283, 284), (287, 288), (298, 298), (300, 300), (302, 302), (305, 305), (307, 308), (313, 313), (315, 316)]), (16, [(185, 185), (197, 197), (210, 210), (278, 278), (285, 285), (306, 306)]), (17, [(12, 12), (17, 17), (73, 73), (82, 82), (92, 92)]), (18, [(54, 54)]), (19, [(0, 11), (13, 15), (18, 35), (38, 53), (55, 72), (74, 74), (76, 81), (84, 91), (93, 93), (96, 106), (108, 111), (113, 114), (116, 116), (118, 120), (122, 135), (137, 164), (166, 169), (172, 174), (177, 184), (186, 189), (192, 193), (201, 203), (206, 207), (216, 216), (219, 219), (224, 245), (247, 248), (250, 250), (252, 254), (256, 277), (279, 282), (286, 286), (289, 297), (301, 301), (309, 310), (317, 317), (319, 319)]), (20, [(195, 195), (208, 208), (299, 299), (303, 304), (311, 312), (318, 318)]), (21, [(220, 220)]), (22, [(314, 314)])]⟩,
  ⟨16, 9, 5, 0, RegimeSet.bhOnly, 1273, .partitionTree, [(27, [(0, 1272)])]⟩,
  ⟨16, 9, 5, 0, RegimeSet.zOnly, 1273, .partitionTree, [(28, [(0, 1272)])]⟩,
  ⟨17, 10, 3, 0, RegimeSet.bhOnly, 38, .partitionTree, [(34, [(0, 5), (8, 32), (36, 37)]), (35, [(33, 33)]), (36, [(34, 34)]), (37, [(35, 35)]), (38, [(6, 6)]), (39, [(7, 7)])]⟩,
  ⟨17, 10, 3, 0, RegimeSet.zOnly, 38, .partitionTree, [(40, [(5, 5), (18, 19), (27, 31)]), (41, [(0, 4), (8, 17), (20, 26), (32, 32), (36, 37)]), (42, [(33, 33)]), (43, [(34, 34)]), (44, [(35, 35)]), (45, [(6, 6)]), (46, [(7, 7)])]⟩,
  ⟨17, 9, 4, 0, RegimeSet.bhOnly, 187, .partitionTree, [(47, [(0, 177)]), (48, [(179, 182)]), (49, [(185, 186)]), (50, [(178, 178), (184, 184)]), (52, [(183, 183)])]⟩,
  ⟨17, 9, 4, 0, RegimeSet.zOnly, 187, .partitionTree, [(53, [(0, 182)]), (54, [(184, 186)]), (56, [(183, 183)])]⟩,
  ⟨18, 9, 3, 0, RegimeSet.bhOnly, 7, .partitionTree, [(62, [(0, 4)]), (60, [(5, 5)]), (61, [(6, 6)])]⟩,
  ⟨18, 9, 3, 0, RegimeSet.zOnly, 7, .partitionTree, [(65, [(0, 0)]), (63, [(1, 3), (5, 6)]), (66, [(4, 4)])]⟩,
  ⟨18, 9, 3, 1, RegimeSet.all, 28, .partitionTree, [(71, [(24, 27)]), (72, [(0, 23)])]⟩
]

theorem skeletonPartitions_all13_exact_ok :
    skeletonPartitionTable.length = 13 ∧
    skeletonPartitionTable.all (fun sp =>
      checkExactNatRangePartition sp.totalSkels (sp.parts.map Prod.snd)) = true := by
  decide +kernel

/-- Exact geometric obstruction certificate type across the `20` obstruction bundles. -/
inductive ObstructionKind where
  | hermitianS0
  | ohpStage0
  | schurRLT
  deriving DecidableEq, Repr

/-- Metadata record for each of the `20` geometric obstruction bundles (`177` certs). -/
structure ObstructionBundleTag where
  bundleIdx : Nat
  obsKind : ObstructionKind
  B : Nat
  nCerts : Nat
  deriving DecidableEq, Repr

def obstructionBundleTable : List ObstructionBundleTag := [
  ⟨0, .hermitianS0, 16, 18⟩,
  ⟨1, .hermitianS0, 17, 4⟩,
  ⟨2, .ohpStage0, 17, 2⟩,
  ⟨3, .hermitianS0, 17, 18⟩,
  ⟨4, .ohpStage0, 17, 6⟩,
  ⟨5, .hermitianS0, 17, 7⟩,
  ⟨6, .ohpStage0, 17, 1⟩,
  ⟨7, .hermitianS0, 17, 64⟩,
  ⟨8, .ohpStage0, 17, 5⟩,
  ⟨9, .hermitianS0, 17, 29⟩,
  ⟨10, .hermitianS0, 17, 4⟩,
  ⟨11, .hermitianS0, 17, 2⟩,
  ⟨12, .ohpStage0, 17, 2⟩,
  ⟨13, .hermitianS0, 17, 2⟩,
  ⟨14, .schurRLT, 17, 2⟩,
  ⟨15, .schurRLT, 17, 1⟩,
  ⟨16, .schurRLT, 17, 1⟩,
  ⟨17, .hermitianS0, 17, 2⟩,
  ⟨18, .hermitianS0, 16, 2⟩,
  ⟨19, .hermitianS0, 16, 5⟩
]

/-- Metadata record for each of the `9` partition-tree bundles emitting obstruction leaves (`335` leaves). -/
structure ObstructionLeafEmitterTag where
  bundleIdx : Nat
  B : Nat
  K : Nat
  d : Nat
  regimeCode : Nat
  sids : List Nat
  nLeaves : Nat
  deriving DecidableEq, Repr

def obstructionLeafEmitterTable : List ObstructionLeafEmitterTag := [
  ⟨9, 16, 10, 4, 1, [312], 1⟩,
  ⟨11, 16, 10, 4, 1, [314], 70⟩,
  ⟨35, 17, 10, 3, 1, [33], 25⟩,
  ⟨36, 17, 10, 3, 1, [34], 178⟩,
  ⟨39, 17, 10, 3, 1, [7], 15⟩,
  ⟨42, 17, 10, 3, 2, [33], 34⟩,
  ⟨43, 17, 10, 3, 2, [34], 4⟩,
  ⟨45, 17, 10, 3, 2, [6], 2⟩,
  ⟨46, 17, 10, 3, 2, [7], 6⟩
]

/-- Metadata record for each of the `14` physical-word leaf bundles (`315` `(sid, word)` pairs). -/
structure PhysLeafBundleTag where
  bundleIdx : Nat
  B : Nat
  K : Nat
  d : Nat
  sids : List Nat
  nPairs : Nat
  deriving DecidableEq, Repr

def physLeafBundleTable : List PhysLeafBundleTag := [
  ⟨0, 16, 10, 4, [314], 8⟩,
  ⟨1, 16, 10, 4, [303,304,311], 3⟩,
  ⟨2, 16, 10, 4, [195,208,212], 3⟩,
  ⟨29, 16, 10, 4, [314], 9⟩,
  ⟨30, 16, 10, 4, [195,208,211,212], 33⟩,
  ⟨31, 17, 9, 4, [178], 60⟩,
  ⟨32, 17, 9, 4, [183], 1⟩,
  ⟨33, 17, 9, 4, [183], 58⟩,
  ⟨51, 17, 9, 4, [183], 5⟩,
  ⟨55, 17, 9, 4, [183], 16⟩,
  ⟨73, 17, 9, 4, [184], 5⟩,
  ⟨74, 17, 9, 4, [184], 1⟩,
  ⟨75, 17, 9, 4, [184], 1⟩,
  ⟨76, 17, 9, 4, [184], 112⟩
]

/-- Exact `21` `B = 16, K = 10, d = 4` candidate-exit leaf tags (`84` embeddings),
discharged unconditionally by `Frontend.CandidateExit.candidate_leaf_excluded`. -/
structure CandidateLeafTag where
  bundleIdx : Nat
  cSS : Nat
  sid : Nat
  word : List Nat
  nEmbeddings : Nat
  deriving DecidableEq, Repr

def candidate21LeafTable : List CandidateLeafTag := [
  ⟨3, 0, 305, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨4, 0, 319, [2,1,2,1,2,2,1,2,1,2], 4⟩,
  ⟨4, 0, 316, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨6, 0, 303, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨7, 0, 304, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨8, 0, 311, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨10, 0, 313, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨12, 0, 318, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨12, 0, 318, [1,2,2,1,2,1,2,2,1,2], 4⟩,
  ⟨12, 0, 318, [2,1,2,1,2,2,1,2,1,2], 4⟩,
  ⟨14, 0, 315, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨68, 1, 1452, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨68, 1, 1454, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨68, 1, 1485, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨68, 1, 1487, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨68, 1, 1489, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨9, 0, 312, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨9, 0, 312, [2,2,1,2,1,2,2,1,2,1], 4⟩,
  ⟨11, 0, 314, [1,2,1,2,2,1,2,1,2,2], 4⟩,
  ⟨11, 0, 314, [1,2,2,1,2,1,2,2,1,2], 4⟩,
  ⟨11, 0, 314, [2,2,1,2,1,2,2,1,2,1], 4⟩
]

/-- Exact `3` `B = 17, K = 9, d = 4` candidate-leaf emitter tags (`369` leaves,
discharged by `physLeafBundleTable` and `obstructionBundleTable`). -/
def b17CandidateEmitterTable : List (Nat × Nat × List Nat × Nat) := [
  (50, 1, [178,184], 232),
  (52, 1, [183], 121),
  (56, 2, [183], 16)
]

theorem leafAndObstructionCatalog_ok :
    obstructionBundleTable.length = 20 ∧
    (obstructionBundleTable.map ObstructionBundleTag.nCerts).foldl (· + ·) 0 = 177 ∧
    (obstructionBundleTable.filter (fun t => t.obsKind == .hermitianS0)).length = 12 ∧
    (obstructionBundleTable.filter (fun t => t.obsKind == .ohpStage0)).length = 5 ∧
    (obstructionBundleTable.filter (fun t => t.obsKind == .schurRLT)).length = 3 ∧
    obstructionLeafEmitterTable.length = 9 ∧
    (obstructionLeafEmitterTable.map ObstructionLeafEmitterTag.nLeaves).foldl (· + ·) 0 = 335 ∧
    physLeafBundleTable.length = 14 ∧
    (physLeafBundleTable.map PhysLeafBundleTag.nPairs).foldl (· + ·) 0 = 315 ∧
    candidate21LeafTable.length = 21 ∧
    (candidate21LeafTable.filter (fun c => c.cSS == 0)).length = 16 ∧
    (candidate21LeafTable.filter (fun c => c.cSS == 1)).length = 5 ∧
    (candidate21LeafTable.map CandidateLeafTag.nEmbeddings).foldl (· + ·) 0 = 84 ∧
    (b17CandidateEmitterTable.map (fun x => x.2.2.2)).foldl (· + ·) 0 = 369 := by
  decide +kernel

/-! ### Section 7: Kernel-Dispatched Lower-Bound Dispatch -/

/-- **Master Certified-Cell Export**: wires `actualActivePartitionCerts_complete`
directly into `CoveragePartition.no_strict_cover_of_certified_cells`, reducing
`NoStrictCover 30 radius` to refuting the `10` active summary cells and all
concrete multi-deep sub-boxes in `actualActivePartitionCerts` (with all `21`
candidate-topology leaves discharged automatically). -/
theorem no_strict_cover_of_actual_certified_cells
    (hSummary : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ c ∈ activeSummaryCells, CellApplies D c.id →
      ∀ cert ∈ actualActivePartitionCerts, cert.cellId = c.id → False)
    (hMultiDeep : ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs,
      ∀ cert ∈ actualActivePartitionCerts, cert.cellId = CellId.multiDeep spec →
      ∀ sb ∈ cert.subBoxes, extractDomainPoint D ∈ sb.1 → False) :
    NoStrictCover 30 radius :=
  no_strict_cover_of_certified_cells actualActivePartitionCerts
    actualActivePartitionCerts_complete hSummary hMultiDeep

/-- **Master Kernel-Dispatched Export**: wires `actualActivePartitionCerts_complete`
and `actualActivePartitionCerts_tags` directly into
`CoveragePartition.no_strict_cover_of_kernel_dispatch`, reducing
`NoStrictCover 30 radius` to a concrete `KernelDispatch actualActivePartitionCerts`
refutation bundle across the `185` active cells. -/
theorem no_strict_cover_of_actual_dispatch
    (hd : KernelDispatch actualActivePartitionCerts) :
    NoStrictCover 30 radius :=
  no_strict_cover_of_kernel_dispatch actualActivePartitionCerts
    actualActivePartitionCerts_complete actualActivePartitionCerts_tags hd

end DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
