module

public import DiskCovering.N30.Lower.Certificates.PartitionTree
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part00
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part01
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part02
public import DiskCovering.N30.Lower.Certificates.CyclicDP.Part03
public import DiskCovering.N30.Lower.Certificates.GlobalOracle
public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
public meta import DiskCovering.N30.Lower.Certificates.PartitionTree
public meta import DiskCovering.N30.Lower.Certificates.CyclicDP.Part00
public meta import DiskCovering.N30.Lower.Certificates.CyclicDP.Part01
public meta import DiskCovering.N30.Lower.Certificates.CyclicDP.Part02
public meta import DiskCovering.N30.Lower.Certificates.CyclicDP.Part03
public meta import DiskCovering.N30.Lower.Certificates.GlobalOracle
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch

/-!
Isolated non-`SectorDP` `native_decide` guard bank for `K3` + `K5` shards:
- `PartitionTree.physLeafPayloads` (`14/14` online-sum checks at `tol = 10^15`
  via `CyclicDP.TreeWiring` and `14/14` readiness checks via `CyclicDP.SkeletonMatch`),
- `PartitionTree.ptreePayloads` (`64/64` catalog validity via `CyclicDP.SkeletonMatch`),
- `CyclicDP.Part00..03` (`4/4` shards, `45/45` bundles ready via `CyclicDP.SkeletonMatch`),
- `GlobalOracle` (`17/17` Hermitian + `3/3` Schur-RLT ready via `CyclicDP.SkeletonMatch`).

No `SectorDP` import. Downstream proof modules (`CyclicDP.Dispatch`,
`Complete`) consume only these proved boolean theorems without unfolding
any payload literal.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline (decodeK301FullCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring (checkPhysLeafOnlineSumPayload)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkPTreeCatalogValid checkPhysLeafBundleReady checkCyclicDPBundleReady
   checkGlobalOracleReady)

@[expose] public section

/-- Online `VoronoiK2` face tolerance at scale `S = 2^64` for `PhysLeaf` checks. -/
def physLeafTolFace : Int := 1000000000000000

/-- Online `VoronoiK2` boundary tolerance at scale `S = 2^64` for `PhysLeaf` checks. -/
def physLeafTolBnd : Int := 1000000000000000

/-- Check that a `PartitionTree` payload decodes and satisfies `checkPTreeCatalogValid`. -/
def checkPTreePayloadCatalogValid (p : Payload) : Bool :=
  match decodePartitionTreeBundleFromPayload p with
  | some b => checkPTreeCatalogValid b
  | none => false

/-- Check that a `PhysLeaf` payload decodes and satisfies `checkPhysLeafBundleReady`. -/
def checkPhysLeafPayloadReady (p : Payload) : Bool :=
  match decodePhysLeafBundleFromPayload p with
  | some cert => checkPhysLeafBundleReady cert
  | none => false

/-- Check that a `CyclicDP` payload decodes and satisfies `checkCyclicDPBundleReady`. -/
def checkCyclicDPPayloadReady (p : Payload) : Bool :=
  match p.decode with
  | some arr =>
    match decodeK301FullCert arr with
    | some cert => checkCyclicDPBundleReady cert
    | none => false
  | none => false

/-! ## `PartitionTree.physLeafPayloads` (`14/14`) -/

theorem physLeaf_onlineSum_all_ok :
    PartitionTree.physLeafPayloads.all
      (fun p => checkPhysLeafOnlineSumPayload p physLeafTolFace physLeafTolBnd) = true := by
  native_decide

theorem physLeaf_ready_all_ok :
    PartitionTree.physLeafPayloads.all checkPhysLeafPayloadReady = true := by
  native_decide

/-! ## `PartitionTree.ptreePayloads` (`64/64`) -/

theorem ptree_catalogValid_all_ok :
    PartitionTree.ptreePayloads.all checkPTreePayloadCatalogValid = true := by
  native_decide

/-! ## `CyclicDP.Part00..03` (`4/4` shards, `45/45` bundles) -/

theorem cyclicDP_part00_ready_ok :
    CyclicDP.Part00.payloads.all checkCyclicDPPayloadReady = true := by native_decide

theorem cyclicDP_part01_ready_ok :
    CyclicDP.Part01.payloads.all checkCyclicDPPayloadReady = true := by native_decide

theorem cyclicDP_part02_ready_ok :
    CyclicDP.Part02.payloads.all checkCyclicDPPayloadReady = true := by native_decide

theorem cyclicDP_part03_ready_ok :
    CyclicDP.Part03.payloads.all checkCyclicDPPayloadReady = true := by native_decide

/-! ## `GlobalOracle` (`17/17` Hermitian + `3/3` Schur-RLT) -/

theorem globalOracle_ready_ok :
    checkGlobalOracleReady GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads = true := by
  native_decide

end

end DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards
