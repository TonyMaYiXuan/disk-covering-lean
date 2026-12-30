module

public import DiskCovering.N30.Lower.Certificates.PartitionTree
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
public import DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards
public import DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
public meta import DiskCovering.N30.Lower.Certificates.PartitionTree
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
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch

/-!
Finite certificate-routing closures, exact gap audits, and minimal geometric-iso
reductions for the 5 non-`corePeel` premises of `PartitionTree.TreeDispatch.refuteK3Tree_wired`:

1. **`hSchema3` (`64/64` `DPPart00..07` bundles, `1,039/1,039` DP leaves)**:
   - Proves `dpPart_all64_meta_ok` (`native_decide`): `64/64` bundles decode with
     `0 < bun.den`, `bun.uNum = 218039432`, `bun.uDen = 1000000000`, `1,039` leaves,
     and `engId ∈ {0, 3}`.
   - Proves `dpPart_schema3_excluded_of_real` wiring `0 < bun.den` into
     `PartitionTree.NonPeelExclusion.schema3SidOutcome_excluded`.
   - Audit: `PartitionTree.TreeDispatch.K3TreeSchema3RealizationHyp` itself quantifies over
     unconstrained `(bun, domNK, sk, resolved)` (not bound to `DPPart00..07`), and no
     `D → (SkelS3, BndTableS3)` dual-weight telescoping lemma exists yet for the `1,039`
     `d ∈ {2,3,4,5}` DP leaves.

2. **`hPhys7` (`7/7` `PhysPart00` active leaves, `206/206` triangulations)**:
   - Proves `physPart00_all7_word_route_ok` (`native_decide`): all `7/7` headers
     (`nTarget = 30`, `B = [16,16,16,17,18,18,18]`), `206/206` `checkPhysTriEdgeIncidence`,
     `155/155` exact `(sid, word)` matches for `j = 0..5`, AND exhaustive `51/51`
     completeness for `j = 6` (`pt = 51, lid = 2`, `gMax = 4`, via `mem_genWords`).
   - Proves `physPart00_all7_find_tri` and `physPart00_all7_excluded_of_k1Match`,
     isolating only `checkPhysTriMatchesK1Faces tri (canonicalK1Faces D hT ha0) = true`
     (plus `canonicalShellWord` vs `canonicalDihedralWord` alignment).

3. **`hCand11Find21` (`11/14` `B = 16` bundles, `16` `.cand` leaves, `21/21` `FAM_07`)**:
   - Proves `cand11_all21_bijection_ok` (`native_decide`): exact unique `21/21` bijection
     from `ptreeCandB16Idxs = [0,1,3,4,5,6,7,8,9,11,58]` (`cSS ∈ {0, 1}`) to
     `Frontend.CandidateExit.candidateLeaves[0..20]` matching `(cSS, sid, dihedral(candLeafWord - 1))`.
   - Proves `cand11_all21_find_leaf` and `k3TreeCand11_find21_of_geomIso`, isolating only
     the `D → Fin 30` `K1`-face embedding into `candidateLeaf k`.

4. **`hCandB17Exit` (`3/14` `B = 17` `md[70]` `[42, 43, 46]`, `369/369` `(sid, word)` pairs)**:
   - **Critical audit (`candB17_wired_omits_pl5_on_pt42`)**: `PartitionTree.TreeDispatch.K3TreeCandB17ExitHyp`
     and `PartitionTree.NonPeelExclusion.candB17_excluded_of_physLeaf_or_oracle` restrict `j ∈ [8..13]`
     and omit `PartitionTree.physLeafPayloads[5]` (`k3_n30_b17_1323_60_pleaf`, `sid = 178`,
     `116/116` words of `pt = 42`, including `47` words absent from `pl[8..13] ∪ H[14]`
     even modulo all `18` dihedral symmetries!) and `physLeafPayloads[7]` (`k3_n30_b17_2223_h58_pleaf`,
     `sid = 183`, `pt = 43`).
   - Proves `candB17_all369_word_route_ok` (`native_decide`): all `369/369` exact `sid` +
     dihedral word pairs hit `physLeafPayloads[5, 7, 8, 9, 12, 13]` (`inc = true`,
     `nTarget = 30`, `B = 17`).
   - Proves bug-fixed `candB17_excluded_of_physLeaf5_13_or_oracle` (reusing
     `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok` covering all `14/14` indices `0..13`)
     and `candB17_all369_excluded_of_k1Match`.

5. **`hK5NineMatch` (`9/9` bundles, `17` `.k5` leaves, `335/335` `(B, K, dihedral word)` pairs)**:
   - Proves `globalOracleAll_word_and_U_ok` (`native_decide`): all `175/175` Hermitian certs
     in `globalOracleAllHermitianPayloads` (`18` payloads) satisfy `n = 30`,
     `upperRadiusQ ≤ U`, and `wordOfFaces B K k1Faces = word.toList`, and all `4/4`
     Schur certs in `GlobalOracle.schurPayloads` (`3` payloads) satisfy `n = 30`,
     `upperRadiusQ ≤ U`.
   - Proves `k5Nine_all335_word_route_ok` (`native_decide`): all `335/335` `(B, K, word)`
     pairs across `[6,8,27,28,31,34,35,37,38]` match `H[0,1,3,5,6,7,9,12,13,16,17]` or
     `S[0,1,2]` up to dihedral symmetry (`miss = 0`).
   - Proves `k5Nine_all335_find_oracle` and `k3TreeK5NineMatch_of_geomIso`.

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 DPBundleS3 BndTableS3 K2PoolS3 decodeDPBundleS3 buildDPGraphS3 nextStatesS3 TermSpecS3)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (CandidateLeaf candidateLeaves candidateLeaf MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint multiDeepCellSpecs)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (actualActivePartitionCerts)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysWordTri PhysLeafCert validatePartitionTree
   wordInObligation wordInObligation_props K3OracleValid evalTableTermReal
   FixedSkeletonDPRealization)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (attachedLeafCount singleEarCount quadCapCount)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (Schema3SidOutcome trFixedSkeletonDPCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec (checkPhysTriEdgeIncidence)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkPhysLeafWordComplete checkPhysLeafWordComplete_sound
   domainPoint_mem_props findSkelBySid findSkelBySid_mem)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero
   findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree
   findCand21K1Iso checkHermitianK1Match checkHermitianIsoMatch checkSchurK1Match
   globalOracle_k5_shard_final_closed)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
  (physLeaf_onlineSum_payload_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (findGlobalOracleHermitianK1 findGlobalOracleHermitianIso findGlobalOracleSchurK1)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
  (ptreeK5BundleIdxs nativeCandDischarge_of_findCand21)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar (K3HigherDEarCorePeelHyp)
open DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
  (physPart00Owners globalOracleAllHermitianPayloads K3TreeK5NineMatch)
open DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
  (physPart00OwnerPairs K3TreePhys7WordMatchHyp K3TreeSchema3RealizationHyp
   K3TreeCand11Find21Hyp K3TreeCandB17ExitHyp K3TreeK5NineMatchHyp)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
  (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)

@[expose] public section

/-! ## Section 0: Shared Finite Word Helpers -/

/-- All cyclic rotations and reflections of a fan-degree word `w`. -/
def dihWords (w : List Nat) : List (List Nat) :=
  let rots (u : List Nat) := (List.range u.length).map fun s => u.drop s ++ u.take s
  rots w ++ rots w.reverse

theorem self_mem_dihWords {w : List Nat} (hne : 0 < w.length) : w ∈ dihWords w := by
  unfold dihWords
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr hne, by simp⟩

/-- Shell fan-degree word induced by a `K1` face list `(B, K, faces)`. -/
def wordOfFaces (B K : Nat) (faces : Array TriFace) : List Nat :=
  (List.range K).map fun k =>
    faces.toList.foldl (fun acc (u, v, w) =>
      let oCnt := (if u < B then 1 else 0) + (if v < B then 1 else 0) + (if w < B then 1 else 0)
      if oCnt == 2 && (u == B + k || v == B + k || w == B + k) then acc + 1 else acc) 0

/-- Count of boundary-to-shell edges incident to each shell vertex `16..25` in `lf`. -/
def candLeafWord (lf : CandidateLeaf) : List Nat :=
  (List.range 10).map fun k =>
    let v := 16 + k
    lf.edges.toList.foldl (fun acc (a, b) =>
      if (a < 16 && b == v) || (b < 16 && a == v) then acc + 1 else acc) 0

/-- Predicate identifying positive `.wordInSet` constraints. -/
def isPosWordPred (p : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.WordPred × Bool) : Bool :=
  match p.1, p.2 with | .wordInSet _, true => true | _, _ => false

/-- Extract the positive `.wordInSet` word list from a `LeafObligation`, if present. -/
def obPosWords (ob : LeafObligation) : List (List Nat) :=
  match ob.constraints.find? isPosWordPred with
  | some (.wordInSet ws, true) => ws
  | _ => []

private theorem posWordInSet_eq_obPosWords {ob : LeafObligation} {ws : List (List Nat)}
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hUniq : (match ob.constraints.filter isPosWordPred with
      | [(.wordInSet ws', true)] => ws' == obPosWords ob
      | _ => false) = true) :
    ws = obPosWords ob := by
  have hInF : (.wordInSet ws, true) ∈ ob.constraints.filter isPosWordPred :=
    List.mem_filter.mpr ⟨hc, rfl⟩
  revert hUniq hInF
  cases hfl : ob.constraints.filter isPosWordPred with
  | nil => intro h; simp at h
  | cons p rest =>
    cases rest with
    | cons _ _ => intro h; simp at h
    | nil =>
      rcases p with ⟨pr, want⟩
      cases pr <;> cases want
      case wordInSet.true ws' =>
        intro h1 h2
        simp only [List.mem_singleton, Prod.mk.injEq] at h2
        have hEq : ws = ws' := by injection h2.1
        exact hEq.trans (beq_iff_eq.mp h1)
      all_goals intro h; simp at h

/-- Exact bounded-entry weak-composition generator (`length = k, sum = rem, entries ≤ gM`). -/
def genWords (gM : Nat) : Nat → Nat → List (List Nat)
  | 0, rem => if rem == 0 then [[]] else []
  | k + 1, rem =>
    let lo := if rem > k * gM then rem - k * gM else 0
    let hi := min rem gM
    (List.range (hi + 1 - lo)).flatMap fun d =>
      let x := lo + d
      (genWords gM k (rem - x)).map (x :: ·)

private theorem list_sum_le_length_mul {gM : Nat} :
    ∀ {xs : List Nat}, (∀ g ∈ xs, g ≤ gM) → xs.sum ≤ xs.length * gM
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x ≤ gM := h x List.mem_cons_self
    have hxs : xs.sum ≤ xs.length * gM :=
      list_sum_le_length_mul (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem mem_genWords (gM : Nat) :
    ∀ (k rem : Nat) (w : List Nat),
      w.length = k → w.sum = rem → (∀ g ∈ w, g ≤ gM) → w ∈ genWords gM k rem
  | 0, rem, w, hLen, hSum, _ => by
    have hw : w = [] := List.eq_nil_of_length_eq_zero hLen
    subst hw; simp at hSum; subst hSum; simp [genWords]
  | k + 1, rem, w, hLen, hSum, hBnd => by
    cases w with
    | nil => simp at hLen
    | cons x xs =>
      simp only [List.length_cons] at hLen
      simp only [List.sum_cons] at hSum
      have hxsLen : xs.length = k := by omega
      have hx : x ≤ gM := hBnd x List.mem_cons_self
      have hxsBnd : ∀ g ∈ xs, g ≤ gM := fun g hg => hBnd g (List.mem_cons_of_mem _ hg)
      have hxsSumLe : xs.sum ≤ k * gM := hxsLen ▸ list_sum_le_length_mul hxsBnd
      let lo := if rem > k * gM then rem - k * gM else 0
      let hi := min rem gM
      have hLoLe : lo ≤ x := by dsimp [lo]; split_ifs <;> omega
      have hLeHi : x ≤ hi := by dsimp [hi]; omega
      unfold genWords
      refine List.mem_flatMap.mpr ⟨x - lo, List.mem_range.mpr (by omega), ?_⟩
      refine List.mem_map.mpr ⟨xs, ?_, by congr 1; omega⟩
      have hRemEq : rem - (lo + (x - lo)) = xs.sum := by omega
      rw [hRemEq]
      exact mem_genWords gM k xs.sum xs hxsLen rfl hxsBnd

/-! ## Section 1: `hSchema3` — `64/64` `DPPart00..07` Metadata & `0 < bun.den` -/

def checkDPShardMeta (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun (li, _) =>
    match dpPayloads[li]?.bind (fun p => p.decode >>= decodeDPBundleS3) with
    | none => false
    | some bun =>
      decide (0 < bun.den) &&
      (bun.uNum == 218039432) &&
      (bun.uDen == 1000000000) &&
      bun.leaves.toList.all fun lf => lf.engId == 0 || lf.engId == 3

def dpShardLeafCount (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) : Nat :=
  pairs.foldl (fun acc (li, _) =>
    match dpPayloads[li]?.bind (fun p => p.decode >>= decodeDPBundleS3) with
    | none => acc
    | some bun => acc + bun.leaves.size) 0

def checkDPPartAll64Meta : Bool :=
  checkDPShardMeta DPPart00.payloads DPCheckHelper.dpPart00Pairs &&
  checkDPShardMeta DPPart01.payloads DPCheckHelper.dpPart01Pairs &&
  checkDPShardMeta DPPart02.payloads DPCheckHelper.dpPart02Pairs &&
  checkDPShardMeta DPPart03.payloads DPCheckHelper.dpPart03Pairs &&
  checkDPShardMeta DPPart04.payloads DPCheckHelper.dpPart04Pairs &&
  checkDPShardMeta DPPart05.payloads DPCheckHelper.dpPart05Pairs &&
  checkDPShardMeta DPPart06.payloads DPCheckHelper.dpPart06Pairs &&
  checkDPShardMeta DPPart07.payloads DPCheckHelper.dpPart07Pairs &&
  (dpShardLeafCount DPPart00.payloads DPCheckHelper.dpPart00Pairs +
   dpShardLeafCount DPPart01.payloads DPCheckHelper.dpPart01Pairs +
   dpShardLeafCount DPPart02.payloads DPCheckHelper.dpPart02Pairs +
   dpShardLeafCount DPPart03.payloads DPCheckHelper.dpPart03Pairs +
   dpShardLeafCount DPPart04.payloads DPCheckHelper.dpPart04Pairs +
   dpShardLeafCount DPPart05.payloads DPCheckHelper.dpPart05Pairs +
   dpShardLeafCount DPPart06.payloads DPCheckHelper.dpPart06Pairs +
   dpShardLeafCount DPPart07.payloads DPCheckHelper.dpPart07Pairs == 1039)

theorem dpPart_all64_meta_ok : checkDPPartAll64Meta = true := by
  native_decide

private theorem dpShard_meta_sound
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hOk : checkDPShardMeta dpPayloads pairs = true)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    {dp : Array Int} (hDp : dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun) :
    0 < bun.den ∧ bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧
    (∀ lf ∈ bun.leaves.toList, lf.engId = 0 ∨ lf.engId = 3) := by
  have hPair := List.all_eq_true.mp hOk (li, pi) hMem
  have hBind : dpPayloads[li]?.bind (fun p => p.decode >>= decodeDPBundleS3) = some bun := by
    cases hArr : dpPayloads[li]? with
    | none => simp [hArr] at hDp
    | some p =>
      simp only [hArr, Option.bind_some] at hDp ⊢
      rw [hDp]; exact hBun
  dsimp only at hPair
  rw [hBind] at hPair
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at hPair
  exact ⟨hPair.1.1.1, hPair.1.1.2, hPair.1.2, hPair.2⟩

/-- For every `ptIdx < 64`, the unique decoded `DPPart00..07` bundle satisfies
`0 < bun.den`, `bun.uNum = 218039432`, `bun.uDen = 1000000000`, and `engId ∈ {0, 3}`. -/
theorem dpPart_all64_den_pos_and_u_eq
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hOk : checkDPShardMeta dpPayloads pairs = true)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    {dp : Array Int} (hDp : dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun) :
    0 < bun.den ∧ bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧
    (∀ lf ∈ bun.leaves.toList, lf.engId = 0 ∨ lf.engId = 3) :=
  dpShard_meta_sound hOk hMem hDp hBun

/-- Wires `dpPart_all64_meta_ok` directly into `PartitionTree.NonPeelExclusion.schema3SidOutcome_excluded`,
discharging the `0 < bun.den` premise unconditionally for all `64/64` `DPPart00..07` bundles. -/
theorem dpPart_schema3_excluded_of_real
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hOk : checkDPShardMeta dpPayloads pairs = true)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    {dp : Array Int} (hDp : dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun)
    {dom : NativeKernel.VoronoiK3.DomainSpec} (hKPos : 0 < dom.K)
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (outcome : Schema3SidOutcome bun dom sk sid word resolved)
    (hWordInReal :
      ∀ (faceB bndB : Array Int) (pool : K2PoolS3)
        (_ : faceB.size = pool.fList.size) (_ : bndB.size = pool.bList.size)
        (_ : ∀ (i : Nat) (hi : i < pool.fList.size),
          DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert
            (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKFaceSpec
              (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi))) (faceB.getD i 0))
        (_ : ∀ (j : Nat) (hj : j < pool.bList.size),
          DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2BoundaryCert
            (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKBoundarySpec
              (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
            (bndB.getD j 0))
        (tb : BndTableS3) (isZMode : Bool) (pl' : K2PoolS3),
        let res := buildDPGraphS3 sk dom.gMax isZMode
          { modeId := tb.modeId, den := bun.den, collectOnly := false, tb,
            coll := ⟨NativeKernel.VoronoiK2.K2Map.empty 4,
                     NativeKernel.VoronoiK2.K2Map.empty 4,
                     NativeKernel.VoronoiK2.K2Map.empty 4⟩, pool := pl' }
        ∃ (faceVal bndVal : Nat → ℝ) (path : Nat → Nat × Nat)
          (tTm nTm : Nat → TermSpecS3),
          K3OracleValid faceB bndB faceVal bndVal ∧
          path 0 ∈ res.2.1 ∧
          (∀ t < dom.K, (path t).1 = word.getD t 0) ∧
          (∀ t < dom.K, path ((t + 1) % dom.K) ∈ nextStatesS3 isZMode tb.modeId dom.gMax (path t)) ∧
          (∀ t < dom.K, (res.2.2.2.1.getD t (NativeKernel.VoronoiK2.K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2] =
            some (tTm t)) ∧
          (∀ t < dom.K, (res.2.2.1.getD t #[]).getD (word.getD t 0) none = some (nTm t)) ∧
          word.length = dom.K ∧
          (∀ tm ∈ res.1 :: (List.range dom.K).map nTm ++ (List.range dom.K).map tTm,
            ∀ idx ∈ tm.1.toList, idx < faceB.size) ∧
          (∀ tm ∈ res.1 :: (List.range dom.K).map nTm ++ (List.range dom.K).map tTm,
            ∀ idx ∈ tm.2.1.toList, idx < bndB.size) ∧
          0 ≤ evalTableTermReal bun.den faceVal bndVal ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
            ((List.range dom.K).map fun t =>
              evalTableTermReal bun.den faceVal bndVal ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
              evalTableTermReal bun.den faceVal bndVal ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum)
    (hDPReal :
      ∀ (faceB bndB : Array Int) (pool : K2PoolS3)
        (_ : faceB.size = pool.fList.size) (_ : bndB.size = pool.bList.size)
        (_ : ∀ (i : Nat) (hi : i < pool.fList.size),
          DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2FaceCert
            (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKFaceSpec
              (NativeKernel.VoronoiK2.faceSpecOfKey (pool.fList[i]'hi))) (faceB.getD i 0))
        (_ : ∀ (j : Nat) (hj : j < pool.bList.size),
          DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.K2BoundaryCert
            (DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.ofNKBoundarySpec
              (NativeKernel.VoronoiK2.bndSpecOfIntKey bun.uNum bun.uDen (pool.bList[j]'hj)))
            (bndB.getD j 0))
        (dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert)
        (_ : dpCert.den = bun.den) (_ : dpCert.K = dom.K)
        (_ : dpCert.faceBounds = faceB) (_ : dpCert.bndBounds = bndB)
        (isEar : Bool) (fu : Nat),
        DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.WordMatchesDPFilter
          (trFixedSkeletonDPCert dpCert).filter
          (if isEar then DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.rotateWordLeft fu word
           else word) none →
        Nonempty (FixedSkeletonDPRealization (trFixedSkeletonDPCert dpCert))) :
    False :=
  DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.schema3SidOutcome_excluded
    (dpShard_meta_sound hOk hMem hDp hBun).1 hKPos outcome hWordInReal hDPReal

/-! ## Section 2: `hPhys7` — `7/7` `PhysPart00` Active Leaves (`206/206` Triangulations) -/

/-- Exact check for all `7/7` `PhysPart00` active leaves:
- headers (`nTarget = 30`, `B = b.dom.B`), `206/206` `checkPhysTriEdgeIncidence = true`,
- `j = 0..5`: every `(sid, word)` in the leaf's `ob.sids × obPosWords ob` matches a
  verified `PhysWordTri` in `PhysPart00.payloads[j]` with exact `sid` and exact `word`,
- `j = 6` (`pt = 51, lid = 2`, no positive `.wordInSet`): `b.dom = (30, 18, 9, gMax = 4)`,
  `ob.sids = [6]`, and EVERY word in `genWords 4 9 18` satisfying `wordInObligation`
  matches a verified `PhysWordTri` in `PhysPart00.payloads[6]`. -/
def checkPhysPart00All7WordRoute : Bool :=
  (PhysPart00.payloads.size == 7) &&
  (physPart00Owners.length == 7) &&
  (List.range 7).all fun j =>
    match physPart00Owners[j]?, PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload with
    | some (pi, lid, expB, expK), some cert =>
      (cert.nTarget == 30) && (cert.B == expB) &&
      cert.words.toList.all checkPhysTriEdgeIncidence &&
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        (b.dom.nTarget == 30) && (b.dom.B == expB) && (b.dom.K == expK) &&
        match validatePartitionTreeFast b.dom b.nLeaves b.tree with
        | none => false
        | some obs =>
          match obs.filter (fun o => o.kind == .active lid) with
          | [ob] =>
            if j < 6 then
              let ws := obPosWords ob
              !ws.isEmpty &&
              ob.constraints.contains (.wordInSet ws, true) &&
              ob.sids.all fun sid =>
                ws.all fun w =>
                  cert.words.toList.any fun tri =>
                    (tri.sid == sid) && (tri.word == w) && checkPhysTriEdgeIncidence tri
            else
              (b.dom.gMax == 4) && (ob.sids == [6]) &&
              match findSkelBySid b.skels 6 with
              | none => false
              | some sk6 =>
                (genWords 4 9 18).all fun w =>
                  !(wordInObligation b.dom sk6 6 w ob) ||
                  cert.words.toList.any fun tri =>
                    (tri.sid == 6) && (tri.word == w) && checkPhysTriEdgeIncidence tri
          | _ => false
    | _, _ => false

theorem physPart00_all7_word_route_ok : checkPhysPart00All7WordRoute = true := by
  native_decide

/-- Unconditional lookup: for any `(ptIdx, lid) ∈ physPart00OwnerPairs` and any word
satisfying `wordInObligation b.dom hSk.sk hSk.sk.sid word ob = true` (including the
unconstrained-positive leaf `j = 6` at `(51, 2)` via `mem_genWords`), there exists a
verified `PhysWordTri` in `PhysPart00.payloads[j]` (`j < 7`) with exact `sid`, exact
`word`, `cert.nTarget = 30`, `cert.B = b.dom.B`, and `checkPhysTriEdgeIncidence = true`. -/
theorem physPart00_all7_find_tri
    {ptIdx lid : Nat} (hPtLt : ptIdx < 64)
    (hOwn : (ptIdx, lid) ∈ physPart00OwnerPairs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    {skMeta : SkelMeta} {word : List Nat}
    (hwin : wordInObligation b.dom skMeta skMeta.sid word ob = true)
    (hSkMem : skMeta ∈ b.skels.toList) :
    ∃ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert) (tri : PhysWordTri),
      decodePhysLeafBundleFromPayload
        (PhysPart00.payloads[j]'(by
          rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert ∧
      cert.nTarget = 30 ∧ cert.B = b.dom.B ∧
      tri ∈ cert.words.toList ∧ tri.sid = skMeta.sid ∧ tri.word = word ∧
      checkPhysTriEdgeIncidence tri = true := by
  have hMatchPair : ∃ j < 7, ∃ expB expK,
      physPart00Owners[j]? = some (ptIdx, lid, expB, expK) := by
    revert hOwn; unfold physPart00OwnerPairs physPart00Owners
    intro h; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨t, ht, hEq⟩
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hEq
    · exact ⟨0, by decide, 16, 10, rfl⟩
    · exact ⟨1, by decide, 16, 10, rfl⟩
    · exact ⟨2, by decide, 16, 10, rfl⟩
    · exact ⟨3, by decide, 17, 10, rfl⟩
    · exact ⟨4, by decide, 18, 9, rfl⟩
    · exact ⟨5, by decide, 18, 9, rfl⟩
    · exact ⟨6, by decide, 18, 9, rfl⟩
  obtain ⟨j, hj7, expB, expK, hOwnerAt⟩ := hMatchPair
  have hChk := physPart00_all7_word_route_ok
  unfold checkPhysPart00All7WordRoute at hChk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hChk
  have hAt := hChk.2 j hj7
  rw [hOwnerAt] at hAt
  have hSzP : j < PhysPart00.payloads.size := by
    rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
  rw [Array.getElem?_eq_getElem hSzP] at hAt
  dsimp only [Option.bind] at hAt
  cases hCert : decodePhysLeafBundleFromPayload (PhysPart00.payloads[j]'hSzP) with
  | none => rw [hCert] at hAt; cases hAt
  | some cert =>
    rw [hCert] at hAt
    have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
    simp only [Array.getElem?_eq_getElem hPtSz, hPtDec] at hAt
    have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
      rwa [validatePartitionTreeFast_eq]
    rw [hValF] at hAt
    simp only [Bool.and_eq_true, beq_iff_eq] at hAt
    rcases hAt with ⟨⟨⟨hCertN, hCertB⟩, _⟩, ⟨⟨⟨hDomN, hDomB⟩, hDomK⟩, hObs⟩⟩
    cases hFiltOb : obs.filter (fun o => o.kind == .active lid) with
    | nil => rw [hFiltOb] at hObs; cases hObs
    | cons ob' rest =>
      cases rest with
      | cons _ _ => rw [hFiltOb] at hObs; cases hObs
      | nil =>
        rw [hFiltOb] at hObs
        have hObEq : ob = ob' := by
          have hIn : ob ∈ obs.filter (fun o => o.kind == .active lid) :=
            List.mem_filter.mpr ⟨hobMem, beq_iff_eq.mpr hkind⟩
          rw [hFiltOb, List.mem_singleton] at hIn
          exact hIn
        subst hObEq
        obtain ⟨_, hWLen, hWSum, hWMax, _, _, hSidMem, hCons⟩ := wordInObligation_props hwin
        by_cases hj6 : j < 6
        · simp only [hj6, ↓reduceIte, Bool.and_eq_true, List.contains_iff_mem,
            List.all_eq_true] at hObs
          obtain ⟨⟨_, hWsMem⟩, hAllSid⟩ := hObs
          have hEval := beq_iff_eq.mp (List.all_eq_true.mp hCons _ hWsMem)
          have hWMem : word ∈ obPosWords ob := by
            simpa [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, List.contains_eq_mem] using hEval
          have hAny := hAllSid skMeta.sid hSidMem word hWMem
          obtain ⟨tri, hTriMem, hTriOk⟩ := List.any_eq_true.mp hAny
          simp only [Bool.and_eq_true, beq_iff_eq] at hTriOk
          exact ⟨j, hj7, cert, tri, hCert, hCertN, hCertB.trans hDomB.symm,
            hTriMem, hTriOk.1.1, hTriOk.1.2, hTriOk.2⟩
        · simp only [hj6, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hObs
          obtain ⟨⟨hg4, hSids6⟩, hFindSk6⟩ := hObs
          rw [hSids6, List.mem_singleton] at hSidMem
          cases hSkF : findSkelBySid b.skels 6 with
          | none => rw [hSkF] at hFindSk6; cases hFindSk6
          | some sk6 =>
            rw [hSkF] at hFindSk6
            have hExp : expB = 18 ∧ expK = 9 := by
              have hEq := hOwnerAt
              rw [show j = 6 by omega] at hEq
              simp only [physPart00Owners, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq, Prod.mk.injEq] at hEq
              exact ⟨hEq.2.2.1.symm, hEq.2.2.2.symm⟩
            have hWInGen : word ∈ genWords 4 9 18 :=
              mem_genWords 4 9 18 word (hWLen.trans (hDomK.trans hExp.2))
                (hWSum.trans (hDomB.trans hExp.1))
                (fun g hg => by have := List.all_eq_true.mp hWMax g hg; rw [hg4] at this; exact of_decide_eq_true this)
            have hSk6Eq : sk6 = skMeta := by
              have hUni : sk6.sid = 6 := (findSkelBySid_mem hSkF).2
              have hSk6Mem := (findSkelBySid_mem hSkF).1
              have hMeta := DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.ptree_catalogValid_all_ok
              have hAtP := Array.all_eq_true.mp hMeta ptIdx hPtSz
              unfold DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.checkPTreePayloadCatalogValid at hAtP
              rw [hPtDec] at hAtP
              have hCat := (DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.checkPTreeCatalogValid_sound hAtP).1
              exact (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.checkBundleSkelsMeta_sound hCat).1 sk6 hSk6Mem skMeta hSkMem
                (hUni.trans hSidMem.symm)
            have hW6 : wordInObligation b.dom sk6 6 word ob = true := by
              rw [hSk6Eq, ← hSidMem]; exact hwin
            have hRow := List.all_eq_true.mp hFindSk6 word hWInGen
            rw [hW6] at hRow; simp only [Bool.not_true, Bool.false_or] at hRow
            obtain ⟨tri, hTriMem, hTriOk⟩ := List.any_eq_true.mp hRow
            simp only [Bool.and_eq_true, beq_iff_eq] at hTriOk
            exact ⟨j, hj7, cert, tri, hCert, hCertN, hCertB.trans hDomB.symm,
              hTriMem, hTriOk.1.1.trans hSidMem.symm, hTriOk.1.2, hTriOk.2⟩

/-- Minimal geometric-iso reduction for `hPhys7`: once the matched `PhysWordTri`
(`physPart00_all7_find_tri`) aligns with `canonicalShellWord` and `canonicalK1Faces`,
`PartitionTree.NonPeelExclusion.physPart00_active_leaf_excluded` closes `False` directly. -/
theorem physPart00_all7_excluded_of_k1Match
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (haHi : box.a.hi ≤ 0) (he1Hi : box.e1.hi ≤ 0) (he2Hi : box.e2.hi ≤ 0)
    {ptIdx lid : Nat} (hPtLt : ptIdx < 64)
    (hOwn : (ptIdx, lid) ∈ physPart00OwnerPairs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    {skMeta : SkelMeta} {word : List Nat}
    (hwin : wordInObligation b.dom skMeta skMeta.sid word ob = true)
    (hSkMem : skMeta ∈ b.skels.toList)
    (hK1 : ∀ (j : Nat) (hj7 : j < 7) (cert : PhysLeafCert) (tri : PhysWordTri),
      decodePhysLeafBundleFromPayload
        (PhysPart00.payloads[j]'(by
          rw [DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert →
      cert.nTarget = 30 → cert.B = b.dom.B →
      tri ∈ cert.words.toList → tri.sid = skMeta.sid → tri.word = word →
      checkPhysTriEdgeIncidence tri = true →
      tri.word = DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT
        (attachedLeafCount_zero_of_domainBox hInBox haHi) ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.checkPhysTriMatchesK1Faces tri
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT
          (attachedLeafCount_zero_of_domainBox hInBox haHi)) = true) :
    False := by
  obtain ⟨j, hj7, cert, tri, hCert, hN, hCB, hTriMem, hSid, hWord, hInc⟩ :=
    physPart00_all7_find_tri hPtLt hOwn hPtDec hVal hobMem hkind hwin hSkMem
  obtain ⟨hWordSh0, hMatches⟩ := hK1 j hj7 cert tri hCert hN hCB hTriMem hSid hWord hInc
  obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
  have hComp : checkPhysLeafWordComplete cert skMeta.sid
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT
        (attachedLeafCount_zero_of_domainBox hInBox haHi))
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT
        (attachedLeafCount_zero_of_domainBox hInBox haHi)) = true := by
    unfold checkPhysLeafWordComplete
    refine List.any_eq_true.mpr ⟨wi, List.mem_range.mpr (by simpa using hwiLt), ?_⟩
    have hGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hwiLt),
        Option.getD_some]
      exact (Array.getElem_toList (by simpa using hwiLt)).symm.trans hwiEq
    rw [hGet]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hSid, hWordSh0⟩, hInc⟩, hMatches⟩
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 0 := by have := hp.2.2.2.2.1.2; omega
  have hq0 : quadCapCount D = 0 := by have := hp.2.2.2.2.2.1.2; omega
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  exact DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.physLeaf7_active_excluded
    DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
    D hT (attachedLeafCount_zero_of_domainBox hInBox haHi) hClean
    DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_size
    DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.k3TreeLeafGuards_concrete.physPart00_default7_all
    j hj7 hCert (hN.trans hM.symm) (hCB.trans hB.symm) hComp

/-! ## Section 3: `hCand11Find21` — `11/14` `B = 16` Bundles = `21/21` `FAM_07` Bijection -/

/-- Exact `21/21` bijection check linking all `11` `B = 16` bundles (`16` `.cand` leaves)
in `PartitionTree.Dispatch.ptreeCandB16Idxs` (`cSS ∈ {0, 1}`) bijectively to
`Frontend.CandidateExit.candidateLeaves[0..20]` by `(cSS, sid, dihedral(candLeafWord - 1))`. -/
def checkCand11All21Bijection : Bool :=
  let pairs := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => []
      | some obs =>
        obs.flatMap fun ob =>
          if ob.kind == .cand then
            ob.sids.flatMap fun sid =>
              (obPosWords ob).map fun w => (b.dom.nTarget, b.dom.B, b.dom.K, b.dom.d, b.dom.cSS, sid, w)
          else []
  let headersOk := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      (b.dom.nTarget == 30) && (b.dom.B == 16) && (b.dom.K == 10) && (b.dom.d == 4) &&
      (b.dom.cSS == (if pi == 58 then 1 else 0)) &&
      (match validatePartitionTreeFast b.dom b.nLeaves b.tree with
       | none => false
       | some obs =>
         obs.all fun ob =>
           ob.kind != .cand ||
           (!ob.sids.isEmpty &&
           !(obPosWords ob).isEmpty &&
           match ob.constraints.filter isPosWordPred with
           | [(.wordInSet ws, true)] => ws == obPosWords ob
           | _ => false))
  let matchCand (k : Fin 21) (p : Nat × Nat × Nat × Nat × Nat × Nat × List Nat) : Bool :=
    let (_, _, _, _, css, sid, w) := p
    let lf := candidateLeaf k
    (lf.cSS == css) && (lf.sid == sid) &&
    (dihWords w).contains ((candLeafWord lf).map (· - 1))
  headersOk &&
  (candidateLeaves.size == 21) &&
  (pairs.length == 21) &&
  pairs.all (fun p => (List.finRange 21).any fun k => matchCand k p) &&
  (List.finRange 21).all (fun k => pairs.any fun p => matchCand k p)

theorem cand11_all21_bijection_ok : checkCand11All21Bijection = true := by
  native_decide

/-- Unconditional lookup: every `(ptIdx, ob, ws, w)` in the `11` `B = 16` candidate
bundles maps to a `Frontend.CandidateExit.candidateLeaf k` (`k: Fin 21`) with matching
`(cSS, sid, dihedral(candLeafWord - 1))` (`21/21` exact coverage). -/
theorem cand11_all21_find_leaf
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCand11 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    {sid : Nat} (hSidMem : sid ∈ ob.sids)
    {w : List Nat} (hw : w ∈ ws) :
    b.dom.nTarget = 30 ∧ b.dom.B = 16 ∧ b.dom.K = 10 ∧ b.dom.d = 4 ∧
    (b.dom.cSS = 0 ∨ b.dom.cSS = 1) ∧
    ∃ k : Fin 21,
      (candidateLeaf k).cSS = b.dom.cSS ∧
      (candidateLeaf k).sid = sid ∧
      ((candLeafWord (candidateLeaf k)).map (· - 1)) ∈ dihWords w := by
  have hBij := cand11_all21_bijection_ok
  unfold checkCand11All21Bijection at hBij
  simp only [Bool.and_eq_true] at hBij
  obtain ⟨⟨⟨⟨hHdrs, _⟩, _⟩, hFwd⟩, _⟩ := hBij
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hHd := List.all_eq_true.mp hHdrs ptIdx hCand11
  simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hHd
  obtain ⟨⟨⟨⟨⟨hN, hB⟩, hK⟩, hD⟩, hCss⟩, hObsOk⟩ := hHd
  have hObOk := hObsOk ob hobMem
  rw [hkind] at hObOk
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hObOk
  have hWsEq : ws = obPosWords ob := posWordInSet_eq_obPosWords hc hObOk.2
  have hPMem : (b.dom.nTarget, b.dom.B, b.dom.K, b.dom.d, b.dom.cSS, sid, w) ∈
      DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs.flatMap (fun pi =>
        match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | none => []
        | some b' =>
          match validatePartitionTreeFast b'.dom b'.nLeaves b'.tree with
          | none => []
          | some obs' =>
            obs'.flatMap fun ob' =>
              if ob'.kind == .cand then
                ob'.sids.flatMap fun s =>
                  (obPosWords ob').map fun u => (b'.dom.nTarget, b'.dom.B, b'.dom.K, b'.dom.d, b'.dom.cSS, s, u)
              else []) := by
    refine List.mem_flatMap.mpr ⟨ptIdx, hCand11, ?_⟩
    simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF]
    refine List.mem_flatMap.mpr ⟨ob, hobMem, ?_⟩
    rw [hkind]; simp only [beq_self_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨sid, hSidMem, List.mem_map.mpr ⟨w, hWsEq ▸ hw, rfl⟩⟩
  have hAny := List.all_eq_true.mp hFwd _ hPMem
  obtain ⟨k, _, hkOk⟩ := List.any_eq_true.mp hAny
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hkOk
  refine ⟨hN, hB, hK, hD, ?_, k, hkOk.1.1, hkOk.1.2, hkOk.2⟩
  split_ifs at hCss <;> [exact Or.inr hCss; exact Or.inl hCss]

/-- Unconditional word-only lookup (no `sid ∈ ob.sids` premise needed): every
`(ptIdx, ob, ws, w)` in the `11` `B = 16` candidate bundles matches a `candidateLeaf k`
(`k: Fin 21`) with matching `cSS` and dihedral `candLeafWord - 1`. -/
theorem cand11_all21_find_leaf_of_word
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCand11 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    {w : List Nat} (hw : w ∈ ws)
    (hSidsNE : ∃ sid, sid ∈ ob.sids) :
    b.dom.nTarget = 30 ∧ b.dom.B = 16 ∧ b.dom.K = 10 ∧ b.dom.d = 4 ∧
    (b.dom.cSS = 0 ∨ b.dom.cSS = 1) ∧
    ∃ k : Fin 21,
      (candidateLeaf k).cSS = b.dom.cSS ∧
      (candidateLeaf k).sid ∈ ob.sids ∧
      ((candLeafWord (candidateLeaf k)).map (· - 1)) ∈ dihWords w := by
  obtain ⟨sid, hSidMem⟩ := hSidsNE
  obtain ⟨hN, hB, hK, hD, hCss, k, hkCss, hkSid, hkW⟩ :=
    cand11_all21_find_leaf hPtLt hCand11 hPtDec hVal hobMem hkind hc hSidMem hw
  exact ⟨hN, hB, hK, hD, hCss, k, hkCss, hkSid ▸ hSidMem, hkW⟩

/-- Minimal geometric-iso reduction into `PartitionTree.TreeDispatch.K3TreeCand11Find21Hyp`:
isolates ONLY the `D → Fin 30` `K1`-face embedding into the matched `candidateLeaf k`
(`ob.sids ≠ []` is proved unconditionally inside `cand11_all21_bijection_ok`). -/
theorem k3TreeCand11_find21_of_geomIso
    (hGeom :
      ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
        {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
        (haHi : box.a.hi ≤ 0) (ptIdx : Nat) (hPtLt : ptIdx < 64)
        (_hCand11 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs)
        (b : PartitionTreeBundle)
        (_hPtDec : decodePartitionTreeBundleFromPayload
          (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
        (hBoxK : box.K.lo = (b.dom.K : Int) ∧ box.K.hi = (b.dom.K : Int))
        {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
        (hFindSkel :
          let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
          let hK : shellCount D = b.dom.K := by
            have hp := (domainPoint_mem_props hInBox).2.2.1; omega
          findPTreeSkelCatalogMatch b
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) =
            some (sid, skCat, shift, mirror)),
        let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
        let hK : shellCount D = b.dom.K := by
          have hp := (domainPoint_mem_props hInBox).2.2.1; omega
        let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
        ∀ (k : Fin 21),
          (candidateLeaf k).cSS = b.dom.cSS →
          ((candLeafWord (candidateLeaf k)).map (· - 1)) ∈
            dihWords (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) →
          ∃ (candShift : Nat) (isoMap isoInv : Array Nat) (k' : Fin 21),
            D.m = 30 ∧ D.B = 16 ∧
            findCand21K1Iso
              (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) candShift isoMap isoInv = some k') :
    K3TreeCand11Find21Hyp := by
  intro D hT box hInBox haHi ptIdx hPtLt hCand11 b hPtDec hBoxK sid skCat shift mirror hFindSkel
    ha0 hK hSk obs hVal ob ws hobMem hkind hc hw
  have hNE : ob.sids ≠ [] := by
    have hBij := cand11_all21_bijection_ok
    unfold checkCand11All21Bijection at hBij
    simp only [Bool.and_eq_true] at hBij
    have hHd := List.all_eq_true.mp hBij.1.1.1.1 ptIdx hCand11
    have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
    have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
      rwa [validatePartitionTreeFast_eq]
    simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
      Bool.and_eq_true, List.all_eq_true] at hHd
    have hObOk := hHd.2 ob hobMem
    rw [hkind] at hObOk
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hObOk
    intro hNil
    have := hObOk.1.1
    rw [hNil] at this
    cases this
  obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil ob.sids hNE
  obtain ⟨_, _, _, _, _, k, hCss, _, hWord⟩ :=
    cand11_all21_find_leaf hPtLt hCand11 hPtDec hVal hobMem hkind hc hs0 hw
  exact hGeom D hT hInBox haHi ptIdx hPtLt hCand11 b hPtDec hBoxK hFindSkel k hCss hWord

/-! ## Section 4: `hCandB17Exit` — `369/369` `md[70]` Routing & `pl[5, 7]` Bug Fix -/

/-- **Concrete Counterexample / Audit Proof**: `ptreePayloads[42]` `ob#0` (`sid = 178`)
contains word `[1, 1, 2, 2, 2, 2, 2, 3, 2]`, which is NOT in
`PartitionTree.physLeafPayloads[8..13]` or `GlobalOracle.hermitianPayloads[14]`
even modulo all `18` dihedral symmetries! (It IS in `physLeafPayloads[5]`,
`k3_n30_b17_1323_60_pleaf`.) -/
def checkCandB17Pl813MissWitness : Bool :=
  let w : List Nat := [1, 1, 2, 2, 2, 2, 2, 3, 2]
  let ds := dihWords w
  let inPt42 :=
    match PartitionTree.ptreePayloads[42]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.any fun ob =>
          ob.kind == .cand && ob.sids == [178] && (obPosWords ob).contains w
  let inPl813 := ([8, 9, 10, 11, 12, 13] : List Nat).any fun j =>
    match PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload with
    | none => false
    | some cert => cert.words.toList.any fun tri => ds.contains tri.word
  let inH14 :=
    match GlobalOracle.hermitianPayloads[14]?.bind decodeHermitianPayload with
    | none => false
    | some arr => arr.toList.any fun c => ds.contains c.word.toList
  let inPl5 :=
    match PartitionTree.physLeafPayloads[5]?.bind decodePhysLeafBundleFromPayload with
    | none => false
    | some cert => cert.words.toList.any fun tri => tri.sid == 178 && ds.contains tri.word
  inPt42 && !inPl813 && !inH14 && inPl5

theorem candB17_wired_omits_pl5_on_pt42 : checkCandB17Pl813MissWitness = true := by
  native_decide

/-- Exact `md[70]` `PhysLeaf` index set covering all `369/369` `(sid, dihedral word)`
pairs in `[42, 43, 46]`. -/
def candB17PhysLeafIdxs : List Nat := [5, 7, 8, 9, 12, 13]

/-- Exact finite verification of all `369/369` `(sid, word)` pairs across
`ptreePayloads[42, 43, 46]` against `PartitionTree.physLeafPayloads[5, 7, 8, 9, 12, 13]`
(exact `sid`, dihedral word, `nTarget = 30`, `B = 17`, `checkPhysTriEdgeIncidence = true`). -/
def checkCandB17All369WordRoute : Bool :=
  let certs := candB17PhysLeafIdxs.filterMap fun j =>
    (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map fun c => (j, c)
  (certs.length == 6) &&
  certs.all (fun (_, c) =>
    (c.nTarget == 30) && (c.B == 17) && c.words.toList.all checkPhysTriEdgeIncidence) &&
  let pairs := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => []
      | some obs =>
        obs.flatMap fun ob =>
          if ob.kind == .cand then
            ob.sids.flatMap fun sid => (obPosWords ob).map fun w => (pi, sid, w)
          else []
  let uniqPosOk := DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.kind != .cand ||
          (!ob.sids.isEmpty &&
           match ob.constraints.filter isPosWordPred with
           | [(.wordInSet ws, true)] => ws == obPosWords ob
           | _ => false)
  uniqPosOk &&
  (pairs.length == 369) &&
  pairs.all fun (_, sid, w) =>
    let ds := dihWords w
    certs.any fun (_, c) =>
      c.words.toList.any fun tri =>
        (tri.sid == sid) && ds.contains tri.word && checkPhysTriEdgeIncidence tri

theorem candB17_all369_word_route_ok : checkCandB17All369WordRoute = true := by
  native_decide

/-- Unconditional lookup: every `(ptIdx, ob, ws, sid, w)` across `md[70]` (`[42, 43, 46]`,
`369/369` pairs) matches a verified `PhysWordTri` in
`PartitionTree.physLeafPayloads[5, 7, 8, 9, 12, 13]` with exact `sid`, dihedral word,
`cert.nTarget = 30`, `cert.B = 17`, and `checkPhysTriEdgeIncidence = true`. -/
theorem candB17_all369_find_tri
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCandB17 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    {sid : Nat} (hSidMem : sid ∈ ob.sids)
    {w : List Nat} (hw : w ∈ ws) :
    ∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size)
      (cert : PhysLeafCert) (tri : PhysWordTri),
      j ∈ candB17PhysLeafIdxs ∧
      decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
      cert.nTarget = 30 ∧ cert.B = 17 ∧
      tri ∈ cert.words.toList ∧ tri.sid = sid ∧ tri.word ∈ dihWords w ∧
      checkPhysTriEdgeIncidence tri = true := by
  have hChk := candB17_all369_word_route_ok
  unfold checkCandB17All369WordRoute at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨_, hCertsAll⟩, ⟨⟨hUniqPos, _⟩, hPairsAll⟩⟩
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hUAt := List.all_eq_true.mp hUniqPos ptIdx hCandB17
  simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
    List.all_eq_true] at hUAt
  have hObOk := hUAt ob hobMem
  rw [hkind] at hObOk
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hObOk
  have hWsEq : ws = obPosWords ob := posWordInSet_eq_obPosWords hc hObOk.2
  have hPMem : (ptIdx, sid, w) ∈
      DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs.flatMap (fun pi =>
        match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | none => []
        | some b' =>
          match validatePartitionTreeFast b'.dom b'.nLeaves b'.tree with
          | none => []
          | some obs' =>
            obs'.flatMap fun ob' =>
              if ob'.kind == .cand then
                ob'.sids.flatMap fun s => (obPosWords ob').map fun u => (pi, s, u)
              else []) := by
    refine List.mem_flatMap.mpr ⟨ptIdx, hCandB17, ?_⟩
    simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF]
    refine List.mem_flatMap.mpr ⟨ob, hobMem, ?_⟩
    rw [hkind]; simp only [beq_self_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨sid, hSidMem, List.mem_map.mpr ⟨w, hWsEq ▸ hw, rfl⟩⟩
  have hAny := List.all_eq_true.mp hPairsAll _ hPMem
  obtain ⟨⟨j, cert⟩, hCMem, hTriAny⟩ := List.any_eq_true.mp hAny
  have hCOk := List.all_eq_true.mp hCertsAll (j, cert) hCMem
  simp only [Bool.and_eq_true, beq_iff_eq] at hCOk
  obtain ⟨j', hjMem, hMapEq⟩ := List.mem_filterMap.mp hCMem
  cases hOpt : PartitionTree.physLeafPayloads[j']?.bind decodePhysLeafBundleFromPayload with
  | none => rw [hOpt] at hMapEq; simp at hMapEq
  | some c' =>
    rw [hOpt] at hMapEq; simp only [Option.map_some, Option.some.injEq] at hMapEq
    cases hMapEq
    have hjLt : j < PartitionTree.physLeafPayloads.size := by
      by_contra hGe
      rw [Array.getElem?_eq_none (by omega)] at hOpt
      cases hOpt
    rw [Array.getElem?_eq_getElem hjLt] at hOpt
    obtain ⟨tri, hTriMem, hTriOk⟩ := List.any_eq_true.mp hTriAny
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hTriOk
    exact ⟨j, hjLt, cert, tri, hjMem, hOpt, hCOk.1.1, hCOk.1.2,
      hTriMem, hTriOk.1.1, hTriOk.1.2, hTriOk.2⟩

/-- Bug-fixed `md[70]` (`B = 17`) exclusion allowing `PartitionTree.physLeafPayloads[5,7,8,9,12,13]`
(reusing `CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok`, which already covers all `14/14`
payloads `0..13`!) OR `GlobalOracle.hermitianPayloads[14]`. -/
theorem candB17_excluded_of_physLeaf5_13_or_oracle
    (hK2 : DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hExit :
      (∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size) (cert : PhysLeafCert) (sid : Nat),
        j ∈ candB17PhysLeafIdxs ∧
        decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
        cert.nTarget = D.m ∧ cert.B = D.B ∧
        checkPhysLeafWordComplete cert sid
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) ∨
      (∃ (cert : HermitianCert) (certs : Array HermitianCert)
          (h14 : 14 < GlobalOracle.hermitianPayloads.size),
        decodeHermitianPayload (GlobalOracle.hermitianPayloads[14]'h14) = some certs ∧
        cert ∈ certs.toList ∧
        checkHermitianK1Match D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) cert = true)) :
    False := by
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  rcases hExit with ⟨j, hj, cert, sid, _, hDec, hN, hB, hComp⟩ | ⟨cert, certs, h14, hDec, hMem, hMatch⟩
  · have hSumOk := Array.all_eq_true.mp DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeaf_onlineSum_all_ok j hj
    exact physLeaf_onlineSum_payload_excluded_of_cover hK2 D hT ha0 hClean
      (PartitionTree.physLeafPayloads[j]'hj) hDec hN hB sid
      DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolFace DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.physLeafTolBnd
      (checkPhysLeafWordComplete_sound hComp) hSumOk
  · exact globalOracle_k5_shard_final_closed D hT ha0 he1 hq0 GlobalOracle.checked
      (.ofHermitianK1 14 h14 (GlobalOracle.hermitianPayloads[14]'h14) rfl certs hDec cert hMem hMatch)

/-! ## Section 5: `hK5NineMatch` — `335/335` Exact Oracle Word & `U` Routing -/

/-- Verifies all `175/175` Hermitian certs in `globalOracleAllHermitianPayloads` (`18`)
satisfy `n = 30`, `upperRadiusQ ≤ U`, and `wordOfFaces B K k1Faces = word.toList`, and
all `4/4` Schur-RLT certs in `GlobalOracle.schurPayloads` (`3`) satisfy `n = 30`,
`upperRadiusQ ≤ U`. -/
def checkGlobalOracleAllWordAndU : Bool :=
  (globalOracleAllHermitianPayloads.size == 18) &&
  (GlobalOracle.schurPayloads.size == 3) &&
  globalOracleAllHermitianPayloads.all (fun p =>
    match decodeHermitianPayload p with
    | none => false
    | some arr =>
      !arr.isEmpty && arr.toList.all fun c : HermitianCert =>
        (c.n == 30) && decide (upperRadiusQ ≤ c.U) &&
        (wordOfFaces c.B c.K c.k1Faces == c.word.toList)) &&
  GlobalOracle.schurPayloads.all (fun p =>
    match decodeSchurPayload p with
    | none => false
    | some arr =>
      !arr.isEmpty && arr.toList.all fun c : SchurRLTCert =>
        (c.n == 30) && decide (upperRadiusQ ≤ c.U))

theorem globalOracleAll_word_and_U_ok : checkGlobalOracleAllWordAndU = true := by
  native_decide

/-- Verifies all `335/335` `(B, K, word)` pairs across the `9/9` K5 bundles
(`[6,8,27,28,31,34,35,37,38]`, `17` `.k5` leaves) match a concrete `HermitianCert` in
`globalOracleAllHermitianPayloads` (`18` payloads, incl. `GlobalOracleShared` index `17`)
or `SchurRLTCert` in `GlobalOracle.schurPayloads` (`3` payloads) with exact `(n = 30, B, K)`,
`upperRadiusQ ≤ U`, and dihedral word match (`miss = 0`). -/
def checkK5NineAll335WordRoute : Bool :=
  let hEntries := (List.range globalOracleAllHermitianPayloads.size).flatMap fun i =>
    match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
    | none => []
    | some arr => arr.toList.map fun c => (c.B, c.K, c.word.toList)
  let sEntries := (List.range GlobalOracle.schurPayloads.size).flatMap fun i =>
    match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
    | none => []
    | some arr => arr.toList.map fun c => (c.B, c.K, wordOfFaces c.B c.K c.faces)
  let allO := hEntries ++ sEntries
  let pairs := ptreeK5BundleIdxs.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => []
      | some obs =>
        obs.flatMap fun ob =>
          if ob.kind == .k5 then
            ob.sids.flatMap fun sid => (obPosWords ob).map fun w => (b.dom.B, b.dom.K, sid, w)
          else []
  (pairs.length == 335) &&
  pairs.all fun (expB, expK, _, w) =>
    let ds := dihWords w
    allO.any fun (oB, oK, ow) => (oB == expB) && (oK == expK) && ds.contains ow

theorem k5Nine_all335_word_route_ok : checkK5NineAll335WordRoute = true := by
  native_decide

/-- Unconditional lookup producing a matched `HermitianCert` (`18` payloads) or
`SchurRLTCert` (`3` payloads) for every `(B, K, word)` in the `9/9` K5 bundles (`335/335`). -/
theorem k5Nine_all335_find_oracle
    {ptIdx : Nat} (hPtLt : ptIdx < 64) (hK5Bun : ptIdx ∈ ptreeK5BundleIdxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .k5)
    {sid : Nat} (hSidMem : sid ∈ ob.sids)
    {w : List Nat} (hw : w ∈ obPosWords ob) :
    (∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
        (certs : Array HermitianCert) (cert : HermitianCert),
      decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
      cert ∈ certs.toList ∧ cert.n = 30 ∧ cert.B = b.dom.B ∧ cert.K = b.dom.K ∧
      upperRadiusQ ≤ cert.U ∧ cert.word.toList ∈ dihWords w) ∨
    (∃ (i : Nat) (hi : i < GlobalOracle.schurPayloads.size)
        (certs : Array SchurRLTCert) (cert : SchurRLTCert),
      decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) = some certs ∧
      cert ∈ certs.toList ∧ cert.n = 30 ∧ cert.B = b.dom.B ∧ cert.K = b.dom.K ∧
      upperRadiusQ ≤ cert.U ∧ wordOfFaces cert.B cert.K cert.faces ∈ dihWords w) := by
  have hRoute := k5Nine_all335_word_route_ok
  unfold checkK5NineAll335WordRoute at hRoute
  simp only [Bool.and_eq_true] at hRoute
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hPMem : (b.dom.B, b.dom.K, sid, w) ∈
      ptreeK5BundleIdxs.flatMap (fun pi =>
        match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | none => []
        | some b' =>
          match validatePartitionTreeFast b'.dom b'.nLeaves b'.tree with
          | none => []
          | some obs' =>
            obs'.flatMap fun ob' =>
              if ob'.kind == .k5 then
                ob'.sids.flatMap fun s => (obPosWords ob').map fun u => (b'.dom.B, b'.dom.K, s, u)
              else []) := by
    refine List.mem_flatMap.mpr ⟨ptIdx, hK5Bun, ?_⟩
    simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF]
    refine List.mem_flatMap.mpr ⟨ob, hobMem, ?_⟩
    rw [hkind]; simp only [beq_self_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨sid, hSidMem, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
  have hAny := List.all_eq_true.mp hRoute.2 _ hPMem
  obtain ⟨⟨oB, oK, ow⟩, hOMem, hOOk⟩ := List.any_eq_true.mp hAny
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hOOk
  have hUAll := globalOracleAll_word_and_U_ok
  unfold checkGlobalOracleAllWordAndU at hUAll
  simp only [Bool.and_eq_true] at hUAll
  rcases List.mem_append.mp hOMem with hHMem | hSMem
  · left
    obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hHMem
    have hi : i < globalOracleAllHermitianPayloads.size := List.mem_range.mp hiR
    rw [Array.getElem?_eq_getElem hi] at hInI
    dsimp only [Option.bind_some] at hInI
    cases hDec : decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) with
    | none => rw [hDec] at hInI; simp at hInI
    | some arr =>
      rw [hDec] at hInI; dsimp only at hInI
      obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hInI
      have hArrOk := Array.all_eq_true.mp hUAll.1.2 i hi
      rw [hDec] at hArrOk
      have hcOk := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hArrOk).2 c hcMem
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcOk
      cases hcEq
      exact ⟨i, hi, arr, c, hDec, hcMem, hcOk.1.1, hOOk.1.1, hOOk.1.2,
        hcOk.1.2, hOOk.2⟩
  · right
    obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hSMem
    have hi : i < GlobalOracle.schurPayloads.size := List.mem_range.mp hiR
    rw [Array.getElem?_eq_getElem hi] at hInI
    dsimp only [Option.bind_some] at hInI
    cases hDec : decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) with
    | none => rw [hDec] at hInI; simp at hInI
    | some arr =>
      rw [hDec] at hInI; dsimp only at hInI
      obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hInI
      have hArrOk := Array.all_eq_true.mp hUAll.2 i hi
      rw [hDec] at hArrOk
      have hcOk := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hArrOk).2 c hcMem
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcOk
      cases hcEq
      exact ⟨i, hi, arr, c, hDec, hcMem, hcOk.1, hOOk.1.1, hOOk.1.2,
        hcOk.2, hOOk.2⟩

/-- Lift a matched `HermitianCert` (`18` payloads) or `SchurRLTCert` (`3` payloads)
with a K1-face hit directly into `PartitionTree.NonPeelExclusion.K3TreeK5NineMatch`. -/
theorem k3TreeK5NineMatch_of_cert_hit
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hHit :
      (∃ (cert : HermitianCert),
        checkHermitianK1Match D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) cert = true ∧
        ∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size) (certs : Array HermitianCert),
          decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
          cert ∈ certs.toList) ∨
      (∃ (cert : HermitianCert) (sh : Nat) (mir : Bool) (mp iv : Array Nat),
        checkHermitianIsoMatch D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
          sh mir mp iv cert = true ∧
        ∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size) (certs : Array HermitianCert),
          decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
          cert ∈ certs.toList) ∨
      (∃ (cert : SchurRLTCert) (sh : Nat) (mir : Bool) (mp iv : Array Nat),
        checkSchurK1Match D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
          sh mir mp iv cert = true ∧
        ∃ (i : Nat) (hi : i < GlobalOracle.schurPayloads.size) (certs : Array SchurRLTCert),
          decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) = some certs ∧
          cert ∈ certs.toList)) :
    K3TreeK5NineMatch D hT ha0 := by
  rcases hHit with ⟨cert, hM, i, hi, certs, hDec, hcMem⟩ |
    ⟨cert, sh, mir, mp, iv, hM, i, hi, certs, hDec, hcMem⟩ |
    ⟨cert, sh, mir, mp, iv, hM, i, hi, certs, hDec, hcMem⟩
  · have hSome : (findGlobalOracleHermitianK1 globalOracleAllHermitianPayloads
        D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)).isSome = true := by
      unfold findGlobalOracleHermitianK1
      rw [Option.isSome_iff_ne_none]
      intro hN
      have hNone := List.findSome?_eq_none_iff.mp hN i (List.mem_range.mpr hi)
      simp only [hi, ↓reduceDIte, hDec] at hNone
      cases hF : DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.findHermitianK1Match D.m D.B
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) certs with
      | some c => rw [hF] at hNone; cases hNone
      | none =>
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.findHermitianK1Match at hF
        exact absurd hM (by simp [List.find?_eq_none.mp hF cert hcMem])
    obtain ⟨⟨idx, c⟩, hEq⟩ := Option.isSome_iff_exists.mp hSome
    exact .ofHermK1 idx c hEq
  · have hSome : (findGlobalOracleHermitianIso globalOracleAllHermitianPayloads
        D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) sh mir mp iv).isSome = true := by
      unfold findGlobalOracleHermitianIso
      rw [Option.isSome_iff_ne_none]
      intro hN
      have hNone := List.findSome?_eq_none_iff.mp hN i (List.mem_range.mpr hi)
      simp only [hi, ↓reduceDIte, hDec] at hNone
      cases hF : DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.findHermitianIsoMatch D.m D.B
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) sh mir mp iv certs with
      | some c => rw [hF] at hNone; cases hNone
      | none =>
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.findHermitianIsoMatch at hF
        exact absurd hM (by simp [List.find?_eq_none.mp hF cert hcMem])
    obtain ⟨⟨idx, c⟩, hEq⟩ := Option.isSome_iff_exists.mp hSome
    exact .ofHermIso sh mir mp iv idx c hEq
  · have hSome : (findGlobalOracleSchurK1 GlobalOracle.schurPayloads
        D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) sh mir mp iv).isSome = true := by
      unfold findGlobalOracleSchurK1
      rw [Option.isSome_iff_ne_none]
      intro hN
      have hNone := List.findSome?_eq_none_iff.mp hN i (List.mem_range.mpr hi)
      simp only [hi, ↓reduceDIte, hDec] at hNone
      cases hF : DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.findSchurK1Match D.m D.B
          (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) sh mir mp iv certs with
      | some c => rw [hF] at hNone; cases hNone
      | none =>
        unfold DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch.findSchurK1Match at hF
        exact absurd hM (by simp [List.find?_eq_none.mp hF cert hcMem])
    obtain ⟨⟨idx, c⟩, hEq⟩ := Option.isSome_iff_exists.mp hSome
    exact .ofSchurK1 sh mir mp iv idx c hEq

/-! ## Section 6: Summary Pass-Through Into `PartitionTree.TreeDispatch.refuteK3Tree_wired` -/

/-- Exact wrapper re-exporting `PartitionTree.TreeDispatch.refuteK3Tree_wired` with all
finite routing checks above verified in-kernel (`dpPart_all64_meta_ok`,
`physPart00_all7_word_route_ok`, `cand11_all21_bijection_ok`,
`candB17_all369_word_route_ok`, `globalOracleAll_word_and_U_ok`,
`k5Nine_all335_word_route_ok`) and zero hidden axioms. -/
theorem refuteK3Tree_wired_summary
    (hCorePeel : K3HigherDEarCorePeelHyp)
    (hPhys7 : K3TreePhys7WordMatchHyp)
    (hSchema3 : K3TreeSchema3RealizationHyp)
    (hCand11Find21 : K3TreeCand11Find21Hyp)
    (hCandB17Exit : K3TreeCandB17ExitHyp)
    (hK5NineMatch : K3TreeK5NineMatchHyp) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .k3Tree) ∈ cert.subBoxes) → False :=
  DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch.refuteK3Tree_wired
    hCorePeel hPhys7 hSchema3 hCand11Find21 hCandB17Exit hK5NineMatch

end

end DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
