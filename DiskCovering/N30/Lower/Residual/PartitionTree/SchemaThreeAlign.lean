module

public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
public import DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
public import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
public import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
public import DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.ShardGuards
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
meta import DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
meta import DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
meta import DiskCovering.N30.Lower.Residual.PartitionTree.D3Align

/-!
Schema-3 Engine-3 (`cSS = 1`, `120/120` active leaves across `7` bundles, `157/157`
`(leaf, sid)` pairs) closure, static metadata verification for all `64/64` `DPPart00..07`
bundles (`1,039/1,039` active leaves) and ALL `2,054/2,054` `SkelBank00` skeletons,
and table-free `SkelS3CoreAlign → SkelS3CoverAlign` realization across
`d ∈ {2, 3, 4, 5}`, `cSS ∈ {0, 1}`, `modeId ∈ {0, 1, 4, 5}`, `isZMode ∈ {false, true}`,
`mirror ∈ {false, true}`.

1. **Static metadata & `SkelBank00` well-formedness (`native_decide`)**:
   - `skelBank_all2054_wf_ok`: all `2,054/2,054` skeletons satisfy `checkSkelS3WF`,
     including exact Euler face count `ddd + sdd + Kp + ears = 2*d + K - 2`,
     exact `(fu, fm, fv)` ear geometry for `cSS = 1`, `portType` alignment, and
     exact abstract interior edge-type & `od` antisymmetry across all `(ddd, sdd, dss, ear)`.
   - `dpPart_all64_staticMeta_ok`: all `64/64` bundles / `1,039/1,039` active DP leaves
     (`919` Engine-0 across `57` bundles, `120` Engine-3 across `7` bundles:
     `pt ∈ {57, 58, 59, 60, 61, 62, 63}`, including `9` leaves of `pt = 59`) satisfy:
     `0 < bun.den`, `uNum = 218039432`, `uDen = 1000000000`, `3 ≤ K`, `2 ≤ d ≤ 5`,
     `gMax < 2^16`, `0 < B`, `cSS = 0 → regime ≠ .all`, `cSS = 1 → regime = .all`,
     `1 ≤ lf.refs.size ≤ 3`, uniform `modeId` across `lf.refs` (`{0,1}` / `{4,5}`),
     and every `sid ∈ ob.sids` matches `(K, d, cSS)` in `SkelBank00`.
   - `dpPart_e3_all120_fixed_ok`: all `120/120` Engine-3 leaves (`157/157` `(leaf, sid)` pairs,
     including `pt = 59`) pass `checkOneLeafSidS3Fixed` (`earCarryG:= if t == 1 then gFu else 0`).
2. **Engine-3 `buildDPGraphS3` `earCore` semantics & telescoping**:
   - `buildDPGraphS3_earCore_spec` proving `res.2.2.2.2.1 (gf, gm, gv)` models
     `earCoreEmits sk m gf gm gv` for all `gf ≤ gMax, 1 ≤ gm ≤ gMax, gv ≤ gMax`.
   - `SkelS3CoverAlignE3`: fixes the unused `hEarFmPos` indexing bug in
     `PartitionTree.SchemaThreeReal.SkelS3CoverAlign` (`1 ≤ execWord.getD 1 0` instead of
     `1 ≤ execWord.getD m.fm 0`, required for the `132/157` Engine-3 skeletons with `fu ≠ 0`!).
   - `checkOneLeafSidS3Fixed_bound_sound`, `schema3BoundOutcome_engine3_excluded_of_align`,
     `checkK3Schema3BundleFixed_engine3_excluded_of_align`, and
     `checkK3Schema3BundleFixed_all1039_excluded_of_align`.
3. **Table-free `SkelS3CoreAlign → SkelS3CoverAlign` (`d ∈ {2,3,4,5}`, `cSS ∈ {0,1}`, `mirror`)**:
   - `skelS3CoverAlign_mirror_of_reflect` and `skelS3CoverAlignE3_mirror_of_reflect`
     (lifting `mirror = false` on `optReflectCover true D` to `mirror = true` on `D`).
   - `skelS3CoverAlign_of_coreAlign` and `skelS3CoverAlignE3_of_coreAlign` constructing
     the complete outer ring (`ssoFaces`, `fanF`, `emittedBnds`, `oWide`/`o4`/`o3`,
     `vRole`, `edgeFT`, `hFacesEq`, `hBndsEq`, `faceIdx_perm`, `bndIdx_perm`,
     `face_match`, `bnd_match`, `hIntVerts`) from pure central-core `SkelS3CoreAlign`.
4. **Direct `SkelS3CoreAlign` bridges**:
   - `d3CleanCoreAlign_to_skelS3CoreAlign`: direct bridge from
     `PartitionTree.CoverIso.D3CleanCoreAlign` (reusing `PartitionTree.D3Align`).
   - `d2_cSS0_coreAlign`: direct unconditional `d = 2, cSS = 0` (`pt = 23`) constructor.
5. **Top-level plug-in theorems for `PartitionTree.TreeDispatch`**:
   - `K3TreeSchema3CoreAlignHyp` and `checkK3Schema3Bundle_engine0_excluded_of_coreAlign`,
     `checkK3Schema3BundleFixed_engine3_excluded_of_coreAlign`,
     `k3TreeSchema3Real_engine0_of_coreAlign`.
-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map K2Memo K2Key FaceKey BndKeyInt)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3 (V301 E301 sortDedupOrd cmpIntList)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves
  (SkelS3 SkelMetaS3 DPBundleS3 DPLeafS3 DPTableRefS3 BndTableS3 K2PoolS3 TBS3 TermSpecS3
   mkSkelMetaS3 mkBndTableS3 edgeTagS3 statesS3 statesForModeS3 nextStatesS3
   mergeTmS3 buildDPGraphS3 evalPoolOnlineS3 evalWordOneTableS3
   compileConstraintsS3 mergeTableTermsArr decodeSkelS3 decodeSkelBankS3 decodeDPBundleS3
   collectKeysS3 checkOneLeafSidS3 checkK3Schema3BundleWithMemo)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (GlobalDualWeights ownerStep ownerPrev)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2BoundaryCert BoundaryWeightAlignment)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites attachedLeafCount oooBoundaryEdges fanDegree
   boundaryEdgeFace boundaryEdgeApex boundaryEdgeApex_mem_boundary_or_shell
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior DeepSites_card
   shell_union_deep_eq_interior site_trichotomy mem_DeepSites_iff seven_le_boundary)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (oracleBoundVal)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (centralFaces centralFaces_card_eq ssoFaces sooFacesClean clean_face_partition
   centralPatch_size_eq_shellCount dihedralShellIdx ownerStep_val outsideFace_directedEdges
   boundaryEdgeFace_directedEdges)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (DPFilterSpec DPTransEdge DPState TableTermSpec SkelMeta
   evalTableTermReal wordInObligation wordInObligation_props
   checkFixedSkeletonDP fixed_skeleton_dp_excluded)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound ofNKFaceSpec ofNKBoundarySpec)
open DiskCovering.N30.Lower.Residual.Bridges.NativeAuxGlobal
  (ofNKDomainSpec ofNKLeafObligation)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves
  (NKK2MemoSound evalPoolOnlineS3_sound nk_checkFixedSkeletonDPBucketed_sound
   compileConstraintsS3_sound trFixedSkeletonDPCert)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (WordMatchesDPFilter expectedEarCarryG)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord
   dualFaceWeight_le_of_shiftedFaceKey dualBoundaryWeight_le_of_shiftedBndKey
   k301_fullComplex_telescoping_of_gaugeShifted)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (k2BoundaryCert_mirror_swap)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (canonicalDihedralWord_length canonicalDihedralWord_getD canonicalDihedralWord_sum_of_clean)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (rotateWordLeft rotateWordLeft_length rotateWordLeft_getD)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectFaceEquiv reflectFaceEquiv_val reflectBoundaryEquiv reflectEdgeEquiv
   reflectBoundaryEquiv_owner reflectBoundaryEquiv_next_next
   reflectCover_B reflectCover_interiorSites reflectCover_ShellSites reflectCover_DeepSites
   reflectCover_shellCount reflectCover_deepCount reflectCover_residualTarget
   reflectCover_attachedLeafCount reflectCover_isOOOBoundaryEdge_iff
   reflectCover_directedEdge_swap)
open DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso (optReflectCover)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso
  (C30 dirE cPatch cRing cBOf prev_next_mod add_mod_sub_cancel
   cRing_shell cRing_inj cRing_surj posTri_of_dir sso_dir_eq clean_outer_step
   clean_bnd_partition fanDeg_lt_B D3CleanCoreAlign)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal
  (k2MapWF_empty nkK2Map_insert_wf_find nkK2Map_insert_cap_le
   K2PoolS3WF K2PoolS3Extends k2PoolS3_empty_wf k2PoolS3Extends_refl k2PoolS3Extends_trans
   FaceEmitS3 BndEmitS3 TermS3Models termS3Models_mono termS3Models_empty termS3Models_merge
   TBS3Ok evalF_spec evalF_spec_prod
   dddFaceEmits sddFaceEmits nodeIntEmits transEmits earCoreEmits emitsPiNum
   statesForModeS3_nodup buildDPGraphS3_spec buildStepS3_foldl_wf_extends
   schema3_word_path_exists schema3_dp_rollout_of_filter
   eLxLeS3Signed eLxLeS3Signed_swap SkelS3EdgeSpec SkelS3CoverAlign
   buildGlobalDualWeightsS3 schema3_telescoping_of_align
   Schema3BoundOutcome schema3BoundOutcome_engine0_excluded_of_align
   checkOneLeafSidS3Fixed checkOneLeafSidS3_bound_sound
   checkK3Schema3Bundle_engine0_excluded_of_align)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: Static Metadata Checks (`64/64` Bundles, `2,054/2,054` Skeletons) & Fixed Bundler -/

/-- Abstract directed interior edges `(u, v, ftS, ftO, od)` of a `SkelS3`,
with vertex ids encoded as `0..K-1` for shell sites and `K..K+d-1` for deep sites. -/
def skelS3AbstractEdges (sk : SkelS3) : List (Nat × Nat × Nat × Nat × Int) :=
  let K := sk.K
  let Kp := sk.Kp
  let isEar := sk.cSS == 1
  let dId (dj : Nat) := K + dj
  let zp (i : Nat) : Int :=
    if !isEar then (if sk.hShell.getD i 0 ≥ 4 then 1 else 0)
    else (if sk.portType.getD i 0 ≥ 1 then 1 else 0)
  let dddEs : List (Nat × Nat × Nat × Nat × Int) := sk.dddEdgeNbrs.toList.flatMap fun (d0, d1, d2, f12, f20, f01) =>
    [(dId d1, dId d2, 1, f12, 0), (dId d2, dId d0, 1, f20, 0), (dId d0, dId d1, 1, f01, 0)]
  let sddEs : List (Nat × Nat × Nat × Nat × Int) := (List.range K).flatMap fun i =>
    (sk.sddEdgeNbrs.getD i #[]).toList.flatMap fun (du, dv, fd, fsv, fsu) =>
      [(dId du, dId dv, 3, fd, 0), (dId dv, i, 3, fsv, 0), (i, dId du, 3, fsu, 0)]
  let dssEs := (List.range Kp).flatMap fun u =>
    let fu := sk.i2f.getD u 0
    let fv := sk.i2f.getD ((u + 1) % Kp) 0
    let fPrev := sk.i2f.getD ((u + Kp - 1) % Kp) 0
    let fNext := sk.i2f.getD ((u + 2) % Kp) 0
    let dj := sk.dssDeep.getD u 0
    let ls := sk.dssLeftIsSdd.getD u false
    let rs := sk.dssRightIsSdd.getD u false
    let odR : Int := if rs then 0 else zp fu - zp fNext
    let odL : Int := if ls then 0 else zp fv - zp fPrev
    let earHere := isEar && (sk.ears.any fun (r, _) => r == u)
    [(fv, dId dj, 2, if rs then 3 else 2, odR),
     (dId dj, fu, 2, if ls then 3 else 2, odL),
     (fu, fv, 2, if earHere then 6 else 5, 0)]
  let earEs : List (Nat × Nat × Nat × Nat × Int) := sk.ears.toList.flatMap fun (rep, fm) =>
    let fu := sk.i2f.getD rep 0
    let fv := sk.i2f.getD ((rep + 1) % Kp) 0
    [(fm, fv, 6, 5, 0), (fv, fu, 6, 2, 0), (fu, fm, 6, 5, 0)]
  dddEs ++ sddEs ++ dssEs ++ earEs

/-- Strict checkable well-formedness of a `SkelS3` from `SkelBank00`. -/
def checkSkelS3WF (sk : SkelS3) : Bool :=
  let K := sk.K; let d := sk.d; let Kp := sk.Kp
  let hdr := (3 ≤ K) && (2 ≤ d) && (d ≤ 5) && (sk.cSS ≤ 1) &&
    (sk.i2f.size == Kp) && (sk.hShell.size == K) && (sk.degD.size == d) &&
    (sk.portType.size == K) && (sk.shellAdjDeep.size == K) &&
    (sk.dssDeep.size == Kp) && (sk.dssLeftIsSdd.size == Kp) &&
    (sk.dssRightIsSdd.size == Kp) && (sk.sddEdgeNbrs.size == K)
  let earOk :=
    if sk.cSS == 0 then
      (sk.ears.size == 0) && (Kp == K) && (sk.i2f.toList == List.range K)
    else
      match sk.ears.toList with
      | [(rep, fm)] =>
        (Kp + 1 == K) && (rep < Kp) &&
        let fu := sk.i2f.getD rep 0
        let fv := sk.i2f.getD ((rep + 1) % Kp) 0
        (fm == (fu + 1) % K) && (fv == (fu + 2) % K) &&
        (sk.i2f.toList == (List.range K).filter (· != fm)) &&
        (sk.hShell.getD fm 0 == 2) &&
        ((List.range K).all fun i =>
          if i == fm then true
          else
            let h := sk.hShell.getD i 0
            let hAdj := if i == fu || i == fv then h - 1 else h
            (sk.portType.getD i 0 ≥ 1) == (hAdj ≥ 4))
      | _ => false
  let sddSum := (sk.sddEdgeNbrs.toList.map (·.size)).sum
  let euler := sk.dddEdgeNbrs.size + sddSum + Kp + sk.ears.size == 2 * d + K - 2
  let dddB := sk.dddEdgeNbrs.all fun (d0, d1, d2, f12, f20, f01) =>
    (d0 < d) && (d1 < d) && (d2 < d) && (d0 != d1) && (d1 != d2) && (d0 != d2) &&
    (f12 == 1 || f12 == 3) && (f20 == 1 || f20 == 3) && (f01 == 1 || f01 == 3)
  let sddB := sk.sddEdgeNbrs.all fun row =>
    row.all fun (du, dv, fd, fsv, fsu) =>
      (du < d) && (dv < d) && (du != dv) &&
      (fd == 1 || fd == 3) && (fsv == 2 || fsv == 3) && (fsu == 2 || fsu == 3)
  let dssB := sk.dssDeep.all (· < d)
  let absEs := skelS3AbstractEdges sk
  let shellCycleEs := (List.range K).map fun i =>
    let ftO := if sk.cSS == 1 && sk.ears.any (fun (r, fm) =>
      let fu := sk.i2f.getD r 0; i == fu || i == fm) then 6 else 2
    ((i + 1) % K, i, 5, ftO, (0 : Int))
  let pool := absEs ++ shellCycleEs
  let pairOk := absEs.all fun (u, v, ftS, ftO, od) =>
    if ftO == 5 then shellCycleEs.contains (v, u, 5, ftS, 0)
    else pool.contains (v, u, ftO, ftS, -od)
  hdr && earOk && euler && dddB && sddB && dssB && pairOk

def checkSkelBankS3WF : Bool :=
  match SkelBank00.skel_bank_2054.decode with
  | none => false
  | some sd =>
    match DiskCovering.N30.Lower.NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
    | none => false
    | some (sks, _) => (sks.size == 2054) && sks.all checkSkelS3WF

theorem skelBank_all2054_wf_ok : checkSkelBankS3WF = true := by
  native_decide

theorem skelBank_wf_of_find
    {skelData : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSkDec : SkelBank00.skel_bank_2054.decode = some skelData)
    (hSb : decodeSkelBankS3 skelData = some sb)
    {key : Array Int} {sk : SkelS3} (hFind : sb.find? key = some sk) :
    checkSkelS3WF sk = true := by
  have h := skelBank_all2054_wf_ok
  unfold checkSkelBankS3WF at h
  rw [hSkDec] at h; dsimp only at h
  unfold decodeSkelBankS3 at hSb
  cases hRead : DiskCovering.N30.Lower.NativeKernel.IntStream.readArray decodeSkelS3 skelData 0 with
  | none => rw [hRead] at h; cases h
  | some pr =>
    rcases pr with ⟨sks, p⟩
    rw [hRead] at h hSb; dsimp only at h hSb
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    by_cases hSz : (p != skelData.size) = true
    · simp only [Bind.bind, Option.bind, hSz, ↓reduceIte] at hSb; cases hSb
    · simp only [Bind.bind, Option.bind, hSz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hSb
      subst hSb
      have hFold : ∀ (L : List SkelS3) (m0 : K2Map (Array Int) SkelS3),
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => checkSkelS3WF s = true) m0.buckets →
          (∀ s ∈ L, checkSkelS3WF s = true) →
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => checkSkelS3WF s = true)
            (L.foldl (fun (m : K2Map (Array Int) SkelS3) s =>
              m.insert #[Int.ofNat s.K, Int.ofNat s.d, Int.ofNat s.cSS, Int.ofNat s.sid] s) m0).buckets := by
        intro L; induction L with
        | nil => intro _ hm _; exact hm
        | cons s rest ih =>
          intro m0 hm hL
          simp only [List.foldl_cons]
          exact ih _ (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_insert_entrySound hm (hL s List.mem_cons_self))
            (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      have hEnt := hFold sks.toList (K2Map.empty (max 64 (sks.size * 2)))
        (DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_empty_entrySound _ _)
        (fun s hs => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
          exact (Array.all_eq_true.mp h.2) i (by simpa using hi))
      rw [Array.foldl_toList] at hEnt
      exact DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_find?_sound (by
        intro a b hab
        change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
          a.getD i 0 == b.getD i 0) = true at hab
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i
            (fun j => a.getD j 0 == b.getD j 0) = true →
            ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
          intro n i; induction hk : n - i generalizing i with
          | zero => intro _ _ h1 h2; omega
          | succ _ ih =>
            intro ha j hj1 hj2
            rw [NativeKernel.IntStream.allIdxAux] at ha
            simp only [show i < n by omega, ↓reduceIte] at ha
            cases hbi : (a.getD i 0 == b.getD i 0) with
            | false => rw [hbi] at ha; cases ha
            | true =>
              rw [hbi] at ha
              exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
        apply Array.ext hab.1; intro i hi1 hi2
        simpa [Array.getD, hi1, hi2] using hAll a.size 0 hab.2 i (Nat.zero_le _) hi1) hEnt hFind

/-- Static metadata check across all `64/64` `DPPart00..07` bundles (`1,039/1,039` active
DP leaves: `919` Engine-0 across `57` bundles, `120` Engine-3 across `7` bundles). -/
def checkDPShardStaticMeta (sb : K2Map (Array Int) SkelS3)
    (dpPayloads : Array Payload) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun (li, pi) =>
    match dpPayloads[li]?.bind (fun p => p.decode >>= decodeDPBundleS3),
          PartitionTree.ptreePayloads[pi]?.bind (fun p => p.decode >>=
            DiskCovering.N30.Lower.NativeKernel.VoronoiK3.decodePartitionTreeBundle) with
    | some bun, some ptb =>
      let dom := ptb.dom
      let hdr := (0 < bun.den) && (bun.uNum == 218039432) && (bun.uDen == 1000000000) &&
        (3 ≤ dom.K) && (2 ≤ dom.d) && (dom.d ≤ 5) && (dom.cSS ≤ 1) &&
        (dom.gMax < 2 ^ 16) && (0 < dom.B) &&
        (if dom.cSS == 0 then dom.regime != .all else dom.regime == .all) &&
        (bun.nTarget == dom.nTarget) && (bun.B == dom.B) && (bun.K == dom.K) &&
        (bun.d == dom.d) && (bun.gMax == dom.gMax) && (bun.cSS == dom.cSS)
      match DiskCovering.N30.Lower.NativeKernel.VoronoiK3.validatePartitionTree dom ptb.nLeaves ptb.tree with
      | none => false
      | some obs =>
        let leafMap := bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf =>
          m.insert #[Int.ofNat lf.leafId] lf) (K2Map.empty (max 32 (bun.leaves.size * 2)))
        let obsOk := obs.all fun ob =>
          match ob.kind with
          | .active lid =>
            match leafMap.find? #[Int.ofNat lid] with
            | none => true
            | some lf =>
              (!lf.refs.isEmpty) && (lf.refs.size ≤ 3) &&
              let m0 := (bun.baseTables.getD (lf.refs.getD 0 default).bid default).modeId
              (if dom.cSS == 0 then (m0 == 0 || m0 == 1) else (m0 == 4 || m0 == 5)) &&
              (lf.refs.all fun rf =>
                (rf.bid < bun.baseTables.size) &&
                ((bun.baseTables.getD rf.bid default).modeId == m0)) &&
              (ob.sids.all fun sid =>
                match sb.find? #[Int.ofNat dom.K, Int.ofNat dom.d,
                    Int.ofNat dom.cSS, Int.ofNat sid] with
                | none => false
                | some sk => (sk.cSS == dom.cSS) && (sk.K == dom.K) && (sk.d == dom.d))
          | _ => true
        hdr && obsOk
    | _, _ => false

def checkDPPartAll64StaticMeta : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind decodeSkelBankS3 with
  | none => false
  | some sb =>
    checkDPShardStaticMeta sb DPPart00.payloads DPCheckHelper.dpPart00Pairs &&
    checkDPShardStaticMeta sb DPPart01.payloads DPCheckHelper.dpPart01Pairs &&
    checkDPShardStaticMeta sb DPPart02.payloads DPCheckHelper.dpPart02Pairs &&
    checkDPShardStaticMeta sb DPPart03.payloads DPCheckHelper.dpPart03Pairs &&
    checkDPShardStaticMeta sb DPPart04.payloads DPCheckHelper.dpPart04Pairs &&
    checkDPShardStaticMeta sb DPPart05.payloads DPCheckHelper.dpPart05Pairs &&
    checkDPShardStaticMeta sb DPPart06.payloads DPCheckHelper.dpPart06Pairs &&
    checkDPShardStaticMeta sb DPPart07.payloads DPCheckHelper.dpPart07Pairs

theorem dpPart_all64_staticMeta_ok : checkDPPartAll64StaticMeta = true := by
  native_decide

/-- Exact `DPPart00..07` metadata soundness extractor for any `(li, pi)` bundle. -/
theorem dpPart_staticMeta_sound
    {_skelData dp pt : Array Int} {sb : K2Map (Array Int) SkelS3}
    {dpPayloads : Array Payload} {pairs : List (Nat × Nat)}
    (hShard : checkDPShardStaticMeta sb dpPayloads pairs = true)
    {li pi : Nat} (hMem : (li, pi) ∈ pairs)
    (hDp : dpPayloads[li]?.bind (fun p : Payload => p.decode) = some dp)
    (hPt : PartitionTree.ptreePayloads[pi]?.bind (fun p : Payload => p.decode) = some pt)
    {bun : DPBundleS3} (hBun : decodeDPBundleS3 dp = some bun)
    {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle pt = some ptb)
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs) :
    (0 < bun.den ∧ bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧
     3 ≤ ptb.dom.K ∧ 2 ≤ ptb.dom.d ∧ ptb.dom.d ≤ 5 ∧ ptb.dom.cSS ≤ 1 ∧
     ptb.dom.gMax < 2 ^ 16 ∧ 0 < ptb.dom.B ∧
     (ptb.dom.cSS = 0 → ptb.dom.regime ≠ .all) ∧
     (ptb.dom.cSS = 1 → ptb.dom.regime = .all)) ∧
    (∀ ob ∈ obs, ∀ lid, ob.kind = .active lid → ∀ lf,
      (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
        m.insert #[Int.ofNat lf'.leafId] lf')
        (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf →
      (1 ≤ lf.refs.size ∧ lf.refs.size ≤ 3) ∧
      (∀ r1 r2 : DPTableRefS3, r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
        (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId) ∧
      (∀ r ∈ lf.refs.toList,
        if ptb.dom.cSS = 0 then
          (bun.baseTables.getD r.bid default).modeId = 0 ∨ (bun.baseTables.getD r.bid default).modeId = 1
        else
          (bun.baseTables.getD r.bid default).modeId = 4 ∨ (bun.baseTables.getD r.bid default).modeId = 5) ∧
      (∀ sid ∈ ob.sids, ∀ sk,
        sb.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
          Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk →
        sk.cSS = ptb.dom.cSS ∧ sk.K = ptb.dom.K ∧ sk.d = ptb.dom.d)) := by
  have hPair := List.all_eq_true.mp hShard (li, pi) hMem
  dsimp only at hPair
  have hBindDp : dpPayloads[li]?.bind (fun p => p.decode >>= decodeDPBundleS3) = some bun := by
    cases hArr : dpPayloads[li]? with
    | none => simp [hArr] at hDp
    | some p => simp only [hArr, Option.bind_some] at hDp ⊢; rw [hDp]; exact hBun
  have hBindPt : PartitionTree.ptreePayloads[pi]?.bind (fun p => p.decode >>=
      NativeKernel.VoronoiK3.decodePartitionTreeBundle) = some ptb := by
    cases hArr : PartitionTree.ptreePayloads[pi]? with
    | none => simp [hArr] at hPt
    | some p => simp only [hArr, Option.bind_some] at hPt ⊢; rw [hPt]; exact hPtb
  rw [hBindDp, hBindPt] at hPair; dsimp only at hPair
  rw [hVal] at hPair; dsimp only at hPair
  simp only [Bool.and_eq_true] at hPair
  obtain ⟨hHdr, hObs⟩ := hPair
  simp only [beq_iff_eq, decide_eq_true_eq] at hHdr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDen, hUN⟩, hUD⟩, hK3⟩, hD2⟩, hD5⟩, hCSS⟩, hGM⟩, hBPos⟩, hReg⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hHdr
  refine ⟨⟨hDen, hUN, hUD, hK3, hD2, hD5, hCSS, hGM, hBPos,
    fun h0 => by rw [h0] at hReg; exact bne_iff_ne.mp (by simpa using hReg),
    fun h1 => by rw [h1] at hReg; exact beq_iff_eq.mp (by simpa using hReg)⟩,
    fun ob hob lid hkind lf hLf => ?_⟩
  have hOb := List.all_eq_true.mp hObs ob hob
  have hLf' : (Array.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
      m.insert #[Int.ofNat lf'.leafId] lf') (K2Map.empty (max 32 (bun.leaves.size * 2)))
      bun.leaves).find? #[Int.ofNat lid] = some lf := hLf
  rw [hkind] at hOb; dsimp only at hOb
  rw [hLf'] at hOb; dsimp only at hOb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOb
  obtain ⟨⟨hNE, hLe3⟩, ⟨hMd0, hAllR⟩, hAllS⟩ := hOb
  have hPos : 1 ≤ lf.refs.size := by
    rcases Nat.eq_zero_or_pos lf.refs.size with hz | hp
    · simp [Array.isEmpty, hz] at hNE
    · exact hp
  have hEq0 : ∀ r ∈ lf.refs.toList,
      (bun.baseTables.getD r.bid default).modeId =
        (bun.baseTables.getD (lf.refs.getD 0 default).bid default).modeId := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hAt := (Array.all_eq_true.mp hAllR) i (by simpa using hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at hAt
    exact hAt.2
  refine ⟨⟨hPos, hLe3⟩,
    fun r1 r2 h1 h2 => (hEq0 r1 h1).trans (hEq0 r2 h2).symm,
    fun r hr => by
      rw [hEq0 r hr]
      by_cases h0 : ptb.dom.cSS = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hMd0 ⊢
        exact hMd0
      · have h1 : ptb.dom.cSS = 1 := by omega
        simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true, beq_iff_eq, show (1 = 0) ↔ False by decide] at hMd0 ⊢
        exact hMd0,
    fun sid hsid sk hSk => by
      have hS := List.all_eq_true.mp hAllS sid hsid
      rw [hSk] at hS
      simp only [Bool.and_eq_true, beq_iff_eq] at hS
      exact ⟨hS.1.1, hS.1.2, hS.2⟩⟩

/-- Drop-in fixed counterpart of `NativeKernel.VoronoiK3Leaves.checkK3Schema3BundleWithMemo`
calling `checkOneLeafSidS3Fixed` (`earCarryG:= if t == 1 then gFu else 0`). -/
def checkK3Schema3BundleFixedWithMemo (dpData ptreeData : Array Int)
    (skelBank : K2Map (Array Int) SkelS3) (memo0 : K2Memo)
    (tolOrd : Int := S / 50000) (tolCut : Int := S / 50000) :
    Option (Nat × Nat × K2Memo) := do
  let bun ← decodeDPBundleS3 dpData
  let ptb ← NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData
  let dom := ptb.dom
  if bun.nTarget != dom.nTarget || bun.B != dom.B || bun.K != dom.K ||
     bun.d != dom.d || bun.gMax != dom.gMax || bun.cSS != dom.cSS ||
     bun.uNum != 218039432 || bun.uDen != 1000000000 || bun.den ≤ 0 then none
  else
    let obs ← NativeKernel.VoronoiK3.validatePartitionTree dom ptb.nLeaves ptb.tree
    let mut btUniv : Array (Array V301 × Array E301 × Array V301) := #[]
    for bt in bun.baseTables do
      let uSids := if bt.tag == 3 then bt.refSids else dom.sids.toArray
      let isZMode := if bt.modeId == 4 || bt.modeId == 5 then true else dom.regime == .z
      let initSt : TBS3 := {
        modeId := bt.modeId, den := bun.den, collectOnly := true,
        tb := ⟨bun.den, 0, bt.modeId, K2Map.empty 4, K2Map.empty 4, K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩,
        coll := ⟨K2Map.empty 256, K2Map.empty 512, K2Map.empty 256⟩,
        pool := K2PoolS3.empty bun.den
      }
      let finSt := uSids.foldl (fun s sid =>
        let sk := (skelBank.find? #[Int.ofNat dom.K, Int.ofNat dom.d, Int.ofNat dom.cSS, Int.ofNat sid]).getD default
        (buildDPGraphS3 sk dom.gMax isZMode s).2.2.2.2.2) initSt
      let Vu := sortDedupOrd (collectKeysS3 finSt.coll.vs)
      let Eu := sortDedupOrd (collectKeysS3 finSt.coll.es)
      let Ou := sortDedupOrd (collectKeysS3 finSt.coll.os)
      if bt.p.size != Vu.size || bt.lx.size != Eu.size || bt.le.size != Eu.size ||
         bt.p1.size != Ou.size || bt.p2.size != Ou.size then none
      btUniv := btUniv.push (Vu, Eu, Ou)
    let leafMap := bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf =>
      m.insert #[Int.ofNat lf.leafId] lf) (K2Map.empty (max 32 (bun.leaves.size * 2)))
    let mut memo := memo0
    let mut nChecked := 0
    for ob in obs do
      match ob.kind with
      | .active lid =>
        match leafMap.find? #[Int.ofNat lid] with
        | none => pure ()
        | some lf =>
          if lf.refs.isEmpty || 3 < lf.refs.size then none
          let mut resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
            NativeKernel.VoronoiK3.MotherPriceTable) := []
          for ref in lf.refs do
            if bun.baseTables.size ≤ ref.bid then none
            let bt := bun.baseTables.getD ref.bid default
            let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
            let pa' ← NativeKernel.VoronoiK3.applySparseDelta bt.p ref.sp
            let lxa' ← NativeKernel.VoronoiK3.applySparseDelta bt.lx ref.slx
            let lea' ← NativeKernel.VoronoiK3.applySparseDelta bt.le ref.sle
            let p1a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p1 ref.sp1
            let p2a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p2 ref.sp2
            let tb := mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'
            let mt : NativeKernel.VoronoiK3.MotherPriceTable := ⟨bt.L, bt.p, bt.lx, bt.le, bt.p1, bt.p2, #[]⟩
            let df : NativeKernel.VoronoiK3.PriceTableDiff := ⟨ref.dL, ref.sp, ref.slx, ref.sle, ref.sp1, ref.sp2, []⟩
            resolved := resolved ++ [(tb, ref.bid, df, mt)]
          for sid in ob.sids do
            let sk ← skelBank.find? #[Int.ofNat dom.K, Int.ofNat dom.d, Int.ofNat dom.cSS, Int.ofNat sid]
            let (ok, memo') ← checkOneLeafSidS3Fixed bun dom sk sid ob resolved memo tolOrd tolCut
            if !ok then none
            memo := memo'
          nChecked := nChecked + 1
      | _ => pure ()
    if nChecked != bun.leaves.size then none
    some (bun.pi, nChecked, memo)

/-! ## Section 2: `buildDPGraphS3` `earCore` Spec & Engine-3 (`120/120` Leaves) Closure -/

attribute [local irreducible] mkSkelMetaS3

private theorem arrayInt_beqK_iff' (a b : Array Int) : K2Key.beqK a b = true ↔ a = b := by
  constructor
  · intro h
    change (a.size == b.size && NativeKernel.IntStream.allIdx a.size fun i =>
      a.getD i 0 == b.getD i 0) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hAll : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun j => a.getD j 0 == b.getD j 0) = true →
        ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
      intro n i; induction hk : n - i generalizing i with
      | zero => intro _ _ h1 h2; omega
      | succ _ ih =>
        intro ha j hj1 hj2
        rw [NativeKernel.IntStream.allIdxAux] at ha
        simp only [show i < n by omega, ↓reduceIte] at ha
        cases hbi : (a.getD i 0 == b.getD i 0) with
        | false => rw [hbi] at ha; cases ha
        | true =>
          rw [hbi] at ha
          exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
    apply Array.ext h.1; intro i hi1 hi2
    simpa [Array.getD, hi1, hi2] using hAll a.size 0 h.2 i (Nat.zero_le _) hi1
  · rintro rfl
    change (a.size == a.size && NativeKernel.IntStream.allIdx a.size fun i =>
      a.getD i 0 == a.getD i 0) = true
    simp only [beq_self_eq_true, Bool.true_and]
    have hAux : ∀ n i, NativeKernel.IntStream.allIdxAux n i (fun _ => true) = true := by
      intro n i; induction hk : n - i generalizing i with
      | zero => rw [NativeKernel.IntStream.allIdxAux]; simp [show ¬(i < n) by omega]
      | succ _ ih =>
        rw [NativeKernel.IntStream.allIdxAux]; simp only [show i < n by omega, ↓reduceIte]
        exact ih (i + 1) (by omega)
    unfold NativeKernel.IntStream.allIdx
    simpa only [beq_self_eq_true] using hAux a.size 0

private theorem nkK2Map_insert_cap_le_bud {α β : Type} [K2Key α] (mm : K2Map α β) (bd : Nat)
    (hsz : mm.size ≤ bd) (hcap : mm.buckets.size ≤ max 128 (4 * bd + 4))
    (kk : α) (vv : β) : (mm.insert kk vv).buckets.size ≤ max 128 (4 * (bd + 1) + 4) := by
  unfold K2Map.insert; dsimp only
  have hPutSz : ∀ (b : Array (Option (α × β))) (r idx : Nat),
      (K2Map.putRawAux b kk vv r idx).1.size = b.size := by
    intro b r; induction r generalizing b with
    | zero => intro _; rfl
    | succ r' ihr =>
      intro idx; unfold K2Map.putRawAux
      cases b.getD idx none with
      | none => by_cases hLt : idx < b.size <;> simp [Array.set!, Array.setIfInBounds, hLt]
      | some _ =>
        dsimp only; split_ifs
        · by_cases hLt : idx < b.size <;> simp [Array.set!, Array.setIfInBounds, hLt]
        · exact ihr b _
        · exact ihr b _
  have hReSz : ∀ nc, (mm.rehash nc).buckets.size = nc := fun nc => by
    unfold K2Map.rehash; dsimp only; rw [← Array.foldl_toList]
    have hL : ∀ (L : List (Option (α × β))) (acc : Array (Option (α × β))) (cn : Nat),
        acc.size = nc → (L.foldl (fun (a, cnt) ent =>
          match ent with
          | none => (a, cnt)
          | some (k', v') =>
            let idx := (K2Key.hashK k' % nc.toUInt64).toNat
            let (a', ad) := K2Map.putRawAux a k' v' nc idx
            (a', if ad then cnt + 1 else cnt)) (acc, cn)).1.size = nc := by
      intro L; induction L with
      | nil => intro _ _ h; exact h
      | cons e es ihl =>
        intro acc cn h; simp only [List.foldl_cons]
        cases e with
        | none => exact ihl acc cn h
        | some kv =>
          have hP : ∀ (b : Array (Option (α × β))) (r idx : Nat),
              b.size = nc → (K2Map.putRawAux b kv.1 kv.2 r idx).1.size = nc := by
            intro b r; induction r generalizing b with
            | zero => intro _ hb; exact hb
            | succ r' ihr =>
              intro idx hb; unfold K2Map.putRawAux
              cases b.getD idx none with
              | none => by_cases hLt : idx < nc <;> simp [Array.set!, Array.setIfInBounds, hb, hLt]
              | some _ =>
                dsimp only; split_ifs
                · by_cases hLt : idx < nc <;> simp [Array.set!, Array.setIfInBounds, hb, hLt]
                · exact ihr b _ hb
                · exact ihr b _ hb
          exact ihl _ _ (hP acc nc _ h)
    exact hL mm.buckets.toList (Array.replicate nc none) 0 (by simp)
  rw [hPutSz]
  split_ifs with hG
  · rw [hReSz]; omega
  · omega

set_option maxHeartbeats 1200000 in
/-- Exact `earCoreLookup` (`res.2.2.2.2.1`) specification for `buildDPGraphS3`
when `m.isEar = true` (`modeId ∈ {4, 5}`, `gMax < 2^16`). -/
theorem buildDPGraphS3_earCore_spec {tb : BndTableS3} {sk : SkelS3} {gMax : Nat} {isZMode : Bool}
    {st0 : TBS3} (hOk : TBS3Ok tb st0) (hGMaxB : gMax < 2 ^ 16)
    (hIsEar : (mkSkelMetaS3 sk tb.modeId).isEar = true)
    {gf gm gv : Nat} (hgf : gf ≤ gMax) (hgm1 : 1 ≤ gm) (hgm2 : gm ≤ gMax) (hgv : gv ≤ gMax) :
    let m := mkSkelMetaS3 sk tb.modeId
    let res := buildDPGraphS3 sk gMax isZMode st0
    TermS3Models tb res.2.2.2.2.2.pool (res.2.2.2.2.1 (gf, gm, gv))
      (earCoreEmits sk m gf gm gv) [] (emitsPiNum tb 0 (earCoreEmits sk m gf gm gv) []) := by
  intro m res
  have hCol0 : st0.collectOnly = false := hOk.1
  have hMd0 : st0.modeId = tb.modeId := hOk.2.2.1
  have hFoldCol : ∀ (L : List Nat) (f : Nat → V301) (s : TBS3), s.collectOnly = false →
      L.foldl (fun sx dj => if sx.collectOnly then { sx with coll := sx.coll.addV (f dj) } else sx) s = s := by
    intro L f s hs; induction L with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons, hs, Bool.false_eq_true, ↓reduceIte]; exact ih
  -- Step `st4` preserves `TBS3Ok tb st4` (since `buildDPGraphS3` preserves it on all prior stages)
  have hEvalF_ok : ∀ (s : TBS3) (d : FaceEmitS3), TBS3Ok tb s →
      TBS3Ok tb (s.evalF d.v0 d.v1 d.v2 d.ft0S d.ft0O d.e0u d.e0v d.od0
        d.ft1S d.ft1O d.e1u d.e1v d.od1 d.ft2S d.ft2O d.e2u d.e2v d.od2).2 :=
    fun s d hs => (evalF_spec_prod hs d).1
  have hEvalB_ok : ∀ (s : TBS3) (oa ob : V301), TBS3Ok tb s → TBS3Ok tb (s.evalB oa ob).2 :=
    fun s oa ob hs => (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.evalB_spec_prod hs ⟨oa, ob⟩).1
  have hEvalB_ext : ∀ (s : TBS3) (oa ob : V301), TBS3Ok tb s →
      K2PoolS3Extends s.pool (s.evalB oa ob).2.pool :=
    fun s oa ob hs => (DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.evalB_spec_prod hs ⟨oa, ob⟩).2.1
  -- Pull `TBS3Ok tb st4` directly by showing every stage before `earCoreMap` preserves `TBS3Ok`
  have hStage1 : TBS3Ok tb ((List.range sk.d).foldl
      (fun s dj => if s.collectOnly then { s with coll := s.coll.addV (m.dv.getD dj default) } else s) st0) := by
    rwa [hFoldCol _ _ _ hCol0]
  have hStage2 : ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Nat)) (tm : TermSpecS3) (s : TBS3),
      TBS3Ok tb s → TBS3Ok tb (L.foldl (fun (t, s') (d0, d1, d2, f12, f20, f01) =>
        let v0 := m.dv.getD d0 default; let v1 := m.dv.getD d1 default; let v2 := m.dv.getD d2 default
        let (tf, s'') := s'.evalF v0 v1 v2 1 f12 v1 v2 0 1 f20 v2 v0 0 1 f01 v0 v1 0
        (mergeTmS3 t tf, s'')) (tm, s)).2 := by
    intro L; induction L with
    | nil => intro _ _ h; exact h
    | cons x _ ih =>
      intro tm s h; simp only [List.foldl_cons]
      exact ih _ _ (hEvalF_ok s ⟨m.dv.getD x.1 default, m.dv.getD x.2.1 default, m.dv.getD x.2.2.1 default,
        1, x.2.2.2.1, m.dv.getD x.2.1 default, m.dv.getD x.2.2.1 default, 0,
        1, x.2.2.2.2.1, m.dv.getD x.2.2.1 default, m.dv.getD x.1 default, 0,
        1, x.2.2.2.2.2, m.dv.getD x.1 default, m.dv.getD x.2.1 default, 0⟩ h)
  have hStage3Sdd : ∀ (L : List (Nat × Nat × Nat × Nat × Nat)) (vsi : V301) (tm : TermSpecS3) (s : TBS3),
      TBS3Ok tb s → TBS3Ok tb (L.foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
        let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
        let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
        (mergeTmS3 t0 tf, sr')) (tm, s)).2 := by
    intro L; induction L with
    | nil => intro _ _ _ h; exact h
    | cons x _ ih =>
      intro vsi tm s h; simp only [List.foldl_cons]
      exact ih _ _ _ (hEvalF_ok s ⟨vsi, m.dv.getD x.1 default, m.dv.getD x.2.1 default,
        3, x.2.2.1, m.dv.getD x.1 default, m.dv.getD x.2.1 default, 0,
        3, x.2.2.2.1, m.dv.getD x.2.1 default, vsi, 0,
        3, x.2.2.2.2, vsi, m.dv.getD x.1 default, 0⟩ h)
  have hStage3Fan : ∀ (L : List Nat) (vsi : V301) (mids : List V301) (tm : TermSpecS3) (s : TBS3),
      TBS3Ok tb s → TBS3Ok tb (L.foldl (fun (t0, sr) k =>
        let oa := mids.getD k default; let ob := mids.getD (k + 1) default
        let (tb1, sr1) := sr.evalB oa ob
        let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
        (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (tm, s)).2 := by
    intro L; induction L with
    | nil => intro _ _ _ _ h; exact h
    | cons k _ ih =>
      intro vsi mids tm s h; simp only [List.foldl_cons]
      exact ih _ _ _ _ (hEvalF_ok _ ⟨vsi, mids.getD k default, mids.getD (k + 1) default,
        4, 0, mids.getD k default, mids.getD (k + 1) default, 0,
        4, 4, mids.getD (k + 1) default, vsi, 0,
        4, 4, vsi, mids.getD k default, 0⟩ (hEvalB_ok s _ _ h))
  have hTbs3Bool : ∀ {α : Type} {p : Prop} {b : Bool} {hr : b.Reflects p}
      {e : false.Reflects p → α × TBS3} {t : true.Reflects p → α × TBS3},
      (∀ h, TBS3Ok tb (e h).2) → (∀ h, TBS3Ok tb (t h).2) →
      TBS3Ok tb (@Bool.rec (fun x => x.Reflects p → α × TBS3) e t b hr).2 :=
    fun {α p b hr e t} he ht => by
      cases b with
      | false => exact he hr
      | true => exact ht hr
  have hStage3 : ∀ (L : List Nat) (arr : Array (Array (Option TermSpecS3))) (s : TBS3),
      TBS3Ok tb s → TBS3Ok tb (L.foldl (fun (arr, s) i =>
        let gStart := if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)
        let (row, s') := (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
          if g < gStart then (rw.push none, sx)
          else
            let vsi := m.sv i g
            let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
            let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
            let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
              let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
              (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
            let (t2, sz) :=
              if g ≥ 3 then
                let mids := (List.range (g - 1)).map fun k =>
                  m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
                (List.range (g - 2)).foldl (fun (t0, sr) k =>
                  let oa := mids.getD k default; let ob := mids.getD (k + 1) default
                  let (tb1, sr1) := sr.evalB oa ob
                  let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
                  (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
              else (t1, sy)
            (rw.push (some t2), sz)) (#[], s)
        (arr.push row, s')) (arr, s)).2 := by
    intro L; induction L with
    | nil => intro _ _ h; exact h
    | cons i _ ih =>
      intro arr s hs; simp only [List.foldl_cons]
      apply ih
      have hRow : ∀ (G : List Nat) (rw : Array (Option TermSpecS3)) (sx : TBS3), TBS3Ok tb sx →
          TBS3Ok tb (G.foldl (fun (rw, sx) g =>
            if g < (if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)) then (rw.push none, sx)
            else
              let vsi := m.sv i g
              let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
              let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
              let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
                let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
                let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
                (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
              let (t2, sz) :=
                if g ≥ 3 then
                  let mids := (List.range (g - 1)).map fun k =>
                    m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
                  (List.range (g - 2)).foldl (fun (t0, sr) k =>
                    let oa := mids.getD k default; let ob := mids.getD (k + 1) default
                    let (tb1, sr1) := sr.evalB oa ob
                    let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
                    (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
                else (t1, sy)
              (rw.push (some t2), sz)) (rw, sx)).2 := by
        intro G; induction G with
        | nil => intro _ _ h; exact h
        | cons g _ ihg =>
          intro rw sx hx; simp only [List.foldl_cons]
          apply ihg
          refine hTbs3Bool (t := fun _ => (rw.push none, sx)) (fun _ => ?_) (fun _ => hx)
          have hx0 : TBS3Ok tb (if sx.collectOnly then { sx with coll := sx.coll.addV (m.sv i g) } else sx) := by
            rw [ite_eq_right (by rw [hx.1]; decide)]; exact hx
          have hsy : TBS3Ok tb ((sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
              let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
              let (tf, sr') := sr.evalF (m.sv i g) vu vv 3 fd vu vv 0 3 fsv vv (m.sv i g) 0 3 fsu (m.sv i g) vu 0
              (mergeTmS3 t0 tf, sr')) ((#[], #[],
                if (if sx.collectOnly then { sx with coll := sx.coll.addV (m.sv i g) } else sx).collectOnly then 0
                else -2 * (if sx.collectOnly then { sx with coll := sx.coll.addV (m.sv i g) } else sx).tb.pv (m.sv i g)),
                if sx.collectOnly then { sx with coll := sx.coll.addV (m.sv i g) } else sx)).2 := by
            rw [← Array.foldl_toList]; exact hStage3Sdd _ _ _ _ hx0
          by_cases hg3 : g ≥ 3
          · rw [ite_eq_left hg3]; exact hStage3Fan _ _ _ _ _ hsy
          · rw [ite_eq_right hg3]; exact hsy
      exact hRow _ _ _ hs
  let trEdgeOk := fun (i : Nat) (sc sn : Nat × Nat) (m1 : K2Map (Array Int) TermSpecS3) (sB : TBS3) =>
    let vsi := m.sv i sc.1; let vsn := m.sv ((i + 1) % sk.K) sn.1
    let oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
      else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
      else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
    let ftIn := m.ssoInnerFt.getD i 2
    let (tSso, s1) := sB.evalF vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
      5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
    let (tFlapL, s2) :=
      if sc.1 == 1 then
        let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
          else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
          else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
        let (tb1, sa) := s1.evalB oL oR
        let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
        (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
      else if sc.1 ≥ 2 then
        let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
        let (tb1, sa) := s1.evalB o3l oR
        let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
        (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
      else (tSso, s1)
    let (tFlap, s3) :=
      if sn.1 ≥ 2 then
        let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
        let (tb1, sa) := s2.evalB oR o3f
        let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
        (mergeTmS3 tFlapL (mergeTmS3 tb1 tf1), sb)
      else (tFlapL, s2)
    let (tTot, s4) :=
      if m.isEar && (i == m.fu || i == m.fm) then (tFlap, s3)
      else match m.dssAtFull.getD i none with
        | none => (tFlap, s3)
        | some u =>
          let dvj := m.dv.getD (sk.dssDeep.getD u 0) default
          let ls := sk.dssLeftIsSdd.getD u false; let rs := sk.dssRightIsSdd.getD u false
          let (tf, sa) := s3.evalF vsi vsn dvj 2 (if rs then 3 else 2) vsn dvj (m.dssOdR.getD u 0)
            2 (if ls then 3 else 2) dvj vsi (m.dssOdL.getD u 0) 2 5 vsi vsn 0
          (mergeTmS3 tFlap tf, sa)
    (m1.insert #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2] tTot, s4)
  have hEvalF_ok' : ∀ (s : TBS3) (v0 v1 v2 : V301) (ft0S ft0O : Nat) (e0u e0v : V301) (od0 : Int)
      (ft1S ft1O : Nat) (e1u e1v : V301) (od1 : Int) (ft2S ft2O : Nat) (e2u e2v : V301) (od2 : Int),
      TBS3Ok tb s →
      TBS3Ok tb (s.evalF v0 v1 v2 ft0S ft0O e0u e0v od0 ft1S ft1O e1u e1v od1 ft2S ft2O e2u e2v od2).2 :=
    fun s v0 v1 v2 ft0S ft0O e0u e0v od0 ft1S ft1O e1u e1v od1 ft2S ft2O e2u e2v od2 hs =>
      hEvalF_ok s ⟨v0, v1, v2, ft0S, ft0O, e0u, e0v, od0, ft1S, ft1O, e1u, e1v, od1, ft2S, ft2O, e2u, e2v, od2⟩ hs
  have hTrOk : ∀ i sc sn m1 sB, TBS3Ok tb sB → TBS3Ok tb (trEdgeOk i sc sn m1 sB).2 := by
    intro i sc sn m1 sB hB; dsimp only [trEdgeOk]
    set vsi := m.sv i sc.1; set vsn := m.sv ((i + 1) % sk.K) sn.1
    set oR := if sc.1 == 0 then m.oWide (Int.ofNat ((sc.2 >>> 1) &&& 1)) (Int.ofNat (sc.2 &&& 1))
      else if sn.1 == 0 then m.oWide (Int.ofNat ((sn.2 >>> 1) &&& 1)) (Int.ofNat (sn.2 &&& 1))
      else m.o4 i (if sc.1 ≥ 2 then 1 else 0) (if sn.1 ≥ 2 then 1 else 0)
    set ftIn := m.ssoInnerFt.getD i 2
    set r1 := sB.evalF vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
      5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0
    have h1 : TBS3Ok tb r1.2 := hEvalF_ok' sB vsi oR vsn 5 (if sn.1 ≥ 1 then 4 else 5) oR vsn 0
      5 ftIn vsn vsi 0 5 (if sc.1 ≥ 1 then 4 else 5) vsi oR 0 hB
    set tSso := r1.1; set s1 := r1.2
    set r2 : TermSpecS3 × TBS3 :=
      if sc.1 == 1 then
        let oL := if !isZMode then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0
          else if s1.modeId == 4 then (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide 0 0)
          else (if sc.2 ≤ 1 then m.o4 ((i + sk.K - 1) % sk.K) (Int.ofNat sc.2) 0 else m.oWide (Int.ofNat (sc.2 - 2)) 0)
        let (tb1, sa) := s1.evalB oL oR
        let (tf1, sb) := sa.evalF vsi oL oR 4 0 oL oR 0 4 5 oR vsi 0 4 5 vsi oL 0
        (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
      else if sc.1 ≥ 2 then
        let o3l := m.o3 i (if sc.1 ≥ 3 then 1 else 0) 0
        let (tb1, sa) := s1.evalB o3l oR
        let (tf1, sb) := sa.evalF vsi o3l oR 4 0 o3l oR 0 4 5 oR vsi 0 4 4 vsi o3l 0
        (mergeTmS3 tSso (mergeTmS3 tb1 tf1), sb)
      else (tSso, s1)
    have h2 : TBS3Ok tb r2.2 := by
      dsimp only [r2]
      by_cases c1 : (sc.1 == 1) = true
      · rw [ite_eq_left c1]
        exact hEvalF_ok' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hEvalB_ok _ _ _ h1)
      · rw [ite_eq_right c1]
        by_cases c2 : sc.1 ≥ 2
        · rw [ite_eq_left c2]
          exact hEvalF_ok' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hEvalB_ok _ _ _ h1)
        · rw [ite_eq_right c2]; exact h1
    set r3 : TermSpecS3 × TBS3 :=
      if sn.1 ≥ 2 then
        let o3f := m.o3 ((i + 1) % sk.K) 0 (if sn.1 ≥ 3 then 1 else 0)
        let (tb1, sa) := r2.2.evalB oR o3f
        let (tf1, sb) := sa.evalF vsn oR o3f 4 0 oR o3f 0 4 4 o3f vsn 0 4 5 vsn oR 0
        (mergeTmS3 r2.1 (mergeTmS3 tb1 tf1), sb)
      else r2
    have h3 : TBS3Ok tb r3.2 := by
      dsimp only [r3]
      by_cases c3 : sn.1 ≥ 2
      · rw [ite_eq_left c3]
        exact hEvalF_ok' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hEvalB_ok _ _ _ h2)
      · rw [ite_eq_right c3]; exact h2
    by_cases c4 : (m.isEar && (i == m.fu || i == m.fm)) = true
    · rw [ite_eq_left c4]; exact h3
    · rw [ite_eq_right c4]
      cases m.dssAtFull.getD i none with
      | none => exact h3
      | some u =>
        exact (evalF_spec_prod h3 ⟨vsi, vsn, m.dv.getD (sk.dssDeep.getD u 0) default,
          2, if sk.dssRightIsSdd.getD u false then 3 else 2, vsn, m.dv.getD (sk.dssDeep.getD u 0) default, m.dssOdR.getD u 0,
          2, if sk.dssLeftIsSdd.getD u false then 3 else 2, m.dv.getD (sk.dssDeep.getD u 0) default, vsi, m.dssOdL.getD u 0,
          2, 5, vsi, vsn, 0⟩).1
  have hFoldIn : ∀ i sc (SN : List (Nat × Nat)) m1 sB, TBS3Ok tb sB →
      TBS3Ok tb (SN.foldl (fun (m1, sB) sn =>
        if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB) else trEdgeOk i sc sn m1 sB) (m1, sB)).2 := by
    intro i sc SN; induction SN with
    | nil => intro _ _ h; exact h
    | cons sn _ ih =>
      intro m1 sB hB; rw [List.foldl_cons]; apply ih
      exact hTbs3Bool (e := fun _ => trEdgeOk i sc sn m1 sB) (t := fun _ => (m1, sB))
        (fun _ => hTrOk i sc sn m1 sB hB) (fun _ => hB)
  have hFoldOut : ∀ i (SC : List (Nat × Nat)) m0 sA, TBS3Ok tb sA →
      TBS3Ok tb (SC.foldl (fun (m0, sA) sc =>
        if m.isEar && i == m.fm && sc.1 == 0 then (m0, sA)
        else (nextStatesS3 isZMode sA.modeId gMax sc).foldl (fun (m1, sB) sn =>
          if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB) else trEdgeOk i sc sn m1 sB) (m0, sA)) (m0, sA)).2 := by
    intro i SC; induction SC with
    | nil => intro _ _ h; exact h
    | cons sc _ ih =>
      intro m0 sA hA; rw [List.foldl_cons]; apply ih
      exact hTbs3Bool (t := fun _ => (m0, sA))
        (fun _ => hFoldIn i sc _ m0 sA hA) (fun _ => hA)
  have hStage4 : ∀ (L : List Nat) (arr : Array (K2Map (Array Int) TermSpecS3)) (s : TBS3),
      TBS3Ok tb s → TBS3Ok tb (L.foldl (fun (arr, s) i =>
        let (mp, s') := (statesForModeS3 isZMode tb.modeId gMax).foldl (fun (m0, sA) sc =>
          if m.isEar && i == m.fm && sc.1 == 0 then (m0, sA)
          else (nextStatesS3 isZMode sA.modeId gMax sc).foldl (fun (m1, sB) sn =>
            if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB) else trEdgeOk i sc sn m1 sB) (m0, sA)) (K2Map.empty 128, s)
        (arr.push mp, s')) (arr, s)).2 := by
    intro L; induction L with
    | nil => intro _ _ h; exact h
    | cons i _ ih =>
      intro arr s hs; rw [List.foldl_cons]; exact ih _ _ (hFoldOut i _ _ s hs)
  -- Now prove exact `earCoreMap` foldl invariant over `(gf, gm0, gv)`.
  let dj := m.dv.getD (sk.dssDeep.getD m.rep 0) default
  let ls := sk.dssLeftIsSdd.getD m.rep false
  let rs := sk.dssRightIsSdd.getD m.rep false
  let ecStep (gf gm0 : Nat) (pr : K2Map (Array Int) TermSpecS3 × TBS3) (gv : Nat) :
      K2Map (Array Int) TermSpecS3 × TBS3 :=
    let vsu := m.sv m.fu gf; let vsm := m.sv m.fm (gm0 + 1); let vsv := m.sv m.fv gv
    let (t1, sa) := pr.2.evalF vsu vsv dj
      2 (if rs then 3 else 2) vsv dj (m.dssOdR.getD m.rep 0)
      2 (if ls then 3 else 2) dj vsu (m.dssOdL.getD m.rep 0)
      2 6 vsu vsv 0
    let (t2, sb) := sa.evalF vsu vsm vsv 6 5 vsm vsv 0 6 2 vsv vsu 0 6 5 vsu vsm 0
    (pr.1.insert #[Int.ofNat gf, Int.ofNat (gm0 + 1), Int.ofNat gv] (mergeTmS3 t1 t2), sb)
  let gmStep (gf : Nat) (pr : K2Map (Array Int) TermSpecS3 × TBS3) (gm0 : Nat) :
      K2Map (Array Int) TermSpecS3 × TBS3 :=
    (List.range (gMax + 1)).foldl (ecStep gf gm0) pr
  let gfStep (pr : K2Map (Array Int) TermSpecS3 × TBS3) (gf : Nat) :
      K2Map (Array Int) TermSpecS3 × TBS3 :=
    (List.range gMax).foldl (gmStep gf) pr
  have hCapRoom : ∀ sz : Nat, sz ≤ (gMax + 1) ^ 3 + 1 → max 128 (4 * sz + 4) * 2 < 2 ^ 64 := by
    intro sz hsz
    have h1 : (gMax + 1) ≤ 2 ^ 16 := by omega
    have h2 : (gMax + 1) ^ 3 ≤ (2 ^ 16) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (2 ^ 16) ^ 3 = 2 ^ 48 := by norm_num
    omega
  have hEcFold : ∀ (L : List Nat) (a b : Nat) (mp0 : K2Map (Array Int) TermSpecS3) (s0 : TBS3) (bud : Nat),
      TBS3Ok tb s0 → DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.K2MapWF mp0 → mp0.size ≤ bud →
      mp0.buckets.size ≤ max 128 (4 * bud + 4) → bud + L.length ≤ (gMax + 1) ^ 3 + 1 →
      let (mp1, s1) := L.foldl (ecStep a b) (mp0, s0)
      TBS3Ok tb s1 ∧ K2PoolS3Extends s0.pool s1.pool ∧ DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.K2MapWF mp1 ∧
      mp1.size ≤ bud + L.length ∧ mp1.buckets.size ≤ max 128 (4 * (bud + L.length) + 4) ∧
      (∀ k v, (∀ c ∈ L, k ≠ #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c]) →
        mp0.find? k = some v → mp1.find? k = some v) ∧
      (∀ c ∈ L, ∃ tm, mp1.find? #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c] = some tm ∧
        TermS3Models tb s1.pool tm (earCoreEmits sk m a (b + 1) c) []
          (emitsPiNum tb 0 (earCoreEmits sk m a (b + 1) c) [])) := by
    intro L; induction L with
    | nil =>
      intro _ _ _ _ _ hO hW hS hC _
      exact ⟨hO, k2PoolS3Extends_refl _, hW, hS, hC, fun _ _ _ h => h, fun _ h => by cases h⟩
    | cons c rest ih =>
      intro a b mp0 s0 bud hO hW hS hC hRm
      simp only [List.foldl_cons, ecStep]
      set f1 : FaceEmitS3 := ⟨m.sv m.fu a, m.sv m.fv c, dj, 2, if rs then 3 else 2, m.sv m.fv c, dj, m.dssOdR.getD m.rep 0,
        2, if ls then 3 else 2, dj, m.sv m.fu a, m.dssOdL.getD m.rep 0, 2, 6, m.sv m.fu a, m.sv m.fv c, 0⟩
      set f2 : FaceEmitS3 := ⟨m.sv m.fu a, m.sv m.fm (b + 1), m.sv m.fv c, 6, 5, m.sv m.fm (b + 1), m.sv m.fv c, 0,
        6, 2, m.sv m.fv c, m.sv m.fu a, 0, 6, 5, m.sv m.fu a, m.sv m.fm (b + 1), 0⟩
      set r1 := s0.evalF f1.v0 f1.v1 f1.v2 f1.ft0S f1.ft0O f1.e0u f1.e0v f1.od0
        f1.ft1S f1.ft1O f1.e1u f1.e1v f1.od1 f1.ft2S f1.ft2O f1.e2u f1.e2v f1.od2
      set r2 := r1.2.evalF f2.v0 f2.v1 f2.v2 f2.ft0S f2.ft0O f2.e0u f2.e0v f2.od0
        f2.ft1S f2.ft1O f2.e1u f2.e1v f2.od1 f2.ft2S f2.ft2O f2.e2u f2.e2v f2.od2
      set mv := mergeTmS3 r1.1 r2.1
      obtain ⟨hO1, hE1, hM1⟩ := evalF_spec_prod hO f1
      obtain ⟨hO2, hE2, hM2⟩ := evalF_spec_prod hO1 f2
      have hRm1 : mp0.buckets.size * 2 < 2 ^ 64 := by
        have := hCapRoom bud (by simp only [List.length_cons] at hRm; omega); omega
      obtain ⟨hW1, hS1, hSelf, hOther⟩ := nkK2Map_insert_wf_find arrayInt_beqK_iff' hW hRm1
        #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c] mv
      have hC1 : (mp0.insert #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c] mv).buckets.size ≤
          max 128 (4 * (bud + 1) + 4) :=
        nkK2Map_insert_cap_le_bud mp0 bud hS hC _ mv
      have hRec := ih a b _ r2.2 (bud + 1) hO2 hW1 (by omega) hC1
        (by simp only [List.length_cons] at hRm; omega)
      refine ⟨hRec.1, k2PoolS3Extends_trans (k2PoolS3Extends_trans hE1 hE2) hRec.2.1,
        hRec.2.2.1, by simp only [List.length_cons]; exact hRec.2.2.2.1.trans (by omega),
        by simp only [List.length_cons]; exact hRec.2.2.2.2.1.trans (by omega),
        fun k v hNe hF => hRec.2.2.2.2.2.1 k v
          (fun c' hc' => hNe c' (List.mem_cons_of_mem _ hc'))
          (hOther k v (hNe c List.mem_cons_self) hF), ?_⟩
      intro c' hc'
      rcases List.mem_cons.mp hc' with hEq | hR
      · subst hEq
        by_cases hDup : c' ∈ rest
        · exact hRec.2.2.2.2.2.2 c' hDup
        · refine ⟨_, hRec.2.2.2.2.2.1 _ _ (fun c'' hc'' heq => by
            have := congrArg (fun arr => arr.getD 2 0) heq; simp at this; exact hDup (this ▸ hc'')) hSelf, ?_⟩
          have hMM := termS3Models_merge (termS3Models_mono hE2 hM1) hM2
          have hM' := termS3Models_mono hRec.2.1 hMM
          refine ⟨hM'.f_len, hM'.f_at, hM'.b_len, hM'.b_at, ?_⟩
          rw [hM'.pi_eq]; unfold emitsPiNum earCoreEmits; simp [f1, f2, dj, ls, rs]
      · exact hRec.2.2.2.2.2.2 c' hR
  have hGmFold : ∀ (L : List Nat) (a : Nat) (mp0 : K2Map (Array Int) TermSpecS3) (s0 : TBS3) (bud : Nat),
      TBS3Ok tb s0 → DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.K2MapWF mp0 → mp0.size ≤ bud →
      mp0.buckets.size ≤ max 128 (4 * bud + 4) → bud + L.length * (gMax + 1) ≤ (gMax + 1) ^ 3 + 1 →
      let (mp1, s1) := L.foldl (gmStep a) (mp0, s0)
      TBS3Ok tb s1 ∧ K2PoolS3Extends s0.pool s1.pool ∧ DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.K2MapWF mp1 ∧
      mp1.size ≤ bud + L.length * (gMax + 1) ∧ mp1.buckets.size ≤ max 128 (4 * (bud + L.length * (gMax + 1)) + 4) ∧
      (∀ k v, (∀ b ∈ L, ∀ c < gMax + 1, k ≠ #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c]) →
        mp0.find? k = some v → mp1.find? k = some v) ∧
      (∀ b ∈ L, ∀ c < gMax + 1, ∃ tm, mp1.find? #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c] = some tm ∧
        TermS3Models tb s1.pool tm (earCoreEmits sk m a (b + 1) c) []
          (emitsPiNum tb 0 (earCoreEmits sk m a (b + 1) c) [])) := by
    intro L; induction L with
    | nil =>
      intro _ _ _ _ hO hW hS hC _
      exact ⟨hO, k2PoolS3Extends_refl _, hW, by simpa using hS, by simpa using hC, fun _ _ _ h => h, fun _ h => by cases h⟩
    | cons b rest ih =>
      intro a mp0 s0 bud hO hW hS hC hRm
      simp only [List.foldl_cons, gmStep]
      have h1 := hEcFold (List.range (gMax + 1)) a b mp0 s0 bud hO hW hS hC
        (by simp only [List.length_range, List.length_cons] at hRm ⊢; nlinarith)
      have hRec := ih a _ _ (bud + (gMax + 1)) h1.1 h1.2.2.1 (by simpa [List.length_range] using h1.2.2.2.1)
        (by simpa [List.length_range] using h1.2.2.2.2.1)
        (by simp only [List.length_cons] at hRm ⊢; nlinarith)
      refine ⟨hRec.1, k2PoolS3Extends_trans h1.2.1 hRec.2.1, hRec.2.2.1,
        by simp only [List.length_cons]; nlinarith [hRec.2.2.2.1],
        by simp only [List.length_cons]; exact hRec.2.2.2.2.1.trans (max_le_max_left _ (by nlinarith)),
        fun k v hNe hF => hRec.2.2.2.2.2.1 k v
          (fun b' hb' => hNe b' (List.mem_cons_of_mem _ hb'))
          (h1.2.2.2.2.2.1 k v (fun c hc => hNe b List.mem_cons_self c (List.mem_range.mp hc)) hF), ?_⟩
      intro b' hb' c hc
      rcases List.mem_cons.mp hb' with hEq | hR
      · subst hEq
        by_cases hDup : b' ∈ rest
        · exact hRec.2.2.2.2.2.2 b' hDup c hc
        · obtain ⟨tm, hFind, hMod⟩ := h1.2.2.2.2.2.2 c (List.mem_range.mpr hc)
          exact ⟨tm, hRec.2.2.2.2.2.1 _ _ (fun b'' hb'' _ _ heq => by
            have := congrArg (fun arr => arr.getD 1 0) heq; simp at this; exact hDup (this ▸ hb'')) hFind,
            termS3Models_mono hRec.2.1 hMod⟩
      · exact hRec.2.2.2.2.2.2 b' hR c hc
  have hGfFold : ∀ (L : List Nat) (mp0 : K2Map (Array Int) TermSpecS3) (s0 : TBS3) (bud : Nat),
      TBS3Ok tb s0 → DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.K2MapWF mp0 → mp0.size ≤ bud →
      mp0.buckets.size ≤ max 128 (4 * bud + 4) → bud + L.length * gMax * (gMax + 1) ≤ (gMax + 1) ^ 3 + 1 →
      let (mp1, s1) := L.foldl gfStep (mp0, s0)
      TBS3Ok tb s1 ∧ K2PoolS3Extends s0.pool s1.pool ∧
      (∀ a ∈ L, ∀ b < gMax, ∀ c < gMax + 1, ∃ tm, mp1.find? #[Int.ofNat a, Int.ofNat (b + 1), Int.ofNat c] = some tm ∧
        TermS3Models tb s1.pool tm (earCoreEmits sk m a (b + 1) c) []
          (emitsPiNum tb 0 (earCoreEmits sk m a (b + 1) c) [])) := by
    intro L; induction L with
    | nil =>
      intro _ _ _ hO _ _ _ _
      exact ⟨hO, k2PoolS3Extends_refl _, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro mp0 s0 bud hO hW hS hC hRm
      simp only [List.foldl_cons, gfStep]
      have h1 := hGmFold (List.range gMax) a mp0 s0 bud hO hW hS hC
        (by
          simp only [List.length_range, List.length_cons] at hRm ⊢
          have hEq : bud + (rest.length + 1) * gMax * (gMax + 1) =
              bud + gMax * (gMax + 1) + rest.length * gMax * (gMax + 1) := by ring
          rw [hEq] at hRm
          exact Nat.le_trans (Nat.le_add_right _ _) hRm)
      have hRec := ih _ _ (bud + gMax * (gMax + 1)) h1.1 h1.2.2.1 (by simpa [List.length_range] using h1.2.2.2.1)
        (by simpa [List.length_range] using h1.2.2.2.2.1)
        (by
          simp only [List.length_cons] at hRm ⊢
          have hEq : bud + (rest.length + 1) * gMax * (gMax + 1) =
              bud + gMax * (gMax + 1) + rest.length * gMax * (gMax + 1) := by ring
          linarith)
      refine ⟨hRec.1, k2PoolS3Extends_trans h1.2.1 hRec.2.1, ?_⟩
      intro a' ha' b hb c hc
      rcases List.mem_cons.mp ha' with hEq | hR
      · subst hEq
        by_cases hDup : a' ∈ rest
        · exact hRec.2.2 a' hDup b hb c hc
        · obtain ⟨tm, hFind, hMod⟩ := h1.2.2.2.2.2.2 b (List.mem_range.mpr hb) c hc
          have hPres : ∀ (M : List Nat) (mpA : K2Map (Array Int) TermSpecS3) (sA : TBS3) (bd : Nat)
              (k : Array Int) (v : TermSpecS3),
              TBS3Ok tb sA → DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeReal.K2MapWF mpA → mpA.size ≤ bd →
              mpA.buckets.size ≤ max 128 (4 * bd + 4) → bd + M.length * gMax * (gMax + 1) ≤ (gMax + 1) ^ 3 + 1 →
              (∀ x ∈ M, k.getD 0 0 ≠ Int.ofNat x) → mpA.find? k = some v → (M.foldl gfStep (mpA, sA)).1.find? k = some v := by
            intro M; induction M with
            | nil => intro _ _ _ _ _ _ _ _ _ _ _ hf; exact hf
            | cons x rs ihM =>
              intro mpA sA bd k v hOA hWA hSA hCA hRmA hNeA hfA
              simp only [List.foldl_cons, gfStep]
              have hStep := hGmFold (List.range gMax) x mpA sA bd hOA hWA hSA hCA
                (by
                  simp only [List.length_range, List.length_cons] at hRmA ⊢
                  have hEq : bd + (rs.length + 1) * gMax * (gMax + 1) =
                      bd + gMax * (gMax + 1) + rs.length * gMax * (gMax + 1) := by ring
                  rw [hEq] at hRmA
                  exact Nat.le_trans (Nat.le_add_right _ _) hRmA)
              exact ihM _ _ (bd + gMax * (gMax + 1)) k v hStep.1 hStep.2.2.1
                (by simpa [List.length_range] using hStep.2.2.2.1)
                (by simpa [List.length_range] using hStep.2.2.2.2.1)
                (by
                  simp only [List.length_cons] at hRmA ⊢
                  have hEq : bd + (rs.length + 1) * gMax * (gMax + 1) =
                      bd + gMax * (gMax + 1) + rs.length * gMax * (gMax + 1) := by ring
                  linarith)
                (fun y hy => hNeA y (List.mem_cons_of_mem _ hy))
                (hStep.2.2.2.2.2.1 k v (fun _ _ _ _ heq => by
                  have := congrArg (fun arr => arr.getD 0 0) heq; exact hNeA x List.mem_cons_self (by simpa using this)) hfA)
          exact ⟨tm, hPres rest _ _ (bud + gMax * (gMax + 1)) _ tm h1.1 h1.2.2.1
            (by simpa [List.length_range] using h1.2.2.2.1)
            (by simpa [List.length_range] using h1.2.2.2.2.1)
            (by
              simp only [List.length_cons] at hRm ⊢
              have hEq : bud + (rest.length + 1) * gMax * (gMax + 1) =
                  bud + gMax * (gMax + 1) + rest.length * gMax * (gMax + 1) := by ring
              linarith)
            (fun y hy heq => by simp at heq; exact hDup (heq ▸ hy)) hFind,
            termS3Models_mono hRec.2.1 hMod⟩
      · exact hRec.2.2 a' hR b hb c hc
  dsimp only [res]; unfold buildDPGraphS3; dsimp only
  rw [hMd0]
  have hNotF : (!m.isEar) = false := by rw [hIsEar]; rfl
  let ecFold := fun (st4 : TBS3) =>
    let dj := m.dv.getD (sk.dssDeep.getD m.rep 0) default
    let ls := sk.dssLeftIsSdd.getD m.rep false
    let rs := sk.dssRightIsSdd.getD m.rep false
    (List.range (gMax + 1)).foldl (fun (mp, s) gf =>
      let vsu := m.sv m.fu gf
      (List.range gMax).foldl (fun (m1, s1) gm0 =>
        let gm := gm0 + 1
        let vsm := m.sv m.fm gm
        (List.range (gMax + 1)).foldl (fun (m2, s2) gv =>
          let vsv := m.sv m.fv gv
          let (t1, sa) := s2.evalF vsu vsv dj
            2 (if rs then 3 else 2) vsv dj (m.dssOdR.getD m.rep 0)
            2 (if ls then 3 else 2) dj vsu (m.dssOdL.getD m.rep 0)
            2 6 vsu vsv 0
          let (t2, sb) := sa.evalF vsu vsm vsv 6 5 vsm vsv 0 6 2 vsv vsu 0 6 5 vsu vsm 0
          (m2.insert #[Int.ofNat gf, Int.ofNat gm, Int.ofNat gv] (mergeTmS3 t1 t2), sb)) (m1, s1)) (mp, s))
      (K2Map.empty 128, st4)
  have hEcRun : ∀ st4 : TBS3, TBS3Ok tb st4 →
      let (ecMap, st5) := ecFold st4
      TermS3Models tb st5.pool ((ecMap.find? #[Int.ofNat gf, Int.ofNat gm, Int.ofNat gv]).getD (#[], #[], 0))
        (earCoreEmits sk m gf gm gv) [] (emitsPiNum tb 0 (earCoreEmits sk m gf gm gv) []) := by
    intro st4 hS4
    have hFin := hGfFold (List.range (gMax + 1)) (K2Map.empty 128) st4 0 hS4
      (k2MapWF_empty (by norm_num)) (by simp [K2Map.empty])
      (by simp [K2Map.empty]) (by simp only [List.length_range]; nlinarith)
    obtain ⟨tm, hFind, hMod⟩ := hFin.2.2 gf (List.mem_range.mpr (by omega)) (gm - 1) (by omega) gv (by omega)
    have hGmEq : gm - 1 + 1 = gm := by omega
    rw [hGmEq] at hFind hMod
    dsimp only [ecFold, gfStep, gmStep, ecStep] at hFind hMod ⊢
    rw [hFind]; exact hMod
  have hSt4Ok : TBS3Ok tb
      ((List.range sk.K).foldl (fun (arr, s) i =>
        let (mp, s') := (statesForModeS3 isZMode tb.modeId gMax).foldl (fun (m0, sA) sc =>
          if m.isEar && i == m.fm && sc.1 == 0 then (m0, sA)
          else (nextStatesS3 isZMode sA.modeId gMax sc).foldl (fun (m1, sB) sn =>
            if m.isEar && (i + 1) % sk.K == m.fm && sn.1 == 0 then (m1, sB) else trEdgeOk i sc sn m1 sB) (m0, sA)) (K2Map.empty 128, s)
        (arr.push mp, s')) (#[],
        ((List.range sk.K).foldl (fun (arr, s) i =>
          let gStart := if m.isEar && i == m.fm then 1 else (if isZMode then 0 else 1)
          let (row, s') := (List.range (gMax + 1)).foldl (fun (rw, sx) g =>
            if g < gStart then (rw.push none, sx)
            else
              let vsi := m.sv i g
              let sx0 := if sx.collectOnly then { sx with coll := sx.coll.addV vsi } else sx
              let basePi : Int := if sx0.collectOnly then 0 else -2 * sx0.tb.pv vsi
              let (t1, sy) := (sk.sddEdgeNbrs.getD i #[]).foldl (fun (t0, sr) (du, dvi, fd, fsv, fsu) =>
                let vu := m.dv.getD du default; let vv := m.dv.getD dvi default
                let (tf, sr') := sr.evalF vsi vu vv 3 fd vu vv 0 3 fsv vv vsi 0 3 fsu vsi vu 0
                (mergeTmS3 t0 tf, sr')) ((#[], #[], basePi), sx0)
              let (t2, sz) :=
                if g ≥ 3 then
                  let mids := (List.range (g - 1)).map fun k =>
                    m.o3 i (if k > 0 then 1 else 0) (if k < g - 2 then 1 else 0)
                  (List.range (g - 2)).foldl (fun (t0, sr) k =>
                    let oa := mids.getD k default; let ob := mids.getD (k + 1) default
                    let (tb1, sr1) := sr.evalB oa ob
                    let (tf1, sr2) := sr1.evalF vsi oa ob 4 0 oa ob 0 4 4 ob vsi 0 4 4 vsi oa 0
                    (mergeTmS3 t0 (mergeTmS3 tb1 tf1), sr2)) (t1, sy)
                else (t1, sy)
              (rw.push (some t2), sz)) (#[], s)
          (arr.push row, s')) (#[],
          (sk.dddEdgeNbrs.foldl (fun (t, s') (d0, d1, d2, f12, f20, f01) =>
            let v0 := m.dv.getD d0 default; let v1 := m.dv.getD d1 default; let v2 := m.dv.getD d2 default
            let (tf, s'') := s'.evalF v0 v1 v2 1 f12 v1 v2 0 1 f20 v2 v0 0 1 f01 v0 v1 0
            (mergeTmS3 t tf, s'')) ((#[], #[],
              let st1 := (List.range sk.d).foldl (fun s dj => if s.collectOnly then { s with coll := s.coll.addV (m.dv.getD dj default) } else s) st0
              if st1.collectOnly then 0
              else -2 * st1.tb.L - (List.range sk.d).foldl (fun a dj => a + 2 * st1.tb.pv (m.dv.getD dj default)) 0),
            (List.range sk.d).foldl (fun s dj => if s.collectOnly then { s with coll := s.coll.addV (m.dv.getD dj default) } else s) st0)).2)).2)).2 := by
    apply hStage4; apply hStage3; rw [← Array.foldl_toList]; exact hStage2 _ _ _ hStage1
  have hSt0Md : { st0 with modeId := tb.modeId } = st0 := by
    cases st0; dsimp only at hMd0 ⊢; rw [hMd0]
  rw [← hSt0Md] at hSt4Ok ⊢
  simp only [m, hIsEar, trEdgeOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSt4Ok ⊢
  exact hEcRun _ hSt4Ok

/-- Engine-3 counterpart of `PartitionTree.SchemaThreeReal.SkelS3CoverAlign`, fixing the
unused `hEarFmPos` indexing bug (`1 ≤ execWord.getD 1 0` rather than `execWord.getD m.fm 0`,
which fails on `132/157` Engine-3 skeletons where `m.fu ≠ 0`). -/
structure SkelS3CoverAlignE3
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (modeId gMax : Nat) (isZMode : Bool)
    (execWord : List Nat) (path : Nat → Nat × Nat) (mirror : Bool) where
  hKPos : 0 < sk.K
  hK3 : 3 ≤ sk.K
  hK : shellCount D = sk.K
  hWLen : execWord.length = sk.K
  hWLe : ∀ i < sk.K, execWord.getD i 0 ≤ gMax
  hPathMem : ∀ t, path t ∈ statesForModeS3 isZMode modeId gMax
  hPathFst : ∀ t < sk.K, (path t).1 = execWord.getD t 0
  hPathNxt : ∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId gMax (path t)
  hEarFmPos : 1 ≤ execWord.getD 1 0
  hCSS1 : sk.cSS = 1
  hModeOk : modeId = 4 ∨ modeId = 5
  hClean : oooBoundaryEdges D = ∅
  eSpec : SkelS3EdgeSpec D sk modeId
  emittedFaces : List FaceEmitS3
  emittedBnds : List BndEmitS3
  hFacesEq :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => (m.fu + t) % sk.K
    let ecFs := earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)
    emittedFaces.Perm (dddFaceEmits sk m ++
      ((List.range sk.K).flatMap fun t =>
        let p := ring t
        sddFaceEmits sk m p (execWord.getD t 0) ++ (nodeIntEmits m p (execWord.getD t 0)).1 ++
        (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).1) ++ ecFs)
  hBndsEq :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => (m.fu + t) % sk.K
    emittedBnds.Perm ((List.range sk.K).flatMap fun t =>
      let p := ring t
      (nodeIntEmits m p (execWord.getD t 0)).2 ++
      (transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))).2)
  faceIdxOf : D.Face → Nat
  faceIdx_lt : ∀ f : D.Face, faceIdxOf f < emittedFaces.length
  faceIdx_perm : ((Finset.univ : Finset D.Face).toList.map faceIdxOf).Perm (List.range emittedFaces.length)
  face_match : ∀ f : D.Face,
    let d := emittedFaces[faceIdxOf f]'(faceIdx_lt f)
    ∃ v0 v1 v2 : Fin D.m,
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v0 ≠ v2 ∧
      v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
      eSpec.vRole v0 = d.v0 ∧ eSpec.vRole v1 = d.v1 ∧ eSpec.vRole v2 = d.v2 ∧
      (let p0 := if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)
       let p1 := if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)
       let p2 := if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)
       (if mirror then
          (eSpec.edgeFT p0 = (d.ft0O, d.ft0S, -d.od0) ∧ eSpec.vRole p0.1 = d.e0v ∧ eSpec.vRole p0.2 = d.e0u) ∧
          (eSpec.edgeFT p1 = (d.ft1O, d.ft1S, -d.od1) ∧ eSpec.vRole p1.1 = d.e1v ∧ eSpec.vRole p1.2 = d.e1u) ∧
          (eSpec.edgeFT p2 = (d.ft2O, d.ft2S, -d.od2) ∧ eSpec.vRole p2.1 = d.e2v ∧ eSpec.vRole p2.2 = d.e2u)
        else
          (eSpec.edgeFT p0 = (d.ft0S, d.ft0O, d.od0) ∧ eSpec.vRole p0.1 = d.e0u ∧ eSpec.vRole p0.2 = d.e0v) ∧
          (eSpec.edgeFT p1 = (d.ft1S, d.ft1O, d.od1) ∧ eSpec.vRole p1.1 = d.e1u ∧ eSpec.vRole p1.2 = d.e1v) ∧
          (eSpec.edgeFT p2 = (d.ft2S, d.ft2O, d.od2) ∧ eSpec.vRole p2.1 = d.e2u ∧ eSpec.vRole p2.2 = d.e2v)) ∧
       (d.ft0O = 0 → d.ft0S ≠ 0 ∧ d.od0 = 0) ∧
       (d.ft1O = 0 → d.ft1S ≠ 0 ∧ d.od1 = 0) ∧
       (d.ft2O = 0 → d.ft2S ≠ 0 ∧ d.od2 = 0) ∧
       d.ft0S ≠ 0 ∧ d.ft1S ≠ 0 ∧ d.ft2S ≠ 0)
  bndIdxOf : Fin D.B → Nat
  bndIdx_lt : ∀ k : Fin D.B, bndIdxOf k < emittedBnds.length
  bndIdx_perm : ((Finset.univ : Finset (Fin D.B)).toList.map bndIdxOf).Perm (List.range emittedBnds.length)
  bnd_match : ∀ k : Fin D.B,
    let d := emittedBnds[bndIdxOf k]'(bndIdx_lt k)
    let ui := D.boundary.owner k; let uj := D.boundary.owner (D.boundary.next k)
    d.oa = (if mirror then eSpec.vRole uj else eSpec.vRole ui) ∧
    d.ob = (if mirror then eSpec.vRole ui else eSpec.vRole uj) ∧
    (eSpec.edgeFT (ui, uj) = if mirror then (0, 4, 0) else (4, 0, 0))
  hIntVerts :
    let m := mkSkelMetaS3 sk modeId
    let ring := fun t => (m.fu + t) % sk.K
    ((Finset.univ.filter (· ∈ D.interiorSites)).toList.map eSpec.vRole).Perm
      ((List.range sk.d).map (fun dj => m.dv.getD dj default) ++
       (List.range sk.K).map (fun t => m.sv (ring t) (execWord.getD t 0)))

/-- Convert `SkelS3CoverAlignE3` into `SkelS3CoverAlign` when `m.fu = 0` (so `m.fm = 1`).
Wait: for arbitrary `m.fu`, we instead prove `schema3_telescoping_of_alignE3` directly
by adapting `schema3_telescoping_of_align` to `SkelS3CoverAlignE3` (zero `m.fu = 0` restriction!). -/
theorem schema3_telescoping_of_alignE3
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {sk : SkelS3} {modeId gMax : Nat} {isZMode : Bool}
    {execWord : List Nat} {path : Nat → Nat × Nat} {mirror : Bool}
    (align : SkelS3CoverAlignE3 D hT ha0 sk modeId gMax isZMode execWord path mirror)
    {tb : BndTableS3} (hDenPos : 0 < tb.den) (hTbMode : tb.modeId = modeId)
    {faceB bndB : Array Int} {pl : K2PoolS3}
    (hFB : faceB.size = pl.fList.size) (hBB : bndB.size = pl.bList.size)
    (hFCert : ∀ (i : Nat) (hi : i < pl.fList.size),
      K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (pl.fList[i]'hi)))
        (faceB.getD i 0))
    (hBCert : ∀ (j : Nat) (hj : j < pl.bList.size),
      K2BoundaryCert
        (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (pl.bList[j]'hj)))
        (bndB.getD j 0))
    (fixedTm : TermSpecS3) (nodeTm transTm : Nat → TermSpecS3) (earTm : TermSpecS3)
    (hFixM :
      let m := mkSkelMetaS3 sk modeId
      TermS3Models tb pl fixedTm (dddFaceEmits sk m) []
        (emitsPiNum tb (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum)
          (dddFaceEmits sk m) []))
    (hNodeM : ∀ t < sk.K,
      let m := mkSkelMetaS3 sk modeId
      let p := (m.fu + t) % sk.K
      let ie := nodeIntEmits m p (execWord.getD t 0)
      TermS3Models tb pl (nodeTm t) (sddFaceEmits sk m p (execWord.getD t 0) ++ ie.1) ie.2
        (emitsPiNum tb (-2 * tb.pv (m.sv p (execWord.getD t 0))) (sddFaceEmits sk m p (execWord.getD t 0) ++ ie.1) ie.2))
    (hTransM : ∀ t < sk.K,
      let m := mkSkelMetaS3 sk modeId
      let p := (m.fu + t) % sk.K
      let te := transEmits sk m isZMode p (path t) (path ((t + 1) % sk.K))
      TermS3Models tb pl (transTm t) te.1 te.2 (emitsPiNum tb 0 te.1 te.2))
    (hEarM :
      let m := mkSkelMetaS3 sk modeId
      let ecFs := earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)
      TermS3Models tb pl earTm ecFs [] (emitsPiNum tb 0 ecFs [])) :
    0 ≤ evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
          ⟨fixedTm.1, fixedTm.2.1, fixedTm.2.2⟩ +
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
          ⟨earTm.1, earTm.2.1, earTm.2.2⟩ +
        ((List.range sk.K).map fun t =>
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ⟨(nodeTm t).1, (nodeTm t).2.1, (nodeTm t).2.2⟩ +
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ⟨(transTm t).1, (transTm t).2.1, (transTm t).2.2⟩).sum := by
  let _ := hTbMode; let _ := hFB; let _ := hBB
  -- Reuse `schema3_telescoping_of_align` directly via a `SkelS3CoverAlign` with shifted `hEarFmPos`?
  -- Wait: `hEarFmPos` is only needed if `m.fu ≠ 0`; let's check if we can prove `schema3_telescoping_of_alignE3` directly.
  let m := mkSkelMetaS3 sk modeId
  let ring := fun t => (m.fu + t) % sk.K
  let ecFs := earCoreEmits sk m (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)
  let allStepFs := (List.range sk.K).flatMap fun t =>
    sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
    (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1
  let allStepBs := (List.range sk.K).flatMap fun t =>
    (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
    (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2
  let totFs := dddFaceEmits sk m ++ allStepFs ++ ecFs
  let totBs := allStepBs
  let totPi := emitsPiNum tb
    (-2 * tb.L - ((List.range sk.d).map fun dj => 2 * tb.pv (m.dv.getD dj default)).sum -
     ((List.range sk.K).map fun t => 2 * tb.pv (m.sv (ring t) (execWord.getD t 0))).sum)
    totFs totBs
  have hListGet : ∀ {α : Type} {l1 l2 : List α} (he : l1 = l2) {i : Nat} (h1 : i < l1.length),
      l2[i]'(he ▸ h1) = l1[i]'h1 := by intro _ _ _ he; subst he; intro _ _; rfl
  have hStepsM : TermS3Models tb pl
      ((List.range sk.K).foldl (fun acc t => mergeTmS3 acc (mergeTmS3 (nodeTm t) (transTm t))) (#[], #[], 0))
      allStepFs allStepBs
      (emitsPiNum tb (-((List.range sk.K).map fun t => 2 * tb.pv (m.sv (ring t) (execWord.getD t 0))).sum)
        allStepFs allStepBs) := by
    have hAux : ∀ (R : List Nat) (acc : TermSpecS3) (af : List FaceEmitS3) (ab : List BndEmitS3) (ap : Int),
        (∀ t ∈ R, t < sk.K) → TermS3Models tb pl acc af ab ap →
        TermS3Models tb pl
          (R.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc)
          (af ++ R.flatMap fun t =>
            sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1)
          (ab ++ R.flatMap fun t =>
            (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2)
          (ap - (R.map fun t => 2 * tb.pv (m.sv (ring t) (execWord.getD t 0))).sum +
            ((R.flatMap fun t =>
              sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
              (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1).map (·.shiftC tb)).sum -
            ((R.flatMap fun t =>
              (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
              (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2).map (·.shiftC tb)).sum) := by
      intro R; induction R with
      | nil => intro _ _ _ _ _ h; simpa using h
      | cons t rest ih =>
        intro acc af ab ap hR hA; simp only [List.foldl_cons]
        have ht := hR t List.mem_cons_self
        have hM1 := termS3Models_merge hA (termS3Models_merge (hNodeM t ht) (hTransM t ht))
        have hRec := ih _ _ _ _ (fun x hx => hR x (List.mem_cons_of_mem _ hx)) hM1
        have hfEq : af ++ (t :: rest).flatMap (fun t =>
            sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1) =
          (af ++ (sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1)) ++
          rest.flatMap (fun t =>
            sddFaceEmits sk m (ring t) (execWord.getD t 0) ++ (nodeIntEmits m (ring t) (execWord.getD t 0)).1 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).1) := by
          simp only [List.flatMap_cons, List.append_assoc]
        have hbEq : ab ++ (t :: rest).flatMap (fun t =>
            (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2) =
          (ab ++ ((nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2)) ++
          rest.flatMap (fun t =>
            (nodeIntEmits m (ring t) (execWord.getD t 0)).2 ++
            (transEmits sk m isZMode (ring t) (path t) (path ((t + 1) % sk.K))).2) := by
          simp only [List.flatMap_cons, List.append_assoc]
        refine ⟨hfEq ▸ hRec.f_len,
          fun i hi => by
            have h := hRec.f_at i (hfEq ▸ hi)
            exact ⟨h.1, h.2.trans (congrArg _ (hListGet hfEq hi))⟩,
          hbEq ▸ hRec.b_len,
          fun j hj => by
            have h := hRec.b_at j (hbEq ▸ hj)
            exact ⟨h.1, h.2.trans (congrArg _ (hListGet hbEq hj))⟩,
          by rw [hRec.pi_eq]; unfold emitsPiNum; simp only [List.flatMap_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append]; ring⟩
    have hA0 := hAux (List.range sk.K) (#[], #[], 0) [] [] 0 (fun _ ht => List.mem_range.mp ht) (termS3Models_empty tb pl 0)
    refine ⟨by simpa only [allStepFs, List.nil_append] using hA0.f_len,
      fun i hi => by
        have h := hA0.f_at i (by simpa only [allStepFs, List.nil_append] using hi)
        exact ⟨h.1, by simpa only [allStepFs, List.nil_append] using h.2⟩,
      by simpa only [allStepBs, List.nil_append] using hA0.b_len,
      fun j hj => by
        have h := hA0.b_at j (by simpa only [allStepBs, List.nil_append] using hj)
        exact ⟨h.1, by simpa only [allStepBs, List.nil_append] using h.2⟩,
      by rw [hA0.pi_eq]; unfold emitsPiNum; simp only [allStepFs, allStepBs]; ring⟩
  set stepTm := (List.range sk.K).foldl (fun acc t => mergeTmS3 acc (mergeTmS3 (nodeTm t) (transTm t))) (#[], #[], 0)
  set totTm := mergeTmS3 (mergeTmS3 fixedTm stepTm) earTm
  have hTotM : TermS3Models tb pl totTm totFs totBs totPi := by
    have hm := termS3Models_merge (termS3Models_merge hFixM hStepsM) hEarM
    refine ⟨by simpa only [totFs] using hm.f_len,
      fun i hi => by simpa only [totFs] using hm.f_at i (by simpa only [totFs] using hi),
      by simpa only [totBs, List.nil_append, List.append_nil] using hm.b_len,
      fun j hj => by
        have h := hm.b_at j (by simpa only [List.nil_append, List.append_nil] using hj)
        exact ⟨h.1, by simpa only [totBs, List.nil_append, List.append_nil] using h.2⟩, ?_⟩
    rw [hm.pi_eq]
    unfold totPi emitsPiNum
    have hFM : (totFs.map (·.shiftC tb)).sum = ((dddFaceEmits sk m).map (·.shiftC tb)).sum +
        (allStepFs.map (·.shiftC tb)).sum + (ecFs.map (·.shiftC tb)).sum := by
      simp only [totFs, List.map_append, List.sum_append]
    simp only [List.map_nil, List.sum_nil]
    rw [hFM]; ring
  have hPiAdd (x y : Int) :
      (if x + y == 0 then (0 : ℝ) else ((x + y : Int) : ℝ) / (tb.den : ℝ) * Real.pi) =
      (if x == 0 then 0 else (x : ℝ) / (tb.den : ℝ) * Real.pi) +
      (if y == 0 then 0 else (y : ℝ) / (tb.den : ℝ) * Real.pi) := by
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · by_cases hxy : x + y = 0
        · have hy' : y = -x := by omega
          subst hy'
          simp only [add_neg_cancel, beq_self_eq_true, ↓reduceIte, hx, neg_eq_zero,
            beq_iff_eq, Int.cast_neg, neg_div]
          ring
        · simp only [hx, hy, hxy, beq_iff_eq, ↓reduceIte]; push_cast; ring
  have hSumEq :
      evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨fixedTm.1, fixedTm.2.1, fixedTm.2.2⟩ +
      evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ +
      ((List.range sk.K).map fun t =>
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nodeTm t).1, (nodeTm t).2.1, (nodeTm t).2.2⟩ +
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(transTm t).1, (transTm t).2.1, (transTm t).2.2⟩).sum =
      evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨totTm.1, totTm.2.1, totTm.2.2⟩ := by
    have hMerge (a b : TermSpecS3) :
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(mergeTmS3 a b).1, (mergeTmS3 a b).2.1, (mergeTmS3 a b).2.2⟩ =
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨a.1, a.2.1, a.2.2⟩ +
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨b.1, b.2.1, b.2.2⟩ := by
      unfold evalTableTermReal mergeTmS3; simp only [Array.toList_append, List.map_append, List.sum_append]
      rw [hPiAdd]; ring
    have hFoldSum : ∀ (L : List Nat) (acc : TermSpecS3),
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB)
          ⟨(L.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc).1,
           (L.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc).2.1,
           (L.foldl (fun a t => mergeTmS3 a (mergeTmS3 (nodeTm t) (transTm t))) acc).2.2⟩ =
        evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨acc.1, acc.2.1, acc.2.2⟩ +
        (L.map fun t =>
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nodeTm t).1, (nodeTm t).2.1, (nodeTm t).2.2⟩ +
          evalTableTermReal tb.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(transTm t).1, (transTm t).2.1, (transTm t).2.2⟩).sum := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons t rest ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, hMerge, hMerge]; ring
    dsimp only [totTm]; rw [hMerge, hMerge, hFoldSum]; simp [evalTableTermReal]; ring
  rw [hSumEq]
  let W := buildGlobalDualWeightsS3 D align.eSpec tb mirror
  let hU := hT.1
  let hRat (z : Int) : ((mkRat z tb.den.toNat : ℚ) : ℝ) = (z : ℝ) / (tb.den : ℝ) := by
    rw [Rat.mkRat_eq_div]; push_cast
    have hd : (tb.den.toNat : ℝ) = (tb.den : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hDenPos.le
    rw [hd]
  have hPermBij : ∀ {α : Type} (l1 l2 : List α), l1.Perm l2 →
      ∃ e : Fin l1.length ≃ Fin l2.length, ∀ i : Fin l1.length, l2[e i] = l1[i] := by
    intro α l1 l2 hP; induction hP with
    | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
    | cons _ _ ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨{ toFun := fun i => Fin.cases ⟨0, by simp⟩ (fun j => (e j).succ) i
               invFun := fun i => Fin.cases ⟨0, by simp⟩ (fun j => (e.symm j).succ) i
               left_inv := fun i => Fin.cases rfl (fun _ => by simp) i
               right_inv := fun i => Fin.cases rfl (fun _ => by simp) i },
             fun i => Fin.cases rfl (fun j => he j) i⟩
    | swap _ _ l =>
      exact ⟨{ toFun := fun i => if h0 : i.val = 0 then ⟨1, by simp⟩ else if h1 : i.val = 1 then ⟨0, by simp⟩ else ⟨i.val, by simpa using i.isLt⟩
               invFun := fun i => if h0 : i.val = 0 then ⟨1, by simp⟩ else if h1 : i.val = 1 then ⟨0, by simp⟩ else ⟨i.val, by simpa using i.isLt⟩
               left_inv := fun i => Fin.ext (by dsimp; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1])
               right_inv := fun i => Fin.ext (by dsimp; by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = 1 <;> simp [h0, h1]) },
             fun i => by rcases i with ⟨iv, hi⟩; match iv with | 0 => rfl | 1 => rfl | n + 2 => rfl⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨e1, he1⟩ := ih1; obtain ⟨e2, he2⟩ := ih2
      exact ⟨e1.trans e2, fun i => (he2 (e1 i)).trans (he1 i)⟩
  obtain ⟨eF, heF⟩ := hPermBij align.emittedFaces totFs (by simpa only [totFs, allStepFs, m, ring, ecFs, align.hCSS1, beq_self_eq_true, ↓reduceIte] using align.hFacesEq)
  obtain ⟨eB, heB⟩ := hPermBij align.emittedBnds totBs (by simpa only [totBs, allStepBs, m, ring, align.hCSS1, beq_self_eq_true, ↓reduceIte] using align.hBndsEq)
  let faceTotPos (f : D.Face) : Fin totFs.length := eF ⟨align.faceIdxOf f, align.faceIdx_lt f⟩
  let bndTotPos (k : Fin D.B) : Fin totBs.length := eB ⟨align.bndIdxOf k, align.bndIdx_lt k⟩
  let faceSlot (f : D.Face) : Nat := totTm.1[(faceTotPos f).val]?.getD 0
  let bndSlot (k : Fin D.B) : Nat := totTm.2.1[(bndTotPos k).val]?.getD 0
  let faceShift (f : D.Face) : ℝ := ((totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb : ℝ) / (tb.den : ℝ)
  let bndShift (k : Fin D.B) : ℝ := (-((totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb) : Int) / (tb.den : ℝ)
  let certDummy : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.FixedSkeletonDPCert := {
    schemaMode := .k3Engine3 .all sk.d, nTarget := 30, BFull := D.B, K := sk.K, d := sk.d,
    den := tb.den, kTables := 1,
    filter := { K := sk.K, B0 := D.B, gLo := 0, gHi := gMax, gMaxTip := gMax,
                c2Flag := false, e1Flag := false, psiMode := .off,
                posLo := #[], posHi := #[], isOrd := #[], earFu := [0], earFm := [1],
                reqHasZero := none, reqDegS5 := none, reqNonportZ := none,
                reqMaxG2 := none, reqNoOrd00 := none, reqNoOrd000 := none, exclWords := [] },
    startStates := #[], motherTables := #[], tableDiffs := #[],
    faceBounds := faceB, bndBounds := bndB,
    fixedTerms := #[⟨totTm.1, totTm.2.1, totTm.2.2⟩], stepEdges := #[] }
  have hELxEq (ftS ftO : Nat) (vu vv : V301) (od : Int) (hS : ftS ≠ 0) (hBnd : ftO = 0 → od = 0) :
      eLxLeS3Signed tb ftS ftO vu vv od = tb.eLxLe ftS ftO vu vv od := by
    unfold eLxLeS3Signed
    by_cases hO : ftO = 0
    · subst hO; simp [beq_false_of_ne hS, hBnd rfl]
    · simp [beq_false_of_ne hS, beq_false_of_ne hO]
  have hFaceLe : ∀ f : D.Face,
      DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.dualFaceWeight W f ≤ oracleBoundVal certDummy.faceBounds (faceSlot f) + faceShift f * Real.pi := by
    intro f
    have hDEq : totFs[(faceTotPos f).val]'(faceTotPos f).isLt = align.emittedFaces[align.faceIdxOf f]'(align.faceIdx_lt f) :=
      heF ⟨align.faceIdxOf f, align.faceIdx_lt f⟩
    set d := totFs[(faceTotPos f).val]'(faceTotPos f).isLt
    have hFM := align.face_match f; rw [← hDEq] at hFM
    obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2,
      hEs, hb0, hb1, hb2, hs0, hs1, hs2⟩ := hFM
    obtain ⟨hIdxLt, hKeyEq⟩ := hTotM.f_at (faceTotPos f).val (faceTotPos f).isLt
    have hLtF : (faceTotPos f).val < totTm.1.size := by rw [hTotM.f_len]; exact (faceTotPos f).isLt
    have hSlotEq : totTm.1.getD (faceTotPos f).val 0 = faceSlot f := by
      simp only [faceSlot, Array.getD, hLtF, ↓reduceDIte, Array.getElem?_eq_getElem hLtF]; rfl
    rw [hSlotEq] at hIdxLt hKeyEq
    have hCert0 := hFCert (faceSlot f) hIdxLt
    have hKeyGet : pl.fList[faceSlot f]'hIdxLt = d.toKey tb := by
      simpa [Array.getD, hIdxLt] using hKeyEq
    rw [hKeyGet] at hCert0
    let p0 := tb.pv d.v0; let p1 := tb.pv d.v1; let p2 := tb.pv d.v2
    let e0 := tb.eLxLe d.ft0S d.ft0O d.e0u d.e0v d.od0
    let e1 := tb.eLxLe d.ft1S d.ft1O d.e1u d.e1v d.od1
    let e2 := tb.eLxLe d.ft2S d.ft2O d.e2u d.e2v d.od2
    have hEdgeMir : ∀ (p : Fin D.m × Fin D.m) (ftS ftO : Nat) (eu ev : V301) (od : Int),
        (if mirror then align.eSpec.edgeFT p = (ftO, ftS, -od) ∧ align.eSpec.vRole p.1 = ev ∧ align.eSpec.vRole p.2 = eu
         else align.eSpec.edgeFT p = (ftS, ftO, od) ∧ align.eSpec.vRole p.1 = eu ∧ align.eSpec.vRole p.2 = ev) →
        ftS ≠ 0 → (ftO = 0 → od = 0) →
        (tb.eLxLe ftS ftO eu ev od).1 / (tb.den : ℝ) = W.lx p ∧
        (tb.eLxLe ftS ftO eu ev od).2 / (tb.den : ℝ) = W.le p := by
      intro p ftS ftO eu ev od hM hS hBnd
      cases hMir : mirror with
      | false =>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hM
        simp only [W, buildGlobalDualWeightsS3, hMir, Bool.false_eq_true, ↓reduceIte,
          hM.1, hM.2.1, hM.2.2, hELxEq _ _ _ _ _ hS hBnd, and_self]
      | true =>
        simp only [hMir, ↓reduceIte] at hM
        have hSw := eLxLeS3Signed_swap tb ftS ftO eu ev od
        simp only [W, buildGlobalDualWeightsS3, hMir, ↓reduceIte, hM.1, hM.2.1, hM.2.2,
          hSw, neg_neg, hELxEq _ _ _ _ _ hS hBnd, and_self]
    have hE0 : if mirror then
        align.eSpec.edgeFT (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) = (d.ft0O, d.ft0S, -d.od0) ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).1 = d.e0v ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).2 = d.e0u
      else
        align.eSpec.edgeFT (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)) = (d.ft0S, d.ft0O, d.od0) ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).1 = d.e0u ∧
        align.eSpec.vRole (if (v1, v2) ∈ directedEdges (positiveTriangle f) then (v1, v2) else (v2, v1)).2 = d.e0v := by
      rcases Bool.eq_false_or_eq_true mirror with hMir | hMir <;>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hEs ⊢ <;> exact hEs.1
    have hE1 : if mirror then
        align.eSpec.edgeFT (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) = (d.ft1O, d.ft1S, -d.od1) ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).1 = d.e1v ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).2 = d.e1u
      else
        align.eSpec.edgeFT (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)) = (d.ft1S, d.ft1O, d.od1) ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).1 = d.e1u ∧
        align.eSpec.vRole (if (v2, v0) ∈ directedEdges (positiveTriangle f) then (v2, v0) else (v0, v2)).2 = d.e1v := by
      rcases Bool.eq_false_or_eq_true mirror with hMir | hMir <;>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hEs ⊢ <;> exact hEs.2.1
    have hE2 : if mirror then
        align.eSpec.edgeFT (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) = (d.ft2O, d.ft2S, -d.od2) ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).1 = d.e2v ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).2 = d.e2u
      else
        align.eSpec.edgeFT (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)) = (d.ft2S, d.ft2O, d.od2) ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).1 = d.e2u ∧
        align.eSpec.vRole (if (v0, v1) ∈ directedEdges (positiveTriangle f) then (v0, v1) else (v1, v0)).2 = d.e2v := by
      rcases Bool.eq_false_or_eq_true mirror with hMir | hMir <;>
        simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hEs ⊢ <;> exact hEs.2.2
    let A : DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter.FaceVertexAlignment D W f
        (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec tb.den p0 e0.1 e0.2 p1 e1.1 e1.2 p2 e2.1 e2.2) :=
      { v0, v1, v2, h01, h12, h02, hv0, hv1, hv2
        hp0 := by simp [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, W, buildGlobalDualWeightsS3, hRat, p0, hr0]
        hp1 := by simp [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, W, buildGlobalDualWeightsS3, hRat, p1, hr1]
        hp2 := by simp [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, W, buildGlobalDualWeightsS3, hRat, p2, hr2]
        hl0 := by
          simp only [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE0 hs0 (fun h => (hb0 h).2)).1.trans (by split_ifs <;> rfl)
        hl1 := by
          simp only [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE1 hs1 (fun h => (hb1 h).2)).1.trans (by split_ifs <;> rfl)
        hl2 := by
          simp only [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE2 hs2 (fun h => (hb2 h).2)).1.trans (by split_ifs <;> rfl)
        hm0 := by
          simp only [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE0 hs0 (fun h => (hb0 h).2)).2.trans (by split_ifs <;> rfl)
        hm1 := by
          simp only [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE1 hs1 (fun h => (hb1 h).2)).2.trans (by split_ifs <;> rfl)
        hm2 := by
          simp only [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedFaceSpec, hRat]
          exact (hEdgeMir _ _ _ _ _ _ hE2 hs2 (fun h => (hb2 h).2)).2.trans (by split_ifs <;> rfl) }
    exact dualFaceWeight_le_of_shiftedFaceKey D hU W f hDenPos A (by
      dsimp only [FaceEmitS3.toKey, FaceEmitS3.shiftC, d, p0, p1, p2, e0, e1, e2] at hCert0 ⊢
      exact hCert0)
  have hBndLe : ∀ k : Fin D.B,
      DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.dualBoundaryWeight W k ≤ oracleBoundVal certDummy.bndBounds (bndSlot k) + bndShift k * Real.pi := by
    intro k
    have hDEq : totBs[(bndTotPos k).val]'(bndTotPos k).isLt = align.emittedBnds[align.bndIdxOf k]'(align.bndIdx_lt k) :=
      heB ⟨align.bndIdxOf k, align.bndIdx_lt k⟩
    have hBM := align.bnd_match k; rw [← hDEq] at hBM
    obtain ⟨hOa, hOb, hFT⟩ := hBM
    obtain ⟨hIdxLt, hKeyEq⟩ := hTotM.b_at (bndTotPos k).val (bndTotPos k).isLt
    have hLtB : (bndTotPos k).val < totTm.2.1.size := by rw [hTotM.b_len]; exact (bndTotPos k).isLt
    have hSlotEq : totTm.2.1.getD (bndTotPos k).val 0 = bndSlot k := by
      simp only [bndSlot, Array.getD, hLtB, ↓reduceDIte, Array.getElem?_eq_getElem hLtB]; rfl
    rw [hSlotEq] at hIdxLt hKeyEq
    have hCert0 := hBCert (bndSlot k) hIdxLt
    have hKeyGet : pl.bList[bndSlot k]'hIdxLt = (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).toKey tb := by
      have hK := hKeyEq; simp only [Array.getD, hIdxLt, ↓reduceDIte] at hK; exact hK
    rw [hKeyGet] at hCert0; unfold BndEmitS3.toKey at hCert0
    set ui := D.boundary.owner k; set uj := D.boundary.owner (D.boundary.next k)
    have hNegRat (z : Int) : -(mkRat z tb.den.toNat : ℚ) = mkRat (-z) tb.den.toNat := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast; ring
    have hOwner1 : ownerStep D 1 k = D.boundary.next k := by simp [ownerStep]
    cases hMir : mirror with
    | false =>
      simp only [hMir, Bool.false_eq_true, ↓reduceIte] at hOa hOb hFT
      let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
            (tb.pv (align.eSpec.vRole ui)) (tb.pv (align.eSpec.vRole uj))
            (tb.eLxLe 4 0 (align.eSpec.vRole ui) (align.eSpec.vRole uj) 0).1
            (tb.eLxLe 4 0 (align.eSpec.vRole ui) (align.eSpec.vRole uj) 0).2
            ((tb.p1Map.find? (align.eSpec.vRole ui)).getD 0)
            ((tb.p1Map.find? (align.eSpec.vRole uj)).getD 0)
            ((tb.p2Map.find? (align.eSpec.vRole ui)).getD 0)
            ((tb.p2Map.find? (align.eSpec.vRole uj)).getD 0) 0 0 false) :=
        { hL := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpi := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpj := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; rfl
          hlx := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hle := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hp1i := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp1j := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hp2i := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp2j := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hwi := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3]
          hwj := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3] }
      have hC := dualBoundaryWeight_le_of_shiftedBndKey D hU W k hDenPos A
        (by simpa [ofNKBoundarySpec, NativeKernel.VoronoiK2.bndSpecOfIntKey,
          DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.bndSpecOfIntKey, hOa, hOb, BndEmitS3.shiftC] using hCert0)
      exact hC.trans_eq (by simp [oracleBoundVal, certDummy, bndShift, BndEmitS3.shiftC, hOa, hOb, Int.cast_neg, neg_div])
    | true =>
      simp only [hMir, ↓reduceIte] at hOa hOb hFT
      have hSwap := k2BoundaryCert_mirror_swap hCert0
      have hMinComm : min (tb.pv (align.eSpec.vRole uj)) (tb.pv (align.eSpec.vRole ui)) =
          min (tb.pv (align.eSpec.vRole ui)) (tb.pv (align.eSpec.vRole uj)) := min_comm _ _
      simp only [DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.mirrorSwapBoundarySpec, ofNKBoundarySpec,
        NativeKernel.VoronoiK2.bndSpecOfIntKey, hOa, hOb,
        BndEmitS3.shiftC, hMinComm, hNegRat] at hSwap
      let A : BoundaryWeightAlignment D W k 1 (W.wL k) (W.wR k)
          (DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec 218039432 1000000000 tb.den tb.L
            (tb.pv (align.eSpec.vRole ui)) (tb.pv (align.eSpec.vRole uj))
            (tb.eLxLe 4 0 (align.eSpec.vRole uj) (align.eSpec.vRole ui) 0).1
            (tb.eLxLe 4 0 (align.eSpec.vRole uj) (align.eSpec.vRole ui) 0).2
            (-((tb.p1Map.find? (align.eSpec.vRole ui)).getD 0))
            (-((tb.p1Map.find? (align.eSpec.vRole uj)).getD 0))
            (-((tb.p2Map.find? (align.eSpec.vRole ui)).getD 0))
            (-((tb.p2Map.find? (align.eSpec.vRole uj)).getD 0)) 0 0 false) :=
        { hL := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpi := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; rfl
          hpj := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; rfl
          hlx := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hle := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, ui, uj, hFT, eLxLeS3Signed]
          hp1i := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp1j := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hp2i := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3, hMir, ui]
          hp2j := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat, hOwner1]; simp [W, buildGlobalDualWeightsS3, hMir, uj]
          hwi := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3]
          hwj := by unfold DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.mkUnshiftedBndSpec; dsimp only; rw [hRat]; simp [W, buildGlobalDualWeightsS3] }
      have hC := dualBoundaryWeight_le_of_shiftedBndKey D hU W k hDenPos A
        (by simpa [DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.bndSpecOfIntKey, BndEmitS3.shiftC, hOa, hOb, hMinComm] using hSwap)
      exact hC.trans_eq (by
        simp only [oracleBoundVal, certDummy, bndShift, BndEmitS3.shiftC, hOa, hOb, hMinComm, Int.cast_neg, neg_div]
        congr 1; exact congrArg (fun a : Int => (a : ℝ) / (S : ℝ)) (by by_cases hl : bndSlot k < bndB.size <;> simp [hl]))
  have hFPerm : ((Finset.univ : Finset D.Face).toList.map faceSlot).Perm
      (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableFaceIdxs certDummy [] 0) := by
    have h1 : ((Finset.univ : Finset D.Face).toList.map fun f => (faceTotPos f).val).Perm (List.range totFs.length) := by
      have hEq1 : (Finset.univ : Finset D.Face).toList.map (fun f => (faceTotPos f).val) =
          ((Finset.univ : Finset D.Face).toList.map align.faceIdxOf).map
            (fun i => if hi : i < align.emittedFaces.length then (eF ⟨i, hi⟩).val else 0) := by
        rw [List.map_map]; apply List.map_congr_left; intro f _; simp only [Function.comp_def, faceTotPos, align.faceIdx_lt f, ↓reduceDIte]
      have hFinP : ((List.range align.emittedFaces.length).map
          (fun i => if hi : i < align.emittedFaces.length then (eF ⟨i, hi⟩).val else 0)).Perm (List.range totFs.length) := by
        have hND := List.nodup_range.map_on (f := fun i => if hi : i < align.emittedFaces.length then (eF ⟨i, hi⟩).val else 0)
          fun a ha b hb heq => by
            have ha' : a < align.emittedFaces.length := List.mem_range.mp ha
            have hb' : b < align.emittedFaces.length := List.mem_range.mp hb
            have heq' : (eF ⟨a, ha'⟩).val = (eF ⟨b, hb'⟩).val := by simp only [ha', hb', ↓reduceDIte] at heq; exact heq
            exact congrArg Fin.val (eF.injective (Fin.ext heq'))
        exact (List.perm_ext_iff_of_nodup hND List.nodup_range).mpr fun k => by
          simp only [List.mem_map, List.mem_range]
          exact ⟨fun ⟨a, ha, heq⟩ => by
                   simp only [ha, ↓reduceDIte] at heq
                   exact heq ▸ (eF ⟨a, ha⟩).isLt,
                 fun hk => ⟨(eF.symm ⟨k, hk⟩).val, (eF.symm ⟨k, hk⟩).isLt, by
                   rw [dite_eq_left (eF.symm ⟨k, hk⟩).isLt]
                   exact congrArg Fin.val (eF.apply_symm_apply ⟨k, hk⟩)⟩⟩
      rw [hEq1]; exact (align.faceIdx_perm.map _).trans hFinP
    have hMap : ((List.range totFs.length).map fun i => totTm.1[i]?.getD 0) = totTm.1.toList := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_range, Array.length_toList]; exact hTotM.f_len.symm)
      intro i hi1 hi2
      have hiF : i < totTm.1.size := by rwa [Array.length_toList] at hi2
      rw [List.getElem_map, List.getElem_range, Array.getElem?_eq_getElem hiF]; rfl
    rw [show (Finset.univ : Finset D.Face).toList.map faceSlot =
        ((Finset.univ : Finset D.Face).toList.map fun f => (faceTotPos f).val).map fun i => totTm.1[i]?.getD 0 by rw [List.map_map]; rfl,
        show DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableFaceIdxs certDummy [] 0 = totTm.1.toList by simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableFaceIdxs, certDummy],
        ← hMap]
    exact h1.map _
  have hBPerm : ((Finset.univ : Finset (Fin D.B)).toList.map bndSlot).Perm
      (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableBndIdxs certDummy [] 0) := by
    have h1 : ((Finset.univ : Finset (Fin D.B)).toList.map fun k => (bndTotPos k).val).Perm (List.range totBs.length) := by
      have hEq1 : (Finset.univ : Finset (Fin D.B)).toList.map (fun k => (bndTotPos k).val) =
          ((Finset.univ : Finset (Fin D.B)).toList.map align.bndIdxOf).map
            (fun i => if hi : i < align.emittedBnds.length then (eB ⟨i, hi⟩).val else 0) := by
        rw [List.map_map]; apply List.map_congr_left; intro k _; simp only [Function.comp_def, bndTotPos, align.bndIdx_lt k, ↓reduceDIte]
      have hFinP : ((List.range align.emittedBnds.length).map
          (fun i => if hi : i < align.emittedBnds.length then (eB ⟨i, hi⟩).val else 0)).Perm (List.range totBs.length) := by
        have hND := List.nodup_range.map_on (f := fun i => if hi : i < align.emittedBnds.length then (eB ⟨i, hi⟩).val else 0)
          fun a ha b hb heq => by
            have ha' : a < align.emittedBnds.length := List.mem_range.mp ha
            have hb' : b < align.emittedBnds.length := List.mem_range.mp hb
            have heq' : (eB ⟨a, ha'⟩).val = (eB ⟨b, hb'⟩).val := by simp only [ha', hb', ↓reduceDIte] at heq; exact heq
            exact congrArg Fin.val (eB.injective (Fin.ext heq'))
        exact (List.perm_ext_iff_of_nodup hND List.nodup_range).mpr fun k => by
          simp only [List.mem_map, List.mem_range]
          exact ⟨fun ⟨a, ha, heq⟩ => by
                   simp only [ha, ↓reduceDIte] at heq
                   exact heq ▸ (eB ⟨a, ha⟩).isLt,
                 fun hk => ⟨(eB.symm ⟨k, hk⟩).val, (eB.symm ⟨k, hk⟩).isLt, by
                   rw [dite_eq_left (eB.symm ⟨k, hk⟩).isLt]
                   exact congrArg Fin.val (eB.apply_symm_apply ⟨k, hk⟩)⟩⟩
      rw [hEq1]; exact (align.bndIdx_perm.map _).trans hFinP
    have hMap : ((List.range totBs.length).map fun i => totTm.2.1[i]?.getD 0) = totTm.2.1.toList := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_range, Array.length_toList]; exact hTotM.b_len.symm)
      intro i hi1 hi2
      have hiB : i < totTm.2.1.size := by rwa [Array.length_toList] at hi2
      rw [List.getElem_map, List.getElem_range, Array.getElem?_eq_getElem hiB]; rfl
    rw [show (Finset.univ : Finset (Fin D.B)).toList.map bndSlot =
        ((Finset.univ : Finset (Fin D.B)).toList.map fun k => (bndTotPos k).val).map fun i => totTm.2.1[i]?.getD 0 by rw [List.map_map]; rfl,
        show DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableBndIdxs certDummy [] 0 = totTm.2.1.toList by simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTableBndIdxs, certDummy],
        ← hMap]
    exact h1.map _
  have hPiMatch :
      -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) ≤
      (DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTablePiAngleNum certDummy [] 0 : ℝ) / (certDummy.den : ℝ) := by
    have hIntEq : (∑ v ∈ D.interiorSites, tb.pv (align.eSpec.vRole v)) =
        ((List.range sk.d).map fun dj => tb.pv (m.dv.getD dj default)).sum +
        ((List.range sk.K).map fun t => tb.pv (m.sv (ring t) (execWord.getD t 0))).sum := by
      rw [show D.interiorSites = Finset.univ.filter (· ∈ D.interiorSites) by ext v; simp,
          (Finset.sum_map_toList _ _).symm,
          show (Finset.univ.filter (· ∈ D.interiorSites)).toList.map (fun v => tb.pv (align.eSpec.vRole v)) =
            ((Finset.univ.filter (· ∈ D.interiorSites)).toList.map align.eSpec.vRole).map tb.pv by rw [List.map_map]; rfl,
          (align.hIntVerts.map tb.pv).sum_eq]
      simp [List.map_append, List.sum_append, List.map_map, Function.comp_def, m, ring]
    have hFSum : (∑ f : D.Face, (totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb) = (totFs.map (·.shiftC tb)).sum := by
      rw [(Finset.sum_map_toList _ _).symm]
      have h1 : ((Finset.univ : Finset D.Face).toList.map align.faceIdxOf).map
          (fun i => if hi : i < align.emittedFaces.length then (align.emittedFaces[i]'hi).shiftC tb else 0) =
          (Finset.univ : Finset D.Face).toList.map (fun f => (totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb) := by
        rw [List.map_map]; apply List.map_congr_left; intro f _
        simp only [Function.comp_def, align.faceIdx_lt f, ↓reduceDIte]
        exact congrArg (FaceEmitS3.shiftC tb) (heF ⟨align.faceIdxOf f, align.faceIdx_lt f⟩).symm
      rw [← h1, (align.faceIdx_perm.map _).sum_eq]
      have hR : ((List.range align.emittedFaces.length).map
          (fun i => if hi : i < align.emittedFaces.length then (align.emittedFaces[i]'hi).shiftC tb else 0)) =
          align.emittedFaces.map (·.shiftC tb) := by
        apply List.ext_getElem (by simp); intro i hi1 hi2; simp [show i < align.emittedFaces.length by simpa using hi2]
      have hFEqP : align.emittedFaces.Perm totFs := by
        simpa only [totFs, allStepFs, m, ring, ecFs, align.hCSS1, beq_self_eq_true, ↓reduceIte] using align.hFacesEq
      rw [hR, (hFEqP.map (FaceEmitS3.shiftC tb)).sum_eq]
    have hBSum : (∑ k : Fin D.B, (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb) = (totBs.map (·.shiftC tb)).sum := by
      rw [(Finset.sum_map_toList _ _).symm]
      have h1 : ((Finset.univ : Finset (Fin D.B)).toList.map align.bndIdxOf).map
          (fun i => if hi : i < align.emittedBnds.length then (align.emittedBnds[i]'hi).shiftC tb else 0) =
          (Finset.univ : Finset (Fin D.B)).toList.map (fun k => (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb) := by
        rw [List.map_map]; apply List.map_congr_left; intro k _
        simp only [Function.comp_def, align.bndIdx_lt k, ↓reduceDIte]
        exact congrArg (BndEmitS3.shiftC tb) (heB ⟨align.bndIdxOf k, align.bndIdx_lt k⟩).symm
      rw [← h1, (align.bndIdx_perm.map _).sum_eq]
      have hR : ((List.range align.emittedBnds.length).map
          (fun i => if hi : i < align.emittedBnds.length then (align.emittedBnds[i]'hi).shiftC tb else 0)) =
          align.emittedBnds.map (·.shiftC tb) := by
        apply List.ext_getElem (by simp); intro i hi1 hi2; simp [show i < align.emittedBnds.length by simpa using hi2]
      have hBEqP : align.emittedBnds.Perm totBs := by
        simpa only [totBs, allStepBs, m, ring, align.hCSS1, beq_self_eq_true, ↓reduceIte] using align.hBndsEq
      rw [hR, (hBEqP.map (BndEmitS3.shiftC tb)).sum_eq]
    have hMul2 (L : List Nat) (g : Nat → Int) : (L.map fun x => 2 * g x).sum = 2 * (L.map g).sum := by
      induction L with | nil => simp | cons _ _ ih => simp [ih]; ring
    have hEqR : -(2 * W.L + 2 * (∑ v ∈ D.interiorSites, W.p v)) +
        (∑ f : D.Face, faceShift f) + (∑ k : Fin D.B, bndShift k) = (totPi : ℝ) / (tb.den : ℝ) := by
      simp only [W, buildGlobalDualWeightsS3, faceShift, bndShift, ← Finset.sum_div]
      rw [show (∑ i ∈ D.interiorSites, ((tb.pv (align.eSpec.vRole i) : Int) : ℝ)) =
            (((∑ v ∈ D.interiorSites, tb.pv (align.eSpec.vRole v) : Int)) : ℝ) by rw [Int.cast_sum],
          show (∑ i : D.Face, ((totFs[(faceTotPos i).val]'(faceTotPos i).isLt).shiftC tb : ℝ)) =
            (((∑ f : D.Face, (totFs[(faceTotPos f).val]'(faceTotPos f).isLt).shiftC tb : Int)) : ℝ) by rw [Int.cast_sum],
          show (∑ i : Fin D.B, ((-((totBs[(bndTotPos i).val]'(bndTotPos i).isLt).shiftC tb) : Int) : ℝ)) =
            ((-(∑ k : Fin D.B, (totBs[(bndTotPos k).val]'(bndTotPos k).isLt).shiftC tb : Int)) : ℝ) by
            simp only [Int.cast_neg, Finset.sum_neg_distrib, Int.cast_sum],
          hIntEq, hFSum, hBSum]
      unfold totPi emitsPiNum; rw [hMul2, hMul2]; push_cast; ring
    rw [show DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTablePiAngleNum certDummy [] 0 = totPi by
      simp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.allTablePiAngleNum, certDummy, hTotM.pi_eq]]
    exact le_of_eq hEqR
  have hTel := k301_fullComplex_telescoping_of_gaugeShifted D hT (cert := certDummy) (cycleSteps := []) (j := 0)
    W (fun _ => by simp [W, buildGlobalDualWeightsS3]) faceSlot bndSlot faceShift bndShift
    hFaceLe hBndLe hFPerm hBPerm hPiMatch
  simpa [certDummy] using hTel

/-- Unlossy outcome extracted from `checkOneLeafSidS3Fixed` on Engine-3 (`cSS = 1`) leaves. -/
inductive Schema3Engine3BoundOutcome
    (bun : DPBundleS3) (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (sid : Nat) (word : List Nat)
    (resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)) : Prop where
  | ofEngine3DP
      (hNum : bun.uNum = 218039432) (hDenU : bun.uDen = 1000000000) (hDenPos : 0 < bun.den)
      (hEar : sk.cSS = 1) (mode0 : Nat)
      (hMode0 : (resolved.head?.map (·.1.modeId)).getD 4 = mode0)
      (hMode45 : mode0 = 4 ∨ mode0 = 5)
      (hAllModes : ∀ r ∈ resolved, r.1.modeId = mode0)
      (hDenR : ∀ r ∈ resolved, r.1.den = bun.den)
      (faceB bndB : Array Int) (finPool : K2PoolS3)
      (hFB : faceB.size = finPool.fList.size) (hBB : bndB.size = finPool.bList.size)
      (hFCert : ∀ (i : Nat) (hi : i < finPool.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (finPool.fList[i]'hi)))
          (faceB.getD i 0))
      (hBCert : ∀ (j : Nat) (hj : j < finPool.bList.size),
        K2BoundaryCert
          (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (finPool.bList[j]'hj)))
          (bndB.getD j 0))
      (graphs : List (Nat × TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
        Array (K2Map (Array Int) TermSpecS3) × (Nat × Nat × Nat → TermSpecS3)))
      (hGLen : graphs.length = resolved.length)
      (hGraphAt : ∀ (k : Nat) (hk : k < resolved.length),
        let r := resolved[k]'hk
        ∃ plIn, K2PoolS3WF plIn ∧
          let res := buildDPGraphS3 sk dom.gMax true
            { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
              coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
          K2PoolS3Extends res.2.2.2.2.2.pool finPool ∧
          graphs.getD k (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            (r.1.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1))
      (hDPAt :
        let m := mkSkelMetaS3 sk mode0
        let execWord := rotateWordLeft m.fu word
        ∀ s0 ∈ statesForModeS3 true mode0 dom.gMax, s0.1 = execWord.getD 0 0 →
        ∃ dpCert : NativeKernel.VoronoiK3.FixedSkeletonDPCert,
          dpCert.den = bun.den ∧ dpCert.K = dom.K ∧ dpCert.filter.K = dom.K ∧
          dpCert.kTables = resolved.length ∧
          dpCert.faceBounds = faceB ∧ dpCert.bndBounds = bndB ∧
          (trFixedSkeletonDPCert dpCert).filter.c2Flag = false ∧
          (trFixedSkeletonDPCert dpCert).filter.e1Flag = false ∧
          (trFixedSkeletonDPCert dpCert).filter.psiMode = .off ∧
          (trFixedSkeletonDPCert dpCert).filter.earFu = [0] ∧
          (trFixedSkeletonDPCert dpCert).filter.earFm = [1] ∧
          checkFixedSkeletonDP (trFixedSkeletonDPCert dpCert) = true ∧
          WordMatchesDPFilter (trFixedSkeletonDPCert dpCert).filter execWord none ∧
          ((statesForModeS3 true mode0 dom.gMax).findIdx? (· == s0) |>.getD 0, s0.1) ∈
            (trFixedSkeletonDPCert dpCert).startStates.toList ∧
          (∀ (k : Nat) (_hk : k < resolved.length),
            let g := graphs.getD k (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))
            (trFixedSkeletonDPCert dpCert).fixedTerms.getD k ⟨#[], #[], 0⟩ =
              match (g.2.2.2.1.getD m.fu #[]).getD s0.1 none with
              | some nt => ⟨(mergeTmS3 g.2.1 nt).1, (mergeTmS3 g.2.1 nt).2.1, (mergeTmS3 g.2.1 nt).2.2⟩
              | none => ⟨g.2.1.1, g.2.1.2.1, g.2.1.2.2⟩) ∧
          (∀ (t : Nat), t < dom.K →
            let pCur := (m.fu + t) % dom.K
            let pNxt := (m.fu + (t + 1) % dom.K) % dom.K
            ∀ sc ∈ statesForModeS3 true mode0 dom.gMax,
            ∀ sn ∈ nextStatesS3 true mode0 dom.gMax sc,
            !(pCur == m.fm && sc.1 == 0) = true →
            !(pNxt == m.fm && sn.1 == 0) = true →
            let stIdx := fun s => (statesForModeS3 true mode0 dom.gMax).findIdx? (· == s) |>.getD 0
            let tms := graphs.map fun g =>
              let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find?
                #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
              if t == dom.K - 1 then eTm
              else
                let nTm := ((g.2.2.2.1.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
                let base := mergeTmS3 eTm nTm
                if t == 1 then mergeTmS3 base (g.2.2.2.2.2 (s0.1, sc.1, sn.1)) else base
            ({ srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
               srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
               isCutStep := false, isCapStep := false, capBAdd := 0,
               earCarryG := if t == 1 then s0.1 else 0,
               tableTerms := (tms.map fun tm => ⟨tm.1, tm.2.1, tm.2.2⟩).toArray } : DPTransEdge) ∈
              ((trFixedSkeletonDPCert dpCert).stepEdges.getD t #[]).toList))

private theorem mod_add_mod_cyc {K a b : Nat} : (a + b % K) % K = (a + b) % K :=
  Nat.add_mod_mod a b K

private theorem rotateWordLeft_perm (k : Nat) (w : List Nat) (hw : 0 < w.length) :
    (rotateWordLeft k w).Perm w := by
  have hLen : w.length = w.length := rfl
  set r := k % w.length
  set q := k / w.length
  have hqr : w.length * q + r = k := Nat.div_add_mod k w.length
  have hr : r < w.length := Nat.mod_lt k hw
  have hEq : rotateWordLeft k w = w.drop r ++ w.take r := by
    apply List.ext_getElem
      (by simp [rotateWordLeft_length, List.length_append, List.length_drop, List.length_take]; omega)
    intro t ht1 ht2
    have htW : t < w.length := by rwa [rotateWordLeft_length] at ht1
    have hG := rotateWordLeft_getD k w htW 0
    simp only [List.getD, List.getElem?_eq_getElem ht1, Option.getD_some] at hG
    rw [hG]
    simp only [List.getElem?_eq_getElem (Nat.mod_lt (k + t) hw), Option.getD_some]
    by_cases hc : t < w.length - r
    · rw [List.getElem_append_left (by simp [List.length_drop]; exact hc), List.getElem_drop]
      congr 1
      have hkt : k + t = (r + t) + q * w.length := by nlinarith
      rw [hkt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [List.getElem_append_right (by simp [List.length_drop]; omega), List.getElem_take]
      congr 1
      have hge : w.length - r ≤ t := Nat.le_of_not_lt hc
      have hkt : k + t = (t - (w.length - r)) + (q + 1) * w.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q]; omega
      rw [hkt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [List.length_drop]
  rw [hEq]
  have hP := List.perm_append_comm (l₁ := w.drop r) (l₂ := w.take r)
  rwa [List.take_append_drop] at hP

private theorem compileConstraintsS3_pos_size (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (sid : Nat) (constraints : List (NativeKernel.VoronoiK3.WordPred × Bool)) :
    (compileConstraintsS3 dom sk sid constraints).posLo.size = dom.K ∧
    (compileConstraintsS3 dom sk sid constraints).posHi.size = dom.K := by
  unfold compileConstraintsS3
  dsimp only
  split <;> simp

private theorem wordMatchesDPFilter_rot
    {dom : NativeKernel.VoronoiK3.DomainSpec} {sk : SkelS3} {skMeta : SkelMeta}
    {sid mode0 : Nat} {word : List Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hEar : sk.cSS = 1) (hMode45 : mode0 = 4 ∨ mode0 = 5)
    (hSkWF : checkSkelS3WF sk = true)
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (hH : sk.hShell = skMeta.hShell)
    (hEarM : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 dom sk sid ob.constraints).exclWords, w.length = dom.K) :
    let cs := compileConstraintsS3 dom sk sid ob.constraints
    let m := mkSkelMetaS3 sk mode0
    let K := dom.K
    let ring := Array.ofFn fun t : Fin K => (m.fu + t.val) % K
    let spec : DPFilterSpec := {
      K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
      c2Flag := false, e1Flag := false, psiMode := .off,
      posLo := Array.ofFn fun t : Fin K => cs.posLo.getD (ring.getD t.val 0) 0,
      posHi := Array.ofFn fun t : Fin K => cs.posHi.getD (ring.getD t.val 0) dom.gMax,
      isOrd := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3,
      earFu := [0], earFm := (List.range K).filter fun t => ring.getD t 0 == m.fm,
      reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
      reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
      exclWords := cs.exclWords.map fun w => (List.range K).map fun t => w.toArray.getD (ring.getD t 0) 0
    }
    WordMatchesDPFilter spec (rotateWordLeft m.fu word) none := by
  intro cs m K ring spec
  have hKPos : 0 < K := by omega
  obtain ⟨_, hWLen, hWSum, _, _, _, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = K := by simpa [ofNKDomainSpec] using hWLen
  have hWSumD : word.sum = dom.B := by simpa [ofNKDomainSpec] using hWSum
  obtain ⟨_, _, hGB, hPB, hz, h5, hnz, hg2, h00, h000, _, hExNe, _, _⟩ :=
    compileConstraintsS3_sound hwin hKPos hH hEarM
  have hPosSz := compileConstraintsS3_pos_size dom sk sid ob.constraints
  have hRingAt : ∀ t < K, ring.getD t 0 = (m.fu + t) % K := fun t ht => by
    simp [ring, Array.getD, ht]
  have hRotLen : (rotateWordLeft m.fu word).length = K := by
    rw [rotateWordLeft_length, hWLenD]
  have hRotGet : ∀ t < K, (rotateWordLeft m.fu word).getD t 0 = word.getD ((m.fu + t) % K) 0 := fun t ht => by
    have := rotateWordLeft_getD m.fu word (by rw [hWLenD]; exact ht) 0
    rwa [hWLenD] at this
  have hWordGet1 : ∀ p < K, word.getD p 1 = word.getD p 0 := fun p hp => by
    have hlt : p < word.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hlt]
  have hBi : ∀ p < K, ∃ t < K, (m.fu + t) % K = p := fun p hp => by
    refine ⟨(p + K - m.fu % K) % K, Nat.mod_lt _ hKPos, ?_⟩
    rw [mod_add_mod_cyc, ← Nat.mod_add_mod m.fu,
      show m.fu % K + (p + K - m.fu % K) = p + K by have := Nat.mod_lt m.fu hKPos; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have hRotSum : (rotateWordLeft m.fu word).sum = word.sum :=
    (rotateWordLeft_perm m.fu word (by omega)).sum_eq
  have hIsOrd : ∀ t < K, spec.isOrd.getD t false = (skMeta.hShell.getD ((m.fu + t) % K) 0 == 3) := fun t ht => by
    dsimp only [spec]; simp [Array.getD, ht, hH, ring]
  have hKNe : (K == 0) = false := beq_false_of_ne (by omega)
  have hStepMod : ∀ t k : Nat, (m.fu + (t + k) % K) % K = ((m.fu + t) % K + k) % K := fun t k => by
    rw [mod_add_mod_cyc, Nat.mod_add_mod, Nat.add_assoc]
  have _ := hSkWF; have _ := hEar; have _ := hMode45; have _ := hSkK
  refine ⟨hRotLen, fun t ht => ?_, ⟨rfl, hRotSum.trans hWSumD⟩, fun want hw => ?_, fun want hw => ?_,
    fun want hw => ?_, fun want hw => ?_, fun want hw => ?_, fun want hw => ?_, fun w hw => ?_⟩
  · dsimp only [DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec.k301PosAllowed]
    set p := (m.fu + t) % K
    have hp : p < K := Nat.mod_lt _ hKPos
    have hLo := (hGB p hp).1; have hHi := (hGB p hp).2
    have hPLo : spec.posLo.getD t cs.gLo = cs.posLo.getD p 0 := by
      have ht' : t < (Array.ofFn fun t : Fin K => cs.posLo.getD (ring.getD t.val 0) 0).size := by
        simpa using ht
      change (Array.ofFn fun t : Fin K => cs.posLo.getD (ring.getD t.val 0) 0).getD t cs.gLo = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some,
        Array.getElem_ofFn, hRingAt t ht]
    have hPHi : spec.posHi.getD t cs.gHi = cs.posHi.getD p 0 := by
      have ht' : t < (Array.ofFn fun t : Fin K => cs.posHi.getD (ring.getD t.val 0) dom.gMax).size := by
        simpa using ht
      have hp' : p < cs.posHi.size := by rw [hPosSz.2]; exact hp
      change (Array.ofFn fun t : Fin K => cs.posHi.getD (ring.getD t.val 0) dom.gMax).getD t cs.gHi = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some,
        Array.getElem_ofFn, hRingAt t ht]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp', Option.getD_some,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp', Option.getD_some]
    have hNotNPZ : ((rotateWordLeft m.fu word).getD t 0 == 0 && cs.reqNonportZ == some false &&
        spec.isOrd.getD t false) = false := by
      by_cases h : ((rotateWordLeft m.fu word).getD t 0 == 0 && cs.reqNonportZ == some false &&
          spec.isOrd.getD t false) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        have he := hnz false h.1.2
        simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD, List.any_eq_false, List.mem_range,
          Bool.and_eq_true, beq_iff_eq] at he
        have hBad := he p hp
        rw [hIsOrd t ht] at h; rw [hRotGet t ht] at h
        exact absurd ⟨beq_iff_eq.mp h.2, h.1.1⟩ hBad
      · exact Bool.eq_false_iff.mpr h
    rw [show spec.gLo = cs.gLo from rfl, show spec.gHi = cs.gHi from rfl,
        show spec.reqNonportZ = cs.reqNonportZ from rfl, hPLo, hPHi, hNotNPZ, hRotGet t ht]
    dsimp only [p] at hLo hHi hPB hp
    have hpLo := (hPB ((m.fu + t) % K) hp).1
    have hpHi := (hPB ((m.fu + t) % K) hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, and_true]
    exact ⟨⟨⟨hLo, hHi⟩, hpLo⟩, hpHi⟩
  · have he := hz want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, List.contains_eq_mem] at he
    constructor
    · rintro ⟨t, ht, h0⟩; rw [hRotGet t ht] at h0
      have hp : (m.fu + t) % K < word.length := by rw [hWLenD]; exact Nat.mod_lt _ hKPos
      have hmem : 0 ∈ word := by
        have : word.getD ((m.fu + t) % K) 0 ∈ word := by
          simp only [List.getD, List.getElem?_eq_getElem hp, Option.getD_some]; exact List.getElem_mem hp
        rwa [h0] at this
      simpa [hmem] using he.symm
    · intro hwt; subst hwt
      have hmem : 0 ∈ word := of_decide_eq_true he
      obtain ⟨p, hp, hEq⟩ := List.getElem_of_mem hmem
      obtain ⟨t, ht, hpt⟩ := hBi p (by omega)
      exact ⟨t, ht, by rw [hRotGet t ht, hpt]; simp [List.getD, List.getElem?_eq_getElem hp, hEq]⟩
  · have he := h5 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD] at he
    rw [← he]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, ht, ho, h1⟩
      rw [hIsOrd t ht] at ho; rw [hRotGet t ht] at h1
      exact ⟨(m.fu + t) % K, Nat.mod_lt _ hKPos, beq_iff_eq.mp ho, h1⟩
    · rintro ⟨p, hp, ho, h1⟩
      obtain ⟨t, ht, hpt⟩ := hBi p hp
      exact ⟨t, ht, by rw [hIsOrd t ht, hpt, ho]; rfl, by rw [hRotGet t ht, hpt]; exact h1⟩
  · have he := hnz want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD] at he
    rw [← he]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, ht, ho, h0⟩
      rw [hIsOrd t ht] at ho; rw [hRotGet t ht] at h0
      exact ⟨(m.fu + t) % K, Nat.mod_lt _ hKPos, beq_iff_eq.mp ho, h0⟩
    · rintro ⟨p, hp, ho, h0⟩
      obtain ⟨t, ht, hpt⟩ := hBi p hp
      exact ⟨t, ht, by rw [hIsOrd t ht, hpt, ho]; rfl, by rw [hRotGet t ht, hpt]; exact h0⟩
  · have he := hg2 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred] at he
    rw [← he]; simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h g hg; obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨t, ht, hpt⟩ := hBi p (by omega)
      have := h t ht; rw [hRotGet t ht, hpt] at this
      simpa [List.getD, List.getElem?_eq_getElem hp] using this
    · intro h t ht; rw [hRotGet t ht]
      have hp : (m.fu + t) % K < word.length := by rw [hWLenD]; exact Nat.mod_lt _ hKPos
      exact h _ (by simp only [List.getD, List.getElem?_eq_getElem hp, Option.getD_some]; exact List.getElem_mem hp)
  · have he := h00 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD, hKNe, Bool.false_eq_true, ↓reduceIte] at he
    have hEx : (∃ t < K, (rotateWordLeft m.fu word).getD t 0 = 0 ∧ spec.isOrd.getD t false = true ∧
        (rotateWordLeft m.fu word).getD ((t + 1) % K) 0 = 0 ∧ spec.isOrd.getD ((t + 1) % K) false = true) ↔
        ((List.range K).any fun p =>
          word.getD p 1 == 0 && word.getD ((p + 1) % K) 1 == 0 &&
          skMeta.hShell.getD p 0 == 3 && skMeta.hShell.getD ((p + 1) % K) 0 == 3) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨t, ht, h1, h2, h3, h4⟩
        refine ⟨(m.fu + t) % K, Nat.mod_lt _ hKPos, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [hWordGet1 _ (Nat.mod_lt _ hKPos), ← hRotGet t ht]; exact h1
        · rw [← hStepMod t 1, hWordGet1 _ (Nat.mod_lt _ hKPos), ← hRotGet _ (Nat.mod_lt _ hKPos)]; exact h3
        · rw [hIsOrd t ht] at h2; exact beq_iff_eq.mp h2
        · rw [← hStepMod t 1]; rw [hIsOrd _ (Nat.mod_lt _ hKPos)] at h4; exact beq_iff_eq.mp h4
      · rintro ⟨p, hp, ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩⟩
        obtain ⟨t, ht, hpt⟩ := hBi p hp
        refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
        · rw [hRotGet t ht, hpt, ← hWordGet1 p hp]; exact h1
        · rw [hIsOrd t ht, hpt, h2]; rfl
        · rw [hRotGet _ (Nat.mod_lt _ hKPos), hStepMod t 1, hpt, ← hWordGet1 _ (Nat.mod_lt _ hKPos)]; exact h3
        · rw [hIsOrd _ (Nat.mod_lt _ hKPos), hStepMod t 1, hpt, h4]; rfl
    rw [show spec.K = K from rfl, hEx, ← he]; cases (List.range K).any _ <;> simp
  · have he := h000 want hw; simp only [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, hWLenD, hKNe, Bool.false_eq_true, ↓reduceIte] at he
    have hEx : (∃ t < K, (rotateWordLeft m.fu word).getD t 0 = 0 ∧ spec.isOrd.getD t false = true ∧
        (rotateWordLeft m.fu word).getD ((t + 1) % K) 0 = 0 ∧ spec.isOrd.getD ((t + 1) % K) false = true ∧
        (rotateWordLeft m.fu word).getD ((t + 2) % K) 0 = 0 ∧ spec.isOrd.getD ((t + 2) % K) false = true) ↔
        ((List.range K).any fun p =>
          word.getD p 1 == 0 && word.getD ((p + 1) % K) 1 == 0 && word.getD ((p + 2) % K) 1 == 0 &&
          skMeta.hShell.getD p 0 == 3 && skMeta.hShell.getD ((p + 1) % K) 0 == 3 &&
          skMeta.hShell.getD ((p + 2) % K) 0 == 3) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨t, ht, h1, h2, h3, h4, h5', h6⟩
        refine ⟨(m.fu + t) % K, Nat.mod_lt _ hKPos, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [hWordGet1 _ (Nat.mod_lt _ hKPos), ← hRotGet t ht]; exact h1
        · rw [← hStepMod t 1, hWordGet1 _ (Nat.mod_lt _ hKPos), ← hRotGet _ (Nat.mod_lt _ hKPos)]; exact h3
        · rw [← hStepMod t 2, hWordGet1 _ (Nat.mod_lt _ hKPos), ← hRotGet _ (Nat.mod_lt _ hKPos)]; exact h5'
        · rw [hIsOrd t ht] at h2; exact beq_iff_eq.mp h2
        · rw [← hStepMod t 1]; rw [hIsOrd _ (Nat.mod_lt _ hKPos)] at h4; exact beq_iff_eq.mp h4
        · rw [← hStepMod t 2]; rw [hIsOrd _ (Nat.mod_lt _ hKPos)] at h6; exact beq_iff_eq.mp h6
      · rintro ⟨p, hp, ⟨⟨⟨⟨⟨h1, h3⟩, h5'⟩, h2⟩, h4⟩, h6⟩⟩
        obtain ⟨t, ht, hpt⟩ := hBi p hp
        refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hRotGet t ht, hpt, ← hWordGet1 p hp]; exact h1
        · rw [hIsOrd t ht, hpt, h2]; rfl
        · rw [hRotGet _ (Nat.mod_lt _ hKPos), hStepMod t 1, hpt, ← hWordGet1 _ (Nat.mod_lt _ hKPos)]; exact h3
        · rw [hIsOrd _ (Nat.mod_lt _ hKPos), hStepMod t 1, hpt, h4]; rfl
        · rw [hRotGet _ (Nat.mod_lt _ hKPos), hStepMod t 2, hpt, ← hWordGet1 _ (Nat.mod_lt _ hKPos)]; exact h5'
        · rw [hIsOrd _ (Nat.mod_lt _ hKPos), hStepMod t 2, hpt, h6]; rfl
    rw [show spec.K = K from rfl, hEx, ← he]; cases (List.range K).any _ <;> simp
  · rintro ⟨_, htake⟩
    obtain ⟨we, hweMem, rfl⟩ := List.mem_map.mp hw
    have hweLen := hExclLen we hweMem
    have hEqW : we = word := by
      apply List.ext_getElem (by omega)
      intro p hp1 hp2
      obtain ⟨t, ht, hpt⟩ := hBi p (by omega)
      have hAt := congrArg (fun l : List Nat => l.getD t 0) htake
      have hL : (((List.range K).map fun t' => we.toArray.getD (ring.getD t' 0) 0).take K).getD t 0 =
          we.getD p 0 := by
        rw [List.take_of_length_le (by simp)]
        simp only [List.getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some,
          hRingAt t ht, hpt]
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hp1, Option.getD_some]
      rw [hL, hRotGet t ht, hpt] at hAt
      have hW : word.getD p 0 = word[p]'hp2 := by simp only [List.getD, List.getElem?_eq_getElem hp2, Option.getD_some]
      have hE : we.getD p 0 = we[p]'hp1 := by simp only [List.getD, List.getElem?_eq_getElem hp1, Option.getD_some]
      exact hE.symm.trans (hAt.trans hW)
    exact hExNe we hweMem hEqW

set_option maxHeartbeats 600000 in
/-- Unlossy soundness of `checkOneLeafSidS3Fixed` on Engine-3 (`sk.cSS = 1`) leaves. -/
theorem checkOneLeafSidS3Fixed_bound_sound (hK2 : VoronoiK2OnlineUbSound)
    {bun : DPBundleS3} (hNum : bun.uNum = 218039432) (hDenU : bun.uDen = 1000000000)
    (hDenPos : 0 < bun.den)
    {dom : NativeKernel.VoronoiK3.DomainSpec} (hK3 : 3 ≤ dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    {sk : SkelS3} (hEar : sk.cSS = 1) (hSkK : sk.K = dom.K) (hSkWF : checkSkelS3WF sk = true)
    {skMeta : SkelMeta} {sid : Nat} {ob : NativeKernel.VoronoiK3.LeafObligation}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hResNE : resolved ≠ [])
    (hDenR : ∀ r ∈ resolved, r.1.den = bun.den)
    (hAllModes : ∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4)
    (hMode45 : (resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨
      (resolved.head?.map (·.1.modeId)).getD 4 = 5)
    {memo0 memo1 : K2Memo} {tolOrd tolCut : Int}
    (hm0 : NKK2MemoSound bun.uNum bun.uDen memo0)
    (hChk : checkOneLeafSidS3Fixed bun dom sk sid ob resolved memo0 tolOrd tolCut = some (true, memo1))
    (hH : sk.hShell = skMeta.hShell)
    (hEarM : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 dom sk sid ob.constraints).exclWords, w.length = dom.K)
    {word : List Nat}
    (hwin : wordInObligation (ofNKDomainSpec dom) skMeta sid word (ofNKLeafObligation ob) = true) :
    NKK2MemoSound bun.uNum bun.uDen memo1 ∧
    Schema3Engine3BoundOutcome bun dom sk sid word resolved := by
  have hKPos : 0 < dom.K := by omega
  obtain ⟨hNotContra, _, _, hPB, _, _, _, _, _, _, _, _, _, _⟩ :=
    compileConstraintsS3_sound hwin hKPos hH hEarM
  set mode0 := (resolved.head?.map (·.1.modeId)).getD 4
  have hNe6 : (mode0 == 6) = false := by rcases hMode45 with h | h <;> simp [mode0, h]
  have hIsZ : (mode0 != 6) = true := by rcases hMode45 with h | h <;> simp [mode0, h]
  unfold checkOneLeafSidS3Fixed at hChk
  have hIsEarT : (sk.cSS == 1) = true := beq_iff_eq.mpr hEar
  simp only [hNotContra, hIsEarT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ((resolved.head?.map (·.1.modeId)).getD 4 == 6) = false from hNe6, Bool.false_and,
    show ((resolved.head?.map (·.1.modeId)).getD 4 != 6) = true from hIsZ,
    Bind.bind, Option.bind] at hChk
  set cs := compileConstraintsS3 dom sk sid ob.constraints
  let buildStep := fun ((gs, pl) : List (Nat × TermSpecS3 × List (Nat × Nat) × Array (Array (Option TermSpecS3)) ×
        Array (K2Map (Array Int) TermSpecS3) × (Nat × Nat × Nat → TermSpecS3)) × K2PoolS3)
      (r : BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff × NativeKernel.VoronoiK3.MotherPriceTable) =>
    let st0 : TBS3 := { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
                        coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl }
    let (fv, sts, nw, tw, ec, stEnd) := buildDPGraphS3 sk dom.gMax true st0
    (gs ++ [(r.1.modeId, fv, sts, nw, tw, ec)], stEnd.pool)
  have hFoldSpec := buildStepS3_foldl_wf_extends bun.den dom.gMax sk true resolved hDenR
    [] (K2PoolS3.empty bun.den) (k2PoolS3_empty_wf bun.den) hGMaxB
  set buildRes := resolved.foldl buildStep ([], K2PoolS3.empty bun.den)
  cases hPool : evalPoolOnlineS3 buildRes.2 bun.uNum bun.uDen memo0 tolOrd tolCut with
  | none => rw [hPool] at hChk; cases hChk
  | some pRes =>
    rcases pRes with ⟨faceB, bndB, memoOut⟩
    rw [hPool] at hChk; dsimp only at hChk
    obtain ⟨hm1, hFB, hBB, hFC, hBC⟩ := evalPoolOnlineS3_sound hK2 hNum hDenU hm0 hPool
    have hFC' : ∀ (i : Nat) (hi : i < buildRes.2.fList.size),
        K2FaceCert (ofNKFaceSpec (NativeKernel.VoronoiK2.faceSpecOfKey (buildRes.2.fList[i]'hi))) (faceB.getD i 0) := hFC
    have hBC' : ∀ (j : Nat) (hj : j < buildRes.2.bList.size),
        K2BoundaryCert (ofNKBoundarySpec (NativeKernel.VoronoiK2.bndSpecOfIntKey 218039432 1000000000 (buildRes.2.bList[j]'hj)))
          (bndB.getD j 0) := by simpa only [hNum, hDenU] using hBC
    cases hwiCase : cs.wordIn with
    | some _ => simp only [hwiCase] at hChk; cases hChk
    | none =>
      simp only [hwiCase] at hChk
      by_cases hCap : NativeKernel.VoronoiK3.checkExclCaps cs.exclWords ob.k5ExclWords = true
      · simp only [hCap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        have ⟨hAllOk', hMEq⟩ := Prod.mk.inj (Option.some.inj hChk)
        subst hMEq
        refine ⟨hm1, ?_⟩
        obtain ⟨_, hWLen, hWSum, _, _, _, _, _⟩ := wordInObligation_props hwin
        have hWLenD : word.length = dom.K := by simpa [ofNKDomainSpec] using hWLen
        have hWSumD : word.sum = dom.B := by simpa [ofNKDomainSpec] using hWSum
        have hRPos : 0 < resolved.length := List.length_pos_iff.mpr hResNE
        have hGLen : buildRes.1.length = resolved.length := by simpa using hFoldSpec.2.2.2.1
        obtain ⟨pl0, _, hWf0, _, _, _, hG0⟩ := hFoldSpec.2.2.1 0 hRPos
        have hHead0 : buildRes.1.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            buildRes.1.getD 0 (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) := by
          cases buildRes.1 <;> rfl
        have hSp0 := buildDPGraphS3_spec (tb := (resolved[0]'hRPos).1) (sk := sk) (gMax := dom.gMax) (isZMode := true)
          (st0 := { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false,
                    tb := (resolved[0]'hRPos).1, coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 })
          ⟨rfl, rfl, rfl, (hDenR _ (List.getElem_mem hRPos)).symm, hWf0⟩ hGMaxB
        have hMd0 : (resolved[0]'hRPos).1.modeId = mode0 := hAllModes _ (List.getElem_mem hRPos)
        have hG0' : buildRes.1.getD 0 (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            ((resolved[0]'hRPos).1.modeId,
             (buildDPGraphS3 sk dom.gMax true
               { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false,
                 tb := (resolved[0]'hRPos).1, coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).1,
             (buildDPGraphS3 sk dom.gMax true
               { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false,
                 tb := (resolved[0]'hRPos).1, coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.1,
             (buildDPGraphS3 sk dom.gMax true
               { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false,
                 tb := (resolved[0]'hRPos).1, coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.1,
             (buildDPGraphS3 sk dom.gMax true
               { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false,
                 tb := (resolved[0]'hRPos).1, coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.2.1,
             (buildDPGraphS3 sk dom.gMax true
               { modeId := (resolved[0]'hRPos).1.modeId, den := bun.den, collectOnly := false,
                 tb := (resolved[0]'hRPos).1, coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := pl0 }).2.2.2.2.1) := by
          simpa only [List.length_nil, Nat.zero_add] using hG0
        have hG0D : buildRes.1.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
            buildRes.1.getD 0 (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) := by
          cases hBR : buildRes.1 with
          | nil =>
            have h0 : 0 < buildRes.1.length := hGLen.symm ▸ hRPos
            rw [hBR] at h0; cases h0
          | cons _ _ => rfl
        set states := statesForModeS3 true mode0 dom.gMax
        have hStsEq : (buildRes.1.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).2.2.1 = states := by
          rw [hG0D, hG0']; dsimp only; rw [hSp0.1, hMd0]
        have hModeEq : (buildRes.1.headD (4, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0))).1 = mode0 := by
          rw [hG0D, hG0']; dsimp only; exact hMd0
        have hStsND : states.Nodup := statesForModeS3_nodup true mode0 dom.gMax
        set m := mkSkelMetaS3 sk mode0
        set K := dom.K
        set ring : Array Nat := Array.ofFn fun t : Fin K => (m.fu + t.val) % K
        have hEarFmEq : ((List.range K).filter fun t => ring.getD t 0 == m.fm) = [1] := by
          have hWF' := hSkWF; unfold checkSkelS3WF at hWF'
          simp only [Bool.and_eq_true, show (sk.cSS == 0) = false from by simp [hEar],
            Bool.false_eq_true, ↓reduceIte] at hWF'
          have hEarOk := hWF'.1.1.1.1.1.2
          cases hEL : sk.ears.toList with
          | nil => rw [hEL] at hEarOk; cases hEarOk
          | cons hd tl =>
            cases tl with
            | cons _ _ => rw [hEL] at hEarOk; cases hEarOk
            | nil =>
              rcases hd with ⟨rep, fm⟩; rw [hEL] at hEarOk; dsimp only at hEarOk
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
              have h0 : sk.ears[0]? = some (rep, fm) := by
                have hL : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
                exact Array.getElem?_toList.symm.trans hL
              have hFuFm : m.fm = (m.fu + 1) % K := by
                have hIsE : (mode0 == 4 || mode0 == 5) = true := by rcases hMode45 with h | h <;> simp [h]
                dsimp only [m]; unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte, h0]
                rcases hEarOk with ⟨⟨_, _⟩, hFmEq, _⟩
                rw [← hSkK]; exact hFmEq.1.1.1
              have hRingAt' : ∀ t < K, ring.getD t 0 = (m.fu + t) % K := fun t ht => by
                simp [ring, Array.getD, ht]
              have hFiltSub : ∀ t ∈ (List.range K).filter (fun t => ring.getD t 0 == m.fm), t = 1 := fun t ht => by
                have ⟨htR, htEq⟩ := List.mem_filter.mp ht
                have htK : t < K := List.mem_range.mp htR
                rw [hRingAt' t htK, beq_iff_eq, hFuFm] at htEq
                have h1 : (m.fu % K + t) % K = (m.fu % K + 1) % K := by
                  rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact htEq
                have hpm : m.fu % K < K := Nat.mod_lt _ hKPos
                have hd (z : Nat) (hz : z < K) :
                    (m.fu % K + z) % K = if m.fu % K + z < K then m.fu % K + z else m.fu % K + z - K := by
                  by_cases c : m.fu % K + z < K
                  · simp only [c, ↓reduceIte]; exact Nat.mod_eq_of_lt c
                  · simp only [c, ↓reduceIte]
                    conv_lhs => rw [show m.fu % K + z = (m.fu % K + z - K) + K by omega]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.fu % K + z - K < K)]
                rw [hd t htK, hd 1 (by omega)] at h1; split_ifs at h1 <;> omega
              have h1Mem : 1 ∈ (List.range K).filter (fun t => ring.getD t 0 == m.fm) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by
                  rw [hRingAt' 1 (by omega), beq_iff_eq, hFuFm]⟩
              have hND := (List.nodup_range (n := K)).filter (fun t => ring.getD t 0 == m.fm)
              cases hFL : (List.range K).filter (fun t => ring.getD t 0 == m.fm) with
              | nil => rw [hFL] at h1Mem; cases h1Mem
              | cons a rest =>
                have ha : a = 1 := hFiltSub a (hFL ▸ List.mem_cons_self)
                subst ha
                cases rest with
                | nil => rfl
                | cons b _ =>
                  have hb : b = 1 := hFiltSub b (hFL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  rw [hFL] at hND; exact absurd (hb ▸ List.mem_cons_self) (List.nodup_cons.mp hND).1
        have hFilt := wordMatchesDPFilter_rot hK3 hSkK hEar hMode45 hSkWF hwin hH hEarM hExclLen
        have hPosSz := compileConstraintsS3_pos_size dom sk sid ob.constraints
        have hPosLoSz : cs.posLo.size = K := hPosSz.1
        have hPosHiSz : cs.posHi.size = K := hPosSz.2
        have hEdgeMemFold : ∀ (t : Nat) (_ht : t < K) (g0 : Nat),
            let pCur := ring.getD t 0
            let pNxt := ring.getD ((t + 1) % K) 0
            ∀ sc ∈ states, ∀ sn ∈ nextStatesS3 true mode0 dom.gMax sc,
            !(pCur == m.fm && sc.1 == 0) = true → !(pNxt == m.fm && sn.1 == 0) = true →
            let stIdx := fun s => (states.findIdx? (· == s)).getD 0
            let tms := buildRes.1.map fun g =>
              let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find?
                #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
              if t == K - 1 then eTm
              else
                let nTm := ((g.2.2.2.1.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
                let base := mergeTmS3 eTm nTm
                if t == 1 then mergeTmS3 base (g.2.2.2.2.2 (g0, sc.1, sn.1)) else base
            ({ srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
               srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
               isCutStep := false, isCapStep := false, capBAdd := 0,
               earCarryG := if t == 1 then g0 else 0,
               tableTerms := mergeTableTermsArr tms } : NativeKernel.VoronoiK3.DPTransEdge) ∈
              (states.foldl (fun acc sc' =>
                if pCur == m.fm && sc'.1 == 0 then acc
                else
                  (nextStatesS3 true mode0 dom.gMax sc').foldl (fun a2 sn' =>
                    if pNxt == m.fm && sn'.1 == 0 then a2
                    else
                      let key : Array Int := #[Int.ofNat sc'.1, Int.ofNat sc'.2, Int.ofNat sn'.1, Int.ofNat sn'.2]
                      let tms' := buildRes.1.map fun g =>
                        let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                        if t == K - 1 then eTm
                        else
                          let nTm := ((g.2.2.2.1.getD pNxt #[]).getD sn'.1 none).getD (#[], #[], 0)
                          let base := mergeTmS3 eTm nTm
                          if t == 1 then mergeTmS3 base (g.2.2.2.2.2 (g0, sc'.1, sn'.1)) else base
                      { srcLocal := stIdx sc', dstLocal := stIdx sn', gCur := sc'.1, gNext := sn'.1,
                        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                        isCutStep := false, isCapStep := false, capBAdd := 0,
                        earCarryG := if t == 1 then g0 else 0,
                        tableTerms := mergeTableTermsArr tms' } :: a2) acc) []) := by
          intro t _ g0 pCur pNxt sc hsc sn hsn hOkC hOkN
          have hCF : (pCur == m.fm && sc.1 == 0) = false := by
            rcases Bool.eq_false_or_eq_true (pCur == m.fm && sc.1 == 0) with h | h
            · rw [h] at hOkC; cases hOkC
            · exact h
          have hNF : (pNxt == m.fm && sn.1 == 0) = false := by
            rcases Bool.eq_false_or_eq_true (pNxt == m.fm && sn.1 == 0) with h | h
            · rw [h] at hOkN; cases hOkN
            · exact h
          let mkEd (a b : Nat × Nat) : NativeKernel.VoronoiK3.DPTransEdge :=
            let key : Array Int := #[Int.ofNat a.1, Int.ofNat a.2, Int.ofNat b.1, Int.ofNat b.2]
            let tms' := buildRes.1.map fun g =>
              let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find? key).getD (#[], #[], 0)
              if t == K - 1 then eTm
              else
                let nTm := ((g.2.2.2.1.getD pNxt #[]).getD b.1 none).getD (#[], #[], 0)
                let base := mergeTmS3 eTm nTm
                if t == 1 then mergeTmS3 base (g.2.2.2.2.2 (g0, a.1, b.1)) else base
            { srcLocal := (states.findIdx? (· == a)).getD 0, dstLocal := (states.findIdx? (· == b)).getD 0,
              gCur := a.1, gNext := b.1,
              srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
              isCutStep := false, isCapStep := false, capBAdd := 0,
              earCarryG := if t == 1 then g0 else 0,
              tableTerms := mergeTableTermsArr tms' }
          have hInMono : ∀ (L : List (Nat × Nat)) (a0 : List NativeKernel.VoronoiK3.DPTransEdge) x,
              x ∈ a0 → x ∈ L.foldl (fun acc b => if pNxt == m.fm && b.1 == 0 then acc else mkEd sc b :: acc) a0 := by
            intro L; induction L with
            | nil => intro _ _ hx; exact hx
            | cons b _ ihL =>
              intro a0 x hx; simp only [List.foldl_cons]; split_ifs
              · exact ihL _ _ hx
              · exact ihL _ _ (List.mem_cons_of_mem _ hx)
          have hOutMono : ∀ (L : List (Nat × Nat)) (a0 : List NativeKernel.VoronoiK3.DPTransEdge) x,
              x ∈ a0 → x ∈ L.foldl (fun acc a => if pCur == m.fm && a.1 == 0 then acc else
                (nextStatesS3 true mode0 dom.gMax a).foldl (fun a2 b => if pNxt == m.fm && b.1 == 0 then a2 else mkEd a b :: a2) acc) a0 := by
            intro L; induction L with
            | nil => intro _ _ hx; exact hx
            | cons a _ ihL =>
              intro a0 x hx; simp only [List.foldl_cons]; split_ifs
              · exact ihL _ _ hx
              · apply ihL
                have hI : ∀ (M : List (Nat × Nat)) acc, x ∈ acc →
                    x ∈ M.foldl (fun a2 b => if pNxt == m.fm && b.1 == 0 then a2 else mkEd a b :: a2) acc := by
                  intro M; induction M with
                  | nil => intro _ h; exact h
                  | cons _ _ ihM => intro acc h; simp only [List.foldl_cons]; split_ifs; exact ihM _ h; exact ihM _ (List.mem_cons_of_mem _ h)
                exact hI _ _ hx
          have hInHit : ∀ (L : List (Nat × Nat)) a0, sn ∈ L →
              mkEd sc sn ∈ L.foldl (fun acc b => if pNxt == m.fm && b.1 == 0 then acc else mkEd sc b :: acc) a0 := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons b _ ihL =>
              intro a0 h; simp only [List.foldl_cons]
              rcases List.mem_cons.mp h with rfl | hr
              · simp only [hNF, Bool.false_eq_true, ↓reduceIte]; exact hInMono _ _ _ List.mem_cons_self
              · by_cases hc : (pNxt == m.fm && b.1 == 0) = true
                · simp only [hc, ↓reduceIte]; exact ihL _ hr
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ihL _ hr
          have hOutHit : ∀ (L : List (Nat × Nat)) a0, sc ∈ L →
              mkEd sc sn ∈ L.foldl (fun acc a => if pCur == m.fm && a.1 == 0 then acc else
                (nextStatesS3 true mode0 dom.gMax a).foldl (fun a2 b => if pNxt == m.fm && b.1 == 0 then a2 else mkEd a b :: a2) acc) a0 := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons a _ ihL =>
              intro a0 h; simp only [List.foldl_cons]
              rcases List.mem_cons.mp h with rfl | hr
              · simp only [hCF, Bool.false_eq_true, ↓reduceIte]; exact hOutMono _ _ _ (hInHit _ _ hsn)
              · by_cases hc : (pCur == m.fm && a.1 == 0) = true
                · simp only [hc, ↓reduceIte]; exact ihL _ hr
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ihL _ hr
          exact hOutHit states [] hsc
        have hGraphAt : ∀ (k : Nat) (hk : k < resolved.length),
            let r := resolved[k]'hk
            ∃ plIn, K2PoolS3WF plIn ∧
              let res := buildDPGraphS3 sk dom.gMax true
                { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
                  coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
              K2PoolS3Extends res.2.2.2.2.2.pool buildRes.2 ∧
              buildRes.1.getD k (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) =
                (r.1.modeId, res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1) := by
          intro k hk
          obtain ⟨plIn, _pO, hWfIn, _, hExtFin, hPlOut, hGAt⟩ := hFoldSpec.2.2.1 k hk
          exact ⟨plIn, hWfIn, by rw [hPlOut]; exact hExtFin, by rw [List.length_nil, Nat.zero_add] at hGAt; exact hGAt⟩
        clear hSp0 hG0 hG0' hG0D hFoldSpec hPool
        refine .ofEngine3DP hNum hDenU hDenPos hEar mode0 rfl hMode45 hAllModes hDenR
          faceB bndB buildRes.2 hFB hBB hFC' hBC' buildRes.1 hGLen hGraphAt
          (fun s0 hs0 hs0Fst => by
            set execWord := rotateWordLeft m.fu word
            obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hs0
            have hidxA : idx < states.toArray.size := by rw [List.size_toArray]; exact hidxLt
            have hSC : states.toArray.getD idx (0, 0) = s0 := by
              rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hidxLt, Option.getD_some]
              exact hidxEq
            have hIdxEq : (states.findIdx? (· == s0)).getD 0 = idx := by
              have hFind : states.findIdx? (· == s0) = some idx := by
                rw [List.findIdx?_eq_some_iff_getElem]
                refine ⟨hidxLt, by rw [beq_iff_eq]; exact hidxEq, fun j hj => ?_⟩
                have hjLt : j < states.length := lt_trans hj hidxLt
                have hne : states[j]'hjLt ≠ s0 := fun heq => by
                  have hFin := (List.nodup_iff_injective_getElem.mp hStsND)
                    (a₁ := ⟨j, hjLt⟩) (a₂ := ⟨idx, hidxLt⟩) (heq.trans hidxEq.symm)
                  have : j = idx := congrArg Fin.val hFin; omega
                simp [hne]
              simp [hFind]
            have hElemLeSum : word.getD (m.fu % K) 0 ≤ dom.B := by
              have hlt : m.fu % K < word.length := by rw [hWLenD]; exact Nat.mod_lt _ hKPos
              have hleS : ∀ (x : Nat) (L : List Nat), x ∈ L → x ≤ L.sum := by
                intro x L; induction L with
                | nil => intro h; cases h
                | cons _ _ ih => intro h; rcases List.mem_cons.mp h with rfl | hr; simp; have := ih hr; simp only [List.sum_cons]; omega
              exact (hleS _ word (by simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)).trans hWSumD.le
            have hFuEq : ring.getD 0 0 = m.fu % K := by simp [ring, Array.getD, hKPos]
            have hExec0 : execWord.getD 0 0 = word.getD (m.fu % K) 0 := by
              have := rotateWordLeft_getD m.fu word (by rw [hWLenD]; exact hKPos) 0
              simpa [execWord, hWLenD] using this
            have hLo0 : cs.posLo.getD (ring.getD 0 0) 0 ≤ s0.1 := by
              rw [hs0Fst, hExec0, hFuEq]; exact (hPB (m.fu % K) (Nat.mod_lt _ hKPos)).1
            have hHi0 : s0.1 ≤ cs.posHi.getD (ring.getD 0 0) dom.gMax := by
              rw [hs0Fst, hExec0, hFuEq, show cs.posHi.getD (m.fu % K) dom.gMax = cs.posHi.getD (m.fu % K) 0 by
                simp [Array.getD, hPosHiSz, Nat.mod_lt _ hKPos]]
              exact (hPB (m.fu % K) (Nat.mod_lt _ hKPos)).2
            have hB0 : s0.1 ≤ dom.B := by rw [hs0Fst, hExec0]; exact hElemLeSum
            let posLoRot := Array.ofFn fun t : Fin K => cs.posLo.getD (ring.getD t.val 0) 0
            let posHiRot := Array.ofFn fun t : Fin K => cs.posHi.getD (ring.getD t.val 0) dom.gMax
            let isOrdRot := Array.ofFn fun t : Fin K => sk.hShell.getD (ring.getD t.val 0) 0 == 3
            let exclRot := cs.exclWords.map fun w => (List.range K).map fun t => w.toArray.getD (ring.getD t 0) 0
            let sArr : Array (Nat × Nat) := (List.range states.toArray.size).foldl (fun (acc : Array (Nat × Nat)) i =>
              let sc := states.toArray.getD i (0, 0)
              if posLoRot.getD 0 0 ≤ sc.1 && sc.1 ≤ posHiRot.getD 0 dom.gMax && sc.1 ≤ dom.B then
                acc.push (i, sc.1)
              else acc) #[]
            have hStartMemF : ∀ (L : List Nat) (acc : Array (Nat × Nat)),
                idx ∈ L → (idx, s0.1) ∈ (L.foldl (fun a k =>
                  let sc := states.toArray.getD k (0, 0)
                  if posLoRot.getD 0 0 ≤ sc.1 && sc.1 ≤ posHiRot.getD 0 dom.gMax && sc.1 ≤ dom.B then
                    a.push (k, sc.1)
                  else a) acc).toList := by
              intro L; induction L with
              | nil => intro _ hm; cases hm
              | cons k rest ih =>
                intro acc hm
                have hmono : ∀ (M : List Nat) (a0 : Array (Nat × Nat)) p, p ∈ a0.toList →
                    p ∈ (M.foldl (fun a k =>
                      let sc := states.toArray.getD k (0, 0)
                      if posLoRot.getD 0 0 ≤ sc.1 && sc.1 ≤ posHiRot.getD 0 dom.gMax && sc.1 ≤ dom.B then
                        a.push (k, sc.1)
                      else a) a0).toList := by
                  intro M; induction M with
                  | nil => intro _ _ hp; exact hp
                  | cons k' _ ihM =>
                    intro a0 p hp; simp only [List.foldl_cons]
                    by_cases hc' : (posLoRot.getD 0 0 ≤ (states.toArray.getD k' (0, 0)).1 &&
                        (states.toArray.getD k' (0, 0)).1 ≤ posHiRot.getD 0 dom.gMax &&
                        (states.toArray.getD k' (0, 0)).1 ≤ dom.B) = true
                    · simp only [hc', ↓reduceIte]; exact ihM _ _ (by rw [Array.toList_push]; exact List.mem_append_left _ hp)
                    · simp only [hc', Bool.false_eq_true, ↓reduceIte]; exact ihM _ _ hp
                simp only [List.foldl_cons]
                rcases List.mem_cons.mp hm with rfl | hrest
                · have hPLo0 : posLoRot.getD 0 0 = cs.posLo.getD (ring.getD 0 0) 0 := by
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by change 0 < (Array.ofFn _).size; rw [Array.size_ofFn]; exact hKPos),
                      Option.getD_some]; simp only [posLoRot, Array.getElem_ofFn]
                  have hPHi0 : posHiRot.getD 0 dom.gMax = cs.posHi.getD (ring.getD 0 0) dom.gMax := by
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by change 0 < (Array.ofFn _).size; rw [Array.size_ofFn]; exact hKPos),
                      Option.getD_some]; simp only [posHiRot, Array.getElem_ofFn]
                  have hc : (posLoRot.getD 0 0 ≤ s0.1 && s0.1 ≤ posHiRot.getD 0 dom.gMax && s0.1 ≤ dom.B) = true := by
                    rw [hPLo0, hPHi0]
                    simp only [decide_eq_true hLo0, decide_eq_true hHi0, decide_eq_true hB0, Bool.and_self]
                  simp only [hSC, hc, ↓reduceIte]
                  exact hmono rest _ _ (by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton_self _))
                · exact ih _ hrest
            have hFindS := hStartMemF (List.range states.toArray.size) #[] (List.mem_range.mpr hidxA)
            obtain ⟨pk, hpk, hEqpk⟩ := List.getElem_of_mem hFindS
            rw [Array.length_toList] at hpk; rw [Array.getElem_toList] at hEqpk
            simp only [hStsEq, hModeEq] at hAllOk'
            have hChkAt := (Array.all_eq_true.mp hAllOk') pk hpk
            have hEqpk' : sArr[pk]'hpk = (idx, s0.1) := hEqpk
            let g0 := (sArr[pk]'hpk).2
            have hG0Eq : g0 = s0.1 := congrArg Prod.snd hEqpk'
            let dpCert0 : NativeKernel.VoronoiK3.FixedSkeletonDPCert := {
              schemaMode := .k3Engine3 (match dom.regime with | .all => .all | .bh => .bh | .z => .z) dom.d
              nTarget := dom.nTarget, BFull := dom.B, K, d := dom.d, den := bun.den,
              kTables := resolved.length,
              filter := {
                K, B0 := dom.B, gLo := cs.gLo, gHi := cs.gHi, gMaxTip := dom.gMax,
                c2Flag := false, e1Flag := false, psiMode := .off,
                posLo := posLoRot, posHi := posHiRot, isOrd := isOrdRot,
                earFu := [0], earFm := (List.range K).filter fun t => ring.getD t 0 == m.fm,
                reqHasZero := cs.reqHasZero, reqDegS5 := cs.reqDegS5, reqNonportZ := cs.reqNonportZ,
                reqMaxG2 := cs.reqMaxG2, reqNoOrd00 := cs.reqNoOrd00, reqNoOrd000 := cs.reqNoOrd000,
                exclWords := exclRot }
              startStates := #[sArr[pk]'hpk]
              motherTables := (resolved.map (·.2.2.2)).toArray
              tableDiffs := (resolved.zipIdx.map fun (r, i) => (i, r.2.2.1)).toArray
              faceBounds := faceB, bndBounds := bndB
              fixedTerms := mergeTableTermsArr (buildRes.1.map fun (_, fv, _, nw, _, _) =>
                match (nw.getD ring[0]! #[]).getD g0 none with
                | some nt => mergeTmS3 fv nt
                | none => fv)
              stepEdges := (List.range K).toArray.map fun t =>
                let pCur := ring.getD t 0
                let pNxt := ring.getD ((t + 1) % K) 0
                (states.foldl (fun acc sc =>
                  if pCur == m.fm && sc.1 == 0 then acc
                  else
                    (nextStatesS3 true mode0 dom.gMax sc).foldl (fun a2 sn =>
                      if pNxt == m.fm && sn.1 == 0 then a2
                      else
                        let key : Array Int := #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]
                        let tms := buildRes.1.map fun (_, _, _, nw, tw, ec) =>
                          let eTm := ((tw.getD pCur (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                          if t == K - 1 then eTm
                          else
                            let nTm := ((nw.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
                            let base := mergeTmS3 eTm nTm
                            if t == 1 then mergeTmS3 base (ec (g0, sc.1, sn.1)) else base
                        let ed : NativeKernel.VoronoiK3.DPTransEdge := {
                          srcLocal := match states.findIdx? (· == sc) with | some k => k | none => 0,
                          dstLocal := match states.findIdx? (· == sn) with | some k => k | none => 0,
                          gCur := sc.1, gNext := sn.1,
                          srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                          isCutStep := false, isCapStep := false, capBAdd := 0,
                          earCarryG := if t == 1 then g0 else 0,
                          tableTerms := mergeTableTermsArr tms }
                        ed :: a2) acc) []).toArray }
            have hRing0 : ring[0]! = m.fu % K := by
              have hSz : 0 < ring.size := by show 0 < (Array.ofFn _).size; rw [Array.size_ofFn]; exact hKPos
              rw [getElem!_pos ring 0 hSz]; simp only [ring, Array.getElem_ofFn, Nat.add_zero]
            have hFuLt : m.fu < K := by
              have hWF' := hSkWF; unfold checkSkelS3WF at hWF'
              simp only [Bool.and_eq_true, show (sk.cSS == 0) = false from by simp [hEar],
                Bool.false_eq_true, ↓reduceIte] at hWF'
              have hEarOk := hWF'.1.1.1.1.1.2
              cases hEL : sk.ears.toList with
              | nil => rw [hEL] at hEarOk; cases hEarOk
              | cons hd tl =>
                cases tl with
                | cons _ _ => rw [hEL] at hEarOk; cases hEarOk
                | nil =>
                  rcases hd with ⟨rep, fm⟩; rw [hEL] at hEarOk; dsimp only at hEarOk
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
                  have hIsE : (mode0 == 4 || mode0 == 5) = true := by rcases hMode45 with h | h <;> simp [h]
                  dsimp only [m]; unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte]
                  have h0 : sk.ears[0]? = some (rep, fm) := by
                    have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
                    simpa [Array.getElem?_toList] using this
                  rw [h0]; dsimp only
                  rcases hEarOk with ⟨⟨_, hRL⟩, ⟨⟨⟨_, _⟩, hI2f⟩, _⟩, _⟩
                  have hHdrI2f : sk.i2f.size = sk.Kp := by
                    have hH' := hWF'.1.1.1.1.1.1
                    exact beq_iff_eq.mp hH'.1.1.1.1.1.1.1.1.2
                  have hRepLt : rep < sk.i2f.size := hHdrI2f.symm ▸ hRL
                  have hMem : sk.i2f.getD rep 0 ∈ (List.range sk.K).filter (· != fm) := by
                    rw [← hI2f, show sk.i2f.getD rep 0 = sk.i2f[rep]'hRepLt by simp [Array.getD, hRepLt]]
                    exact List.getElem_mem _
                  rw [hSkK] at hMem
                  exact List.mem_range.mp (List.mem_filter.mp hMem).1
            have hRing0' : ring[0]! = m.fu := by rw [hRing0, Nat.mod_eq_of_lt hFuLt]
            refine ⟨dpCert0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hEarFmEq,
              nk_checkFixedSkeletonDPBucketed_sound hChkAt,
              by exact hFilt,
              by rw [show (trFixedSkeletonDPCert dpCert0).startStates.toList = [sArr[pk]'hpk] from rfl, hEqpk', hIdxEq]
                 exact List.mem_singleton_self _,
              fun k hk => by
                have hkG : k < buildRes.1.length := hGLen.symm ▸ hk
                simp only [dpCert0, trFixedSkeletonDPCert, mergeTableTermsArr, hG0Eq, hRing0',
                  Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
                  Array.getElem?_map, List.getElem?_toArray, List.getElem?_map,
                  List.getElem?_eq_getElem hkG, Option.map_some, Option.getD_some]
                cases (buildRes.1[k].2.2.2.1[m.fu]?.getD #[])[s0.1]?.getD none <;> rfl,
              fun t ht sc hsc sn hsn hOkC hOkN => by
                let pCur := (m.fu + t) % K
                let pNxt := (m.fu + (t + 1) % K) % K
                have hPC : ring.getD t 0 = pCur := by
                  have ht' : t < ring.size := by change t < (Array.ofFn _).size; rw [Array.size_ofFn]; exact ht
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some]
                  simp only [ring, Array.getElem_ofFn, pCur]
                have hPN : ring.getD ((t + 1) % K) 0 = pNxt := by
                  have ht' : (t + 1) % K < ring.size := by
                    change (t + 1) % K < (Array.ofFn _).size; rw [Array.size_ofFn]; exact Nat.mod_lt _ hKPos
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some]
                  simp only [ring, Array.getElem_ofFn, pNxt]
                have hMem := hEdgeMemFold t ht s0.1 sc hsc sn hsn (by rw [hPC]; exact hOkC) (by rw [hPN]; exact hOkN)
                rw [hPC, hPN] at hMem
                rw [show (trFixedSkeletonDPCert dpCert0).stepEdges.getD t #[] =
                    (dpCert0.stepEdges.getD t #[]).map DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.trDPTransEdge by
                  have ht' : t < dpCert0.stepEdges.size := by
                    change t < ((List.range K).toArray.map _).size
                    rw [Array.size_map, List.size_toArray, List.length_range]; exact ht
                  simp only [trFixedSkeletonDPCert, Array.getD_eq_getD_getElem?, Array.getElem?_map,
                    Array.getElem?_eq_getElem ht', Option.map_some, Option.getD_some]]
                rw [Array.toList_map]
                have hEqStep : dpCert0.stepEdges.getD t #[] =
                    (states.foldl (fun acc sc' =>
                      if pCur == m.fm && sc'.1 == 0 then acc
                      else
                        (nextStatesS3 true mode0 dom.gMax sc').foldl (fun a2 sn' =>
                          if pNxt == m.fm && sn'.1 == 0 then a2
                          else
                            let key : Array Int := #[Int.ofNat sc'.1, Int.ofNat sc'.2, Int.ofNat sn'.1, Int.ofNat sn'.2]
                            let tms := buildRes.1.map fun (_, _, _, nw, tw, ec) =>
                              let eTm := ((tw.getD pCur (K2Map.empty 4)).find? key).getD (#[], #[], 0)
                              if t == K - 1 then eTm
                              else
                                let nTm := ((nw.getD pNxt #[]).getD sn'.1 none).getD (#[], #[], 0)
                                let base := mergeTmS3 eTm nTm
                                if t == 1 then mergeTmS3 base (ec (s0.1, sc'.1, sn'.1)) else base
                            ({ srcLocal := (states.findIdx? (· == sc')).getD 0,
                               dstLocal := (states.findIdx? (· == sn')).getD 0,
                               gCur := sc'.1, gNext := sn'.1,
                               srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
                               isCutStep := false, isCapStep := false, capBAdd := 0,
                               earCarryG := if t == 1 then s0.1 else 0,
                               tableTerms := mergeTableTermsArr tms } : NativeKernel.VoronoiK3.DPTransEdge) :: a2) acc) []).toArray := by
                  have ht' : t < dpCert0.stepEdges.size := by
                    change t < ((List.range K).toArray.map _).size
                    rw [Array.size_map, List.size_toArray, List.length_range]; exact ht
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some]
                  simp only [dpCert0, Array.getElem_map, List.getElem_toArray, List.getElem_range, hG0Eq, hPC, hPN]
                  refine congrArg List.toArray ?_
                  congr 1; funext acc sc'
                  by_cases hc1 : (pCur == m.fm && sc'.1 == 0) = true
                  · simp only [hc1, ↓reduceIte]
                  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                    congr 1; funext a2 sn'
                    by_cases hc2 : (pNxt == m.fm && sn'.1 == 0) = true
                    · simp only [hc2, ↓reduceIte]
                    · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                      cases states.findIdx? (· == sc') <;> cases states.findIdx? (· == sn') <;> rfl
                exact List.mem_map.mpr ⟨_, by rw [hEqStep]; exact hMem, by
                  simp only [DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.trDPTransEdge,
                    mergeTableTermsArr, List.map_map, Function.comp_def,
                    List.map_toArray]
                  rfl⟩⟩)
      · simp only [hCap, Bool.not_false, ↓reduceIte] at hChk; cases hChk

/-- Direct `False` exclusion for all `120/120` Engine-3 (`cSS = 1`) leaves
from `SkelS3CoverAlignE3` (valid for ALL `m.fu`, including the `132/157` skeletons with `m.fu ≠ 0`!). -/
theorem schema3BoundOutcome_engine3_excluded_of_align
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    (hSkWF : checkSkelS3WF sk = true)
    (hWLen : word.length = dom.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax)
    (hEarFmWordPos : ∀ mode0, mode0 = 4 ∨ mode0 = 5 →
      1 ≤ (rotateWordLeft (mkSkelMetaS3 sk mode0).fu word).getD 1 0)
    (outcome : Schema3Engine3BoundOutcome bun dom sk sid word resolved)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (path : Nat → Nat × Nat),
      let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
      (∀ t, path t ∈ statesForModeS3 true modeId dom.gMax) →
      (∀ t < sk.K, (path t).1 = execWord.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId dom.gMax (path t)) →
      SkelS3CoverAlignE3 D hT ha0 sk modeId dom.gMax true execWord path mirror) :
    False := by
  have hKPos : 0 < dom.K := by omega
  have hSkKPos : 0 < sk.K := hSkK ▸ hKPos
  cases outcome with
  | ofEngine3DP _ _ hDenPos hEar mode0 _ hMode45 hAllModes hDenR
      faceB bndB finPool hFB hBB hFC hBC graphs hGLen hGraphAt hDPAt =>
    set m0 := mkSkelMetaS3 sk mode0
    set execWord := rotateWordLeft m0.fu word
    have hExecLen : execWord.length = dom.K := by rw [rotateWordLeft_length, hWLen]
    have hExecSum : 0 < execWord.sum := by
      have hP := rotateWordLeft_perm m0.fu word (by omega)
      rwa [hP.sum_eq]
    have hExecLe : ∀ i < dom.K, execWord.getD i 0 ≤ dom.gMax := fun i hi => by
      have := rotateWordLeft_getD m0.fu word (by rw [hWLen]; exact hi) 0
      rw [hWLen] at this; rw [this]; exact hWLe _ (Nat.mod_lt _ hKPos)
    have hFmEq : m0.fm = (m0.fu + 1) % dom.K := by
      have hWF' := hSkWF; unfold checkSkelS3WF at hWF'
      simp only [Bool.and_eq_true, show (sk.cSS == 0) = false from by simp [hEar],
        Bool.false_eq_true, ↓reduceIte] at hWF'
      have hEarOk := hWF'.1.1.1.1.1.2
      cases hEL : sk.ears.toList with
      | nil => rw [hEL] at hEarOk; cases hEarOk
      | cons hd tl =>
        cases tl with
        | cons _ _ => rw [hEL] at hEarOk; cases hEarOk
        | nil =>
          rcases hd with ⟨rep, fm⟩; rw [hEL] at hEarOk; dsimp only at hEarOk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
          have hIsE : (mode0 == 4 || mode0 == 5) = true := by rcases hMode45 with h | h <;> simp [h]
          dsimp only [m0]; unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte]
          have h0 : sk.ears[0]? = some (rep, fm) := by
            have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
            simpa [Array.getElem?_toList] using this
          rcases hEarOk with ⟨⟨_, _⟩, hFmEq, _⟩
          rw [h0]; dsimp only; rw [← hSkK]; exact hFmEq.1.1.1
    have hFuLt : m0.fu < dom.K := by
      have hWF' := hSkWF; unfold checkSkelS3WF at hWF'
      simp only [Bool.and_eq_true, show (sk.cSS == 0) = false from by simp [hEar],
        Bool.false_eq_true, ↓reduceIte] at hWF'
      have hEarOk := hWF'.1.1.1.1.1.2
      cases hEL : sk.ears.toList with
      | nil => rw [hEL] at hEarOk; cases hEarOk
      | cons hd tl =>
        cases tl with
        | cons _ _ => rw [hEL] at hEarOk; cases hEarOk
        | nil =>
          rcases hd with ⟨rep, fm⟩; rw [hEL] at hEarOk; dsimp only at hEarOk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
          have hIsE : (mode0 == 4 || mode0 == 5) = true := by rcases hMode45 with h | h <;> simp [h]
          dsimp only [m0]; unfold mkSkelMetaS3; simp only [hIsE, ↓reduceIte]
          have h0 : sk.ears[0]? = some (rep, fm) := by
            have : sk.ears.toList[0]? = some (rep, fm) := by rw [hEL]; rfl
            simpa [Array.getElem?_toList] using this
          rw [h0]; dsimp only
          rcases hEarOk with ⟨⟨hKp, hRL⟩, ⟨⟨⟨_, _⟩, hI2f⟩, _⟩, _⟩
          have hHdrI2f : sk.i2f.size = sk.Kp := by
            have hH' := hWF'.1.1.1.1.1.1
            exact beq_iff_eq.mp hH'.1.1.1.1.1.1.1.1.2
          have hRepLt : rep < sk.i2f.size := hHdrI2f.symm ▸ hRL
          have hMem : sk.i2f.getD rep 0 ∈ (List.range sk.K).filter (· != fm) := by
            rw [← hI2f, show sk.i2f.getD rep 0 = sk.i2f[rep]'hRepLt by simp [Array.getD, hRepLt]]
            exact List.getElem_mem _
          rw [hSkK] at hMem; exact List.mem_range.mp (List.mem_filter.mp hMem).1
    have hPNeFm : ∀ t < dom.K, (m0.fu + t) % dom.K = m0.fm → t = 1 := fun t ht heq => by
      rw [hFmEq] at heq
      have h1 : (m0.fu % dom.K + t) % dom.K = (m0.fu % dom.K + 1) % dom.K := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
      have hpm : m0.fu % dom.K < dom.K := Nat.mod_lt _ hKPos
      have hd (z : Nat) (hz : z < dom.K) :
          (m0.fu % dom.K + z) % dom.K = if m0.fu % dom.K + z < dom.K then m0.fu % dom.K + z else m0.fu % dom.K + z - dom.K := by
        by_cases c : m0.fu % dom.K + z < dom.K
        · simp only [c, ↓reduceIte]; exact Nat.mod_eq_of_lt c
        · simp only [c, ↓reduceIte]
          rw [show m0.fu % dom.K + z = (m0.fu % dom.K + z - dom.K) + dom.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hd t ht, hd 1 (by omega)] at h1; split_ifs at h1 <;> omega
    have hFmPos : 1 ≤ execWord.getD 1 0 := hEarFmWordPos mode0 hMode45
    obtain ⟨path, hPMem, hPFst, hPNxt⟩ :=
      schema3_word_path_exists (isZMode := true) hSkKPos (hSkK.symm ▸ hExecLen) hExecSum
        (fun i hi => hExecLe i (by omega)) (fun h => by cases h)
    obtain ⟨dpCert, hDen, hK, hKF, hKT, hFBRef, hBBRef, hC2, hE1, hPsi, hEarFu, hEarFm,
      hChk, hFilt, hStartMem, hFixAt, hEdgeAt⟩ := hDPAt (path 0) (hPMem 0) (hPFst 0 hSkKPos)
    let stIdx := fun s => (statesForModeS3 true mode0 dom.gMax).findIdx? (· == s) |>.getD 0
    let mkEdge (t : Nat) : DPTransEdge :=
      let pCur := (m0.fu + t) % dom.K
      let pNxt := (m0.fu + (t + 1) % dom.K) % dom.K
      let sc := path t; let sn := path ((t + 1) % dom.K)
      let tms := graphs.map fun g =>
        let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find?
          #[Int.ofNat sc.1, Int.ofNat sc.2, Int.ofNat sn.1, Int.ofNat sn.2]).getD (#[], #[], 0)
        if t == dom.K - 1 then eTm
        else
          let nTm := ((g.2.2.2.1.getD pNxt #[]).getD sn.1 none).getD (#[], #[], 0)
          let base := mergeTmS3 eTm nTm
          if t == 1 then mergeTmS3 base (g.2.2.2.2.2 ((path 0).1, sc.1, sn.1)) else base
      { srcLocal := stIdx sc, dstLocal := stIdx sn, gCur := sc.1, gNext := sn.1,
        srcE1Used := false, srcE1Prox := 0, dstE1Used := false, dstE1Prox := 0,
        isCutStep := false, isCapStep := false, capBAdd := 0,
        earCarryG := if t == 1 then (path 0).1 else 0,
        tableTerms := (tms.map fun tm => ⟨tm.1, tm.2.1, tm.2.2⟩).toArray }
    let cycleSteps := (List.range dom.K).map mkEdge
    have hKCert : (trFixedSkeletonDPCert dpCert).K = dom.K := hK
    have hKFCert : (trFixedSkeletonDPCert dpCert).filter.K = dom.K := hKF
    have hRoll := schema3_dp_rollout_of_filter (trFixedSkeletonDPCert dpCert).filter
      (by rw [hKFCert]; exact hK3) hC2 hE1 hPsi execWord hFilt (fun t => stIdx (path t))
      cycleSteps (by simp [cycleSteps, hKFCert]) (fun t ht => by
        have htD : t < dom.K := by rw [← hKFCert]; exact ht
        have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
        rw [hGet]; simp only [mkEdge, hKFCert, hPFst t (by omega),
          hPFst ((t + 1) % dom.K) (by rw [← hSkK]; exact Nat.mod_lt _ hSkKPos), true_and]
        intro hMem
        rw [hEarFm] at hMem
        have ht1 : t = 1 := by simpa using hMem
        subst ht1
        simp only [expectedEarCarryG, hEarFu, List.contains_eq_mem, List.mem_singleton,
          show (1 : Nat) ≠ 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
          show 0 < (1 : Nat) by decide, Nat.sub_self, decide_true, Bool.and_self,
          beq_self_eq_true]
        exact hPFst 0 hSkKPos)
    obtain ⟨states, hStsLen, hInit, hAdv, hAcc⟩ := hRoll
    have hStsLenK : states.length = (trFixedSkeletonDPCert dpCert).K := by rw [hStsLen, hKFCert, hKCert]
    have hO : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.K3OracleValid (trFixedSkeletonDPCert dpCert).faceBounds
        (trFixedSkeletonDPCert dpCert).bndBounds (oracleBoundVal faceB) (oracleBoundVal bndB) := by
      simp only [trFixedSkeletonDPCert, hFBRef, hBBRef]; exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    have hTelAll : ∀ j < (trFixedSkeletonDPCert dpCert).kTables,
        0 ≤ evalTableTermReal (trFixedSkeletonDPCert dpCert).den (oracleBoundVal faceB) (oracleBoundVal bndB)
              ((trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) +
            (cycleSteps.map fun tr =>
              evalTableTermReal (trFixedSkeletonDPCert dpCert).den (oracleBoundVal faceB) (oracleBoundVal bndB)
                (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum := by
      intro j hj
      have hjR : j < resolved.length := by simpa [trFixedSkeletonDPCert, hKT] using hj
      set r := resolved[j]'hjR
      obtain ⟨plIn, hWfIn, hExtFin, hGEq⟩ := hGraphAt j hjR
      have hTbDen : r.1.den = bun.den := hDenR r (List.getElem_mem hjR)
      have hTbDenPos : 0 < r.1.den := hTbDen.symm ▸ hDenPos
      have hOk0 : TBS3Ok r.1
          { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
            coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn } :=
        ⟨rfl, rfl, rfl, hTbDen.symm, hWfIn⟩
      have hSp := buildDPGraphS3_spec (sk := sk) (gMax := dom.gMax) (isZMode := true) hOk0 hGMaxB
      set res := buildDPGraphS3 sk dom.gMax true
        { modeId := r.1.modeId, den := bun.den, collectOnly := false, tb := r.1,
          coll := ⟨K2Map.empty 4, K2Map.empty 4, K2Map.empty 4⟩, pool := plIn }
      have hMdEq : r.1.modeId = mode0 := hAllModes r (List.getElem_mem hjR)
      have hIsE : (mkSkelMetaS3 sk r.1.modeId).isEar = true := by
        rw [hMdEq]; unfold mkSkelMetaS3; rcases hMode45 with h | h <;> simp [h]
      have hAlignJ := hAlign r.1.modeId path (fun t => by rw [hMdEq]; exact hPMem t)
        (by rw [hMdEq]; exact hPFst) (fun t => by rw [hMdEq]; exact hPNxt t)
      have hNodeEx : ∀ t < sk.K, ∃ tm,
          (res.2.2.1.getD ((m0.fu + t) % sk.K) #[]).getD (execWord.getD t 0) none = some tm ∧
          let p := (m0.fu + t) % sk.K
          let ie := nodeIntEmits (mkSkelMetaS3 sk r.1.modeId) p (execWord.getD t 0)
          TermS3Models r.1 finPool tm (sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) p (execWord.getD t 0) ++ ie.1) ie.2
            (emitsPiNum r.1 (-2 * r.1.pv ((mkSkelMetaS3 sk r.1.modeId).sv p (execWord.getD t 0)))
              (sddFaceEmits sk (mkSkelMetaS3 sk r.1.modeId) p (execWord.getD t 0) ++ ie.1) ie.2) := by
        intro t ht
        set p := (m0.fu + t) % sk.K
        have hp : p < sk.K := Nat.mod_lt _ hSkKPos
        have hGe : (if (mkSkelMetaS3 sk r.1.modeId).isEar && p == (mkSkelMetaS3 sk r.1.modeId).fm
            then 1 else 0) ≤ execWord.getD t 0 := by
          by_cases hpf : p = (mkSkelMetaS3 sk r.1.modeId).fm
          · have ht1 : t = 1 := hPNeFm t (by omega) (by rw [← hSkK]; rw [hMdEq] at hpf; exact hpf)
            subst ht1; simp [hIsE, hpf]; exact hFmPos
          · simp [hIsE, beq_false_of_ne hpf]
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.1 p hp (execWord.getD t 0) (hExecLe t (by omega)) hGe
        exact ⟨tm, htm, termS3Models_mono hExtFin hMod⟩
      have hTransEx : ∀ t < sk.K, ∃ tm,
          let p := (m0.fu + t) % sk.K
          (res.2.2.2.1.getD p (K2Map.empty 4)).find?
            #[Int.ofNat (path t).1, Int.ofNat (path t).2,
              Int.ofNat (path ((t + 1) % sk.K)).1, Int.ofNat (path ((t + 1) % sk.K)).2] = some tm ∧
          let te := transEmits sk (mkSkelMetaS3 sk r.1.modeId) true p (path t) (path ((t + 1) % sk.K))
          TermS3Models r.1 finPool tm te.1 te.2 (emitsPiNum r.1 0 te.1 te.2) := by
        intro t ht
        set p := (m0.fu + t) % sk.K
        have hp : p < sk.K := Nat.mod_lt _ hSkKPos
        have hOkC : !((mkSkelMetaS3 sk r.1.modeId).isEar && p == (mkSkelMetaS3 sk r.1.modeId).fm && (path t).1 == 0) = true := by
          by_cases hpf : p = (mkSkelMetaS3 sk r.1.modeId).fm
          · have ht1 : t = 1 := hPNeFm t (by omega) (by rw [← hSkK]; rw [hMdEq] at hpf; exact hpf)
            have : (path t).1 ≠ 0 := by rw [hPFst t ht, ht1]; omega
            simp [beq_false_of_ne this]
          · simp [beq_false_of_ne hpf]
        have hOkN : !((mkSkelMetaS3 sk r.1.modeId).isEar && (p + 1) % sk.K == (mkSkelMetaS3 sk r.1.modeId).fm && (path ((t + 1) % sk.K)).1 == 0) = true := by
          have hpN : (p + 1) % sk.K = (m0.fu + (t + 1) % sk.K) % sk.K := by
            dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_assoc, mod_add_mod_cyc]
          rw [hpN]
          by_cases hpf : (m0.fu + (t + 1) % sk.K) % sk.K = (mkSkelMetaS3 sk r.1.modeId).fm
          · have ht1 : (t + 1) % sk.K = 1 := hPNeFm _ (by rw [← hSkK]; exact Nat.mod_lt _ hSkKPos) (by rw [← hSkK]; rw [hMdEq] at hpf; exact hpf)
            have : (path ((t + 1) % sk.K)).1 ≠ 0 := by rw [hPFst _ (Nat.mod_lt _ hSkKPos), ht1]; omega
            simp [beq_false_of_ne this]
          · rw [show ((m0.fu + (t + 1) % sk.K) % sk.K == (mkSkelMetaS3 sk r.1.modeId).fm) = false from beq_false_of_ne hpf]
            simp
        obtain ⟨tm, htm, hMod⟩ := hSp.2.2.2.2.2 p hp (path t) (by rw [hMdEq]; exact hPMem t)
          (path ((t + 1) % sk.K)) (by rw [hMdEq]; exact hPNxt t) hOkC hOkN
        exact ⟨tm, htm, termS3Models_mono hExtFin hMod⟩
      let nTm (t : Nat) : TermSpecS3 := if ht : t < sk.K then (hNodeEx t ht).choose else (#[], #[], 0)
      let tTm (t : Nat) : TermSpecS3 := if ht : t < sk.K then (hTransEx t ht).choose else (#[], #[], 0)
      let earTm : TermSpecS3 := res.2.2.2.2.1 (execWord.getD 0 0, execWord.getD 1 0, execWord.getD 2 0)
      have hEarM : TermS3Models r.1 finPool earTm
          (earCoreEmits sk (mkSkelMetaS3 sk r.1.modeId) (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)) []
          (emitsPiNum r.1 0 (earCoreEmits sk (mkSkelMetaS3 sk r.1.modeId) (execWord.getD 0 0) (execWord.getD 1 0) (execWord.getD 2 0)) []) :=
        termS3Models_mono hExtFin (buildDPGraphS3_earCore_spec hOk0 hGMaxB hIsE
          (hExecLe 0 hKPos) hFmPos (hExecLe 1 (by omega)) (hExecLe 2 (by omega)))
      have hTel := schema3_telescoping_of_alignE3 D hT ha0 hAlignJ hTbDenPos rfl hFB hBB hFC hBC
        res.1 nTm tTm earTm (termS3Models_mono hExtFin hSp.2.2.2.1)
        (fun t ht => by simp only [nTm, ht, ↓reduceDIte]; simpa only [hMdEq] using (hNodeEx t ht).choose_spec.2)
        (fun t ht => by simp only [tTm, ht, ↓reduceDIte]; simpa only [hMdEq] using (hTransEx t ht).choose_spec.2)
        (by simpa only [hMdEq] using hEarM)
      have hPiAdd (x y : Int) :
          (if x + y == 0 then (0 : ℝ) else ((x + y : Int) : ℝ) / (bun.den : ℝ) * Real.pi) =
          (if x == 0 then 0 else (x : ℝ) / (bun.den : ℝ) * Real.pi) +
          (if y == 0 then 0 else (y : ℝ) / (bun.den : ℝ) * Real.pi) := by
        by_cases hx : x = 0; · subst hx; simp
        by_cases hy : y = 0; · subst hy; simp
        by_cases hxy : x + y = 0
        · have hy' : y = -x := by omega
          subst hy'
          simp only [add_neg_cancel, beq_self_eq_true, ↓reduceIte, hx, neg_eq_zero,
            beq_iff_eq, Int.cast_neg, neg_div]
          ring
        · simp only [hx, hy, hxy, beq_iff_eq, ↓reduceIte]; push_cast; ring
      have hMergeR (a b : TermSpecS3) :
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(mergeTmS3 a b).1, (mergeTmS3 a b).2.1, (mergeTmS3 a b).2.2⟩ =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨a.1, a.2.1, a.2.2⟩ +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨b.1, b.2.1, b.2.2⟩ := by
        unfold evalTableTermReal mergeTmS3; simp only [Array.toList_append, List.map_append, List.sum_append]
        rw [hPiAdd]; ring
      have hFixReal :
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ((trFixedSkeletonDPCert dpCert).fixedTerms.getD j ⟨#[], #[], 0⟩) =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨res.1.1, res.1.2.1, res.1.2.2⟩ +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ := by
        have h := hFixAt j hjR; rw [hGEq] at h; dsimp only at h
        rw [hPFst 0 hSkKPos] at h; rw [h]
        have hN0 : (res.2.2.1.getD m0.fu #[]).getD (execWord.getD 0 0) none = some (hNodeEx 0 hSkKPos).choose := by
          have h := (hNodeEx 0 hSkKPos).choose_spec.1
          have hMod0 : (m0.fu + 0) % sk.K = m0.fu := by rw [Nat.add_zero, Nat.mod_eq_of_lt (hSkK.symm ▸ hFuLt)]
          simpa only [hMod0] using h
        rw [hN0]; simp only [nTm, hSkKPos, ↓reduceDIte]; exact hMergeR res.1 _
      have hStepReal : ∀ t < dom.K,
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
            ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩) =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩ +
          (if t = dom.K - 1 then 0 else
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) +
          (if t = 1 then
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩
           else 0) := by
        intro t ht
        have hjG : j < graphs.length := hGLen.symm ▸ hjR
        have hGetJ : (mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩ =
            let pCur := (m0.fu + t) % dom.K
            let pNxt := (m0.fu + (t + 1) % dom.K) % dom.K
            let g := graphs[j]'hjG
            let eTm := ((g.2.2.2.2.1.getD pCur (K2Map.empty 4)).find?
              #[Int.ofNat (path t).1, Int.ofNat (path t).2,
                Int.ofNat (path ((t + 1) % dom.K)).1, Int.ofNat (path ((t + 1) % dom.K)).2]).getD (#[], #[], 0)
            let tm := if t == dom.K - 1 then eTm else
              let nTm' := ((g.2.2.2.1.getD pNxt #[]).getD (path ((t + 1) % dom.K)).1 none).getD (#[], #[], 0)
              let base := mergeTmS3 eTm nTm'
              if t == 1 then mergeTmS3 base (g.2.2.2.2.2 ((path 0).1, (path t).1, (path ((t + 1) % dom.K)).1)) else base
            ⟨tm.1, tm.2.1, tm.2.2⟩ := by simp [mkEdge, Array.getD, hjG]
        rw [hGetJ, show graphs[j]'hjG = graphs.getD j (0, (#[], #[], 0), [], #[], #[], fun _ => (#[], #[], 0)) by
          simp [List.getD, hjG], hGEq]; dsimp only
        have hT := (hTransEx t (by omega)).choose_spec.1
        have hT1 : tTm t = (hTransEx t (by omega)).choose := by simp only [tTm, show t < sk.K by omega, ↓reduceDIte]
        have hModEq : (t + 1) % dom.K = (t + 1) % sk.K := by rw [hSkK]
        rw [show (m0.fu + t) % dom.K = (m0.fu + t) % sk.K by rw [hSkK], hModEq, hT, Option.getD_some, ← hT1]
        by_cases hLast : t = dom.K - 1
        · simp [hLast, show dom.K - 1 ≠ 1 by omega]
        · have ht1 : t + 1 < sk.K := by omega
          rw [show (t == dom.K - 1) = false from beq_false_of_ne hLast]
          have hMod : (t + 1) % sk.K = t + 1 := Nat.mod_eq_of_lt ht1
          have hN := (hNodeEx (t + 1) ht1).choose_spec.1
          have hNT : nTm (t + 1) = (hNodeEx (t + 1) ht1).choose := by simp only [nTm, ht1, ↓reduceDIte]
          rw [hMod, hPFst (t + 1) ht1, show (m0.fu + (t + 1)) % dom.K = (m0.fu + (t + 1)) % sk.K by rw [hSkK],
              hN, Option.getD_some, ← hNT]
          by_cases hEq1 : t = 1
          · subst hEq1
            have h0 := hPFst 0 hSkKPos
            have h1 := hPFst 1 (by omega)
            simp only [beq_self_eq_true, ↓reduceIte, hLast, h0, h1]
            exact (hMergeR _ _).trans (by rw [hMergeR])
          · simp only [beq_false_of_ne hEq1, hEq1, Bool.false_eq_true, ↓reduceIte, hLast, add_zero]
            exact hMergeR (tTm t) (nTm (t + 1))
      have hCyclSum :
          ((List.range dom.K).map fun t =>
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
              ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum +
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
          evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ +
          ((List.range dom.K).map fun t =>
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩ +
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(tTm t).1, (tTm t).2.1, (tTm t).2.2⟩).sum := by
        rw [List.map_congr_left fun t ht => hStepReal t (List.mem_range.mp ht),
            List.sum_map_add, List.sum_map_add, List.sum_map_add]
        have hEarSum : ((List.range dom.K).map fun t =>
            if t = 1 then evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ else 0).sum =
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ := by
          have hAux : ∀ (L : List Nat), L.Nodup → (1 ∈ L) →
              (L.map fun t => if t = 1 then evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ else 0).sum =
              evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ := by
            intro L; induction L with
            | nil => intro _ h; cases h
            | cons a rest ih =>
              intro hnd hmem; simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hmem with rfl | hr
              · simp only [↓reduceIte]
                have hz : (rest.map fun t => if t = 1 then evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨earTm.1, earTm.2.1, earTm.2.2⟩ else 0).sum = 0 :=
                  List.sum_eq_zero fun x hx => by
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                    simp [show y ≠ 1 from fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hy)]
                linarith
              · have ha : a ≠ 1 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hr)
                simp only [ha, ↓reduceIte, zero_add]
                exact ih (List.nodup_cons.mp hnd).2 hr
          exact hAux (List.range dom.K) List.nodup_range (List.mem_range.mpr (by omega))
        have hShift : ((List.range dom.K).map fun t =>
            if t = dom.K - 1 then (0 : ℝ) else
              evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩).sum +
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm 0).1, (nTm 0).2.1, (nTm 0).2.2⟩ =
            ((List.range dom.K).map fun t =>
              evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ⟨(nTm t).1, (nTm t).2.1, (nTm t).2.2⟩).sum := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dom.K ≠ 0)
          rw [hk, List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.succ_sub_one, ↓reduceIte]
          have h1 : ((List.range k).map fun t =>
              if t = k then (0 : ℝ) else evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩) =
              (List.range k).map fun t => evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB)
                ⟨(nTm (t + 1)).1, (nTm (t + 1)).2.1, (nTm (t + 1)).2.2⟩ :=
            List.map_congr_left fun t ht => by simp only [show t ≠ k by have := List.mem_range.mp ht; omega, ↓reduceIte]
          rw [h1]; conv_rhs => rw [← List.range_succ, List.range_succ_eq_map]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]; ring
        linarith [hEarSum, hShift]
      rw [show (trFixedSkeletonDPCert dpCert).den = bun.den from hDen, hFixReal,
          show (cycleSteps.map fun tr =>
            evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) (tr.tableTerms.getD j ⟨#[], #[], 0⟩)).sum =
            ((List.range dom.K).map fun t =>
              evalTableTermReal bun.den (oracleBoundVal faceB) (oracleBoundVal bndB) ((mkEdge t).tableTerms.getD j ⟨#[], #[], 0⟩)).sum by
            simp [cycleSteps, List.map_map, Function.comp_def]]
      rw [hTbDen, hSkK] at hTel; linarith [hTel, hCyclSum]
    exact fixed_skeleton_dp_excluded hChk
      { faceVal := oracleBoundVal faceB
        bndVal := oracleBoundVal bndB
        oracle := hO
        s0Local := stIdx (path 0)
        g0 := execWord.getD 0 0
        e1Prox0 := 0
        hStartMem := by rwa [hPFst 0 hSkKPos] at hStartMem
        hProxMem := by simp [hE1, hPsi]
        cycleSteps := cycleSteps
        hKPos := by rw [hKCert]; exact hKPos
        hLen := by simp [cycleSteps, hKCert]
        hStepMem := fun t ht => by
          have htD : t < dom.K := by rw [← hKCert]; exact ht
          have hGet : cycleSteps[t]'(by simp [cycleSteps]; exact htD) = mkEdge t := by simp [cycleSteps]
          have hOkC : !((m0.fu + t) % dom.K == m0.fm && (path t).1 == 0) = true := by
            by_cases hpf : (m0.fu + t) % dom.K = m0.fm
            · have ht1 : t = 1 := hPNeFm t htD hpf
              have : (path t).1 ≠ 0 := by rw [hPFst t (by omega), ht1]; omega
              simp [beq_false_of_ne this]
            · simp [beq_false_of_ne hpf]
          have hOkN : !((m0.fu + (t + 1) % dom.K) % dom.K == m0.fm && (path ((t + 1) % dom.K)).1 == 0) = true := by
            by_cases hpf : (m0.fu + (t + 1) % dom.K) % dom.K = m0.fm
            · have ht1 : (t + 1) % dom.K = 1 := hPNeFm _ (Nat.mod_lt _ hKPos) hpf
              have : (path ((t + 1) % dom.K)).1 ≠ 0 := by rw [hPFst _ (hSkK.symm ▸ Nat.mod_lt _ hKPos), ht1]; omega
              simp [beq_false_of_ne this]
            · rw [show ((m0.fu + (t + 1) % dom.K) % dom.K == m0.fm) = false from beq_false_of_ne hpf]
              simp
          rw [hGet]; exact hEdgeAt t htD (path t) (hPMem t) (path ((t + 1) % dom.K)) (hSkK ▸ hPNxt t) hOkC hOkN
        states := states
        hStatesLen := hStsLenK
        hInit := hInit
        hAdvance := fun t ht => hAdv t (by rw [hKFCert, ← hKCert]; exact ht)
        hAccept := by simpa only [hKFCert, ← hKCert] using hAcc
        telescoping := hTelAll }

/-! ## Section 3: Mirror Transport & Table-Free `SkelS3CoreAlign` -/

/-- `reflectCover` preserves emptiness of `oooBoundaryEdges`. -/
theorem reflectCover_oooBoundaryEdges_empty_iff {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < DiskCovering.N30.Root.upperRadius) :
    oooBoundaryEdges (reflectCover D) = ∅ ↔ oooBoundaryEdges D = ∅ := by
  constructor
  · intro hE
    rw [Finset.eq_empty_iff_forall_notMem] at hE ⊢
    intro k hk
    apply hE (reflectEdgeEquiv D k)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (reflectCover_isOOOBoundaryEdge_iff D hU k).mpr (Finset.mem_filter.mp hk).2
  · intro hE
    rw [Finset.eq_empty_iff_forall_notMem] at hE ⊢
    intro j hj
    let k := (reflectEdgeEquiv D).symm j
    apply hE k
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hj' : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge (reflectCover D) (reflectEdgeEquiv D k) := by
      rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2
    exact (reflectCover_isOOOBoundaryEdge_iff D hU k).mp hj'

/-- Exact edge-orientation reversal under `reflectCover` for an unordered face edge `{vA, vB}`. -/
private theorem reflectCover_edge_pair_swap {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {vA vB : Fin D.m}
    (hA : vA ∈ f.val) (hB : vB ∈ f.val) (hAB : vA ≠ vB) :
    let p := if (vA, vB) ∈ directedEdges (positiveTriangle f) then (vA, vB) else (vB, vA)
    let p' := if (vA, vB) ∈ directedEdges (positiveTriangle (reflectFaceEquiv D f)) then (vA, vB) else (vB, vA)
    p' = (p.2, p.1) := by
  intro p p'
  by_cases h1 : (vA, vB) ∈ directedEdges (positiveTriangle f)
  · have hSw := reflectCover_directedEdge_swap D f h1
    have hNot : (vA, vB) ∉ directedEdges (positiveTriangle (reflectFaceEquiv D f)) := fun h2 =>
      positive_no_reverse (reflectCover D).normalizedCover (reflectFaceEquiv D f) h2 hSw
    simp [p, p', h1, hNot]
  · have hOr := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (positiveTriangle f)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f)
      vA vB).mpr
      ⟨hAB, by rw [positiveTriangle_vertices]; exact hA, by rw [positiveTriangle_vertices]; exact hB⟩
    have h2 : (vB, vA) ∈ directedEdges (positiveTriangle f) := hOr.resolve_left h1
    have hSw := reflectCover_directedEdge_swap D f h2
    simp [p, p', h1, hSw]

/-- Transport any `mirror = false` `SkelS3CoverAlign` on `reflectCover D` (`optReflectCover true D`)
directly to a `mirror = true` `SkelS3CoverAlign` on `D`. -/
noncomputable def skelS3CoverAlign_mirror_of_reflect
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {sk : SkelS3} {modeId gMax : Nat} {isZMode : Bool}
    {execWord : List Nat} {path : Nat → Nat × Nat}
    (a : SkelS3CoverAlign (reflectCover D) (reflectCover_residualTarget D hT)
      ((reflectCover_attachedLeafCount D hT.1).trans ha0)
      sk modeId gMax isZMode execWord path false) :
    SkelS3CoverAlign D hT ha0 sk modeId gMax isZMode execWord path true := by
  let D' := reflectCover D
  let eF := reflectFaceEquiv D
  let eB := reflectEdgeEquiv D
  let es' : SkelS3EdgeSpec D sk modeId :=
    { vRole := a.eSpec.vRole
      edgeFT := a.eSpec.edgeFT
      edgeFT_swap := a.eSpec.edgeFT_swap }
  have hFPerm : ((Finset.univ : Finset D.Face).toList.map (fun f => a.faceIdxOf (eF f))).Perm
      (List.range a.emittedFaces.length) := by
    have hMapP : ((Finset.univ : Finset D.Face).toList.map eF).Perm (Finset.univ : Finset D'.Face).toList := by
      refine (List.perm_ext_iff_of_nodup
        ((Finset.nodup_toList _).map eF.injective) (Finset.nodup_toList _)).mpr fun f' => ?_
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨eF.symm f', eF.apply_symm_apply f'⟩⟩
    have hEq := hMapP.map a.faceIdxOf
    rw [List.map_map] at hEq
    exact hEq.trans a.faceIdx_perm
  have hBPerm : ((Finset.univ : Finset (Fin D.B)).toList.map (fun k => a.bndIdxOf (eB k))).Perm
      (List.range a.emittedBnds.length) := by
    have hMapP : ((Finset.univ : Finset (Fin D.B)).toList.map eB).Perm (Finset.univ : Finset (Fin D'.B)).toList := by
      refine (List.perm_ext_iff_of_nodup
        ((Finset.nodup_toList _).map eB.injective) (Finset.nodup_toList _)).mpr fun j => ?_
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨eB.symm j, eB.apply_symm_apply j⟩⟩
    have hEq := hMapP.map a.bndIdxOf
    rw [List.map_map] at hEq
    exact hEq.trans a.bndIdx_perm
  exact
    { hKPos := a.hKPos
      hK3 := a.hK3
      hK := (reflectCover_shellCount D).symm.trans a.hK
      hWLen := a.hWLen
      hWLe := a.hWLe
      hPathMem := a.hPathMem
      hPathFst := a.hPathFst
      hPathNxt := a.hPathNxt
      hEarFmPos := a.hEarFmPos
      hModeOk := a.hModeOk
      hClean := (reflectCover_oooBoundaryEdges_empty_iff D hT.1).mp a.hClean
      eSpec := es'
      emittedFaces := a.emittedFaces
      emittedBnds := a.emittedBnds
      hFacesEq := a.hFacesEq
      hBndsEq := a.hBndsEq
      faceIdxOf := fun f => a.faceIdxOf (eF f)
      faceIdx_lt := fun f => a.faceIdx_lt (eF f)
      faceIdx_perm := hFPerm
      face_match := fun f => by
        obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2,
          hEs, hb0, hb1, hb2, hs0, hs1, hs2⟩ := a.face_match (eF f)
        have hv0' : v0 ∈ f.val := by rwa [← reflectFaceEquiv_val D f]
        have hv1' : v1 ∈ f.val := by rwa [← reflectFaceEquiv_val D f]
        have hv2' : v2 ∈ f.val := by rwa [← reflectFaceEquiv_val D f]
        have hS0 := reflectCover_edge_pair_swap D f hv1' hv2' h12
        have hS1 := reflectCover_edge_pair_swap D f hv2' hv0' h02.symm
        have hS2 := reflectCover_edge_pair_swap D f hv0' hv1' h01
        simp only [Bool.false_eq_true, ↓reduceIte] at hEs
        refine ⟨v0, v1, v2, h01, h12, h02, hv0', hv1', hv2', hr0, hr1, hr2, ?_, hb0, hb1, hb2, hs0, hs1, hs2⟩
        simp only [↓reduceIte]
        have hOne : ∀ (p p' : Fin D.m × Fin D.m) (ftS ftO : Nat) (eu ev : V301) (od : Int),
            p' = (p.2, p.1) →
            (a.eSpec.edgeFT p' = (ftS, ftO, od) ∧ a.eSpec.vRole p'.1 = eu ∧ a.eSpec.vRole p'.2 = ev) →
            (es'.edgeFT p = (ftO, ftS, -od) ∧ es'.vRole p.1 = ev ∧ es'.vRole p.2 = eu) := by
          intro p p' ftS ftO eu ev od hP hM
          subst hP
          refine ⟨?_, hM.2.2, hM.2.1⟩
          have hSw := a.eSpec.edgeFT_swap p.2 p.1
          change a.eSpec.edgeFT (p.1, p.2) = _
          rw [hSw, hM.1]
        exact ⟨hOne _ _ _ _ _ _ _ hS0 hEs.1,
               hOne _ _ _ _ _ _ _ hS1 hEs.2.1,
               hOne _ _ _ _ _ _ _ hS2 hEs.2.2⟩
      bndIdxOf := fun k => a.bndIdxOf (eB k)
      bndIdx_lt := fun k => a.bndIdx_lt (eB k)
      bndIdx_perm := hBPerm
      bnd_match := fun k => by
        have hBM := a.bnd_match (eB k)
        simp only [Bool.false_eq_true, ↓reduceIte] at hBM
        have hOwn1 : D'.boundary.owner (eB k) = D.boundary.owner (D.boundary.next k) :=
          reflectBoundaryEquiv_owner D (D.boundary.next k)
        have hNext : D'.boundary.next (eB k) = reflectBoundaryEquiv D k :=
          reflectBoundaryEquiv_next_next D hT.1 k
        have hOwn2 : D'.boundary.owner (D'.boundary.next (eB k)) = D.boundary.owner k := by
          rw [hNext]; exact reflectBoundaryEquiv_owner D k
        rw [hOwn1, hOwn2] at hBM
        refine ⟨hBM.1, hBM.2.1, ?_⟩
        simp only [↓reduceIte]
        have hSw := a.eSpec.edgeFT_swap (D.boundary.owner (D.boundary.next k)) (D.boundary.owner k)
        change a.eSpec.edgeFT (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = _
        rw [hSw, hBM.2.2]; rfl
      hIntVerts := by
        simpa only [reflectCover_interiorSites D] using a.hIntVerts }

/-- Engine-3 mirror transport lifting `mirror = false` on `reflectCover D` to `mirror = true` on `D`. -/
noncomputable def skelS3CoverAlignE3_mirror_of_reflect
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {sk : SkelS3} {modeId gMax : Nat} {isZMode : Bool}
    {execWord : List Nat} {path : Nat → Nat × Nat}
    (a : SkelS3CoverAlignE3 (reflectCover D) (reflectCover_residualTarget D hT)
      ((reflectCover_attachedLeafCount D hT.1).trans ha0)
      sk modeId gMax isZMode execWord path false) :
    SkelS3CoverAlignE3 D hT ha0 sk modeId gMax isZMode execWord path true := by
  let D' := reflectCover D
  let eF := reflectFaceEquiv D
  let eB := reflectEdgeEquiv D
  let es' : SkelS3EdgeSpec D sk modeId :=
    { vRole := a.eSpec.vRole
      edgeFT := a.eSpec.edgeFT
      edgeFT_swap := a.eSpec.edgeFT_swap }
  have hFPerm : ((Finset.univ : Finset D.Face).toList.map (fun f => a.faceIdxOf (eF f))).Perm
      (List.range a.emittedFaces.length) := by
    have hMapP : ((Finset.univ : Finset D.Face).toList.map eF).Perm (Finset.univ : Finset D'.Face).toList := by
      refine (List.perm_ext_iff_of_nodup
        ((Finset.nodup_toList _).map eF.injective) (Finset.nodup_toList _)).mpr fun f' => ?_
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨eF.symm f', eF.apply_symm_apply f'⟩⟩
    have hEq := hMapP.map a.faceIdxOf
    rw [List.map_map] at hEq
    exact hEq.trans a.faceIdx_perm
  have hBPerm : ((Finset.univ : Finset (Fin D.B)).toList.map (fun k => a.bndIdxOf (eB k))).Perm
      (List.range a.emittedBnds.length) := by
    have hMapP : ((Finset.univ : Finset (Fin D.B)).toList.map eB).Perm (Finset.univ : Finset (Fin D'.B)).toList := by
      refine (List.perm_ext_iff_of_nodup
        ((Finset.nodup_toList _).map eB.injective) (Finset.nodup_toList _)).mpr fun j => ?_
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨eB.symm j, eB.apply_symm_apply j⟩⟩
    have hEq := hMapP.map a.bndIdxOf
    rw [List.map_map] at hEq
    exact hEq.trans a.bndIdx_perm
  exact
    { hKPos := a.hKPos
      hK3 := a.hK3
      hK := (reflectCover_shellCount D).symm.trans a.hK
      hWLen := a.hWLen
      hWLe := a.hWLe
      hPathMem := a.hPathMem
      hPathFst := a.hPathFst
      hPathNxt := a.hPathNxt
      hEarFmPos := a.hEarFmPos
      hCSS1 := a.hCSS1
      hModeOk := a.hModeOk
      hClean := (reflectCover_oooBoundaryEdges_empty_iff D hT.1).mp a.hClean
      eSpec := es'
      emittedFaces := a.emittedFaces
      emittedBnds := a.emittedBnds
      hFacesEq := a.hFacesEq
      hBndsEq := a.hBndsEq
      faceIdxOf := fun f => a.faceIdxOf (eF f)
      faceIdx_lt := fun f => a.faceIdx_lt (eF f)
      faceIdx_perm := hFPerm
      face_match := fun f => by
        obtain ⟨v0, v1, v2, h01, h12, h02, hv0, hv1, hv2, hr0, hr1, hr2,
          hEs, hb0, hb1, hb2, hs0, hs1, hs2⟩ := a.face_match (eF f)
        have hv0' : v0 ∈ f.val := by rwa [← reflectFaceEquiv_val D f]
        have hv1' : v1 ∈ f.val := by rwa [← reflectFaceEquiv_val D f]
        have hv2' : v2 ∈ f.val := by rwa [← reflectFaceEquiv_val D f]
        have hS0 := reflectCover_edge_pair_swap D f hv1' hv2' h12
        have hS1 := reflectCover_edge_pair_swap D f hv2' hv0' h02.symm
        have hS2 := reflectCover_edge_pair_swap D f hv0' hv1' h01
        simp only [Bool.false_eq_true, ↓reduceIte] at hEs
        refine ⟨v0, v1, v2, h01, h12, h02, hv0', hv1', hv2', hr0, hr1, hr2, ?_, hb0, hb1, hb2, hs0, hs1, hs2⟩
        simp only [↓reduceIte]
        have hOne : ∀ (p p' : Fin D.m × Fin D.m) (ftS ftO : Nat) (eu ev : V301) (od : Int),
            p' = (p.2, p.1) →
            (a.eSpec.edgeFT p' = (ftS, ftO, od) ∧ a.eSpec.vRole p'.1 = eu ∧ a.eSpec.vRole p'.2 = ev) →
            (es'.edgeFT p = (ftO, ftS, -od) ∧ es'.vRole p.1 = ev ∧ es'.vRole p.2 = eu) := by
          intro p p' ftS ftO eu ev od hP hM
          subst hP
          refine ⟨?_, hM.2.2, hM.2.1⟩
          have hSw := a.eSpec.edgeFT_swap p.2 p.1
          change a.eSpec.edgeFT (p.1, p.2) = _
          rw [hSw, hM.1]
        exact ⟨hOne _ _ _ _ _ _ _ hS0 hEs.1,
               hOne _ _ _ _ _ _ _ hS1 hEs.2.1,
               hOne _ _ _ _ _ _ _ hS2 hEs.2.2⟩
      bndIdxOf := fun k => a.bndIdxOf (eB k)
      bndIdx_lt := fun k => a.bndIdx_lt (eB k)
      bndIdx_perm := hBPerm
      bnd_match := fun k => by
        have hBM := a.bnd_match (eB k)
        simp only [Bool.false_eq_true, ↓reduceIte] at hBM
        have hOwn1 : D'.boundary.owner (eB k) = D.boundary.owner (D.boundary.next k) :=
          reflectBoundaryEquiv_owner D (D.boundary.next k)
        have hNext : D'.boundary.next (eB k) = reflectBoundaryEquiv D k :=
          reflectBoundaryEquiv_next_next D hT.1 k
        have hOwn2 : D'.boundary.owner (D'.boundary.next (eB k)) = D.boundary.owner k := by
          rw [hNext]; exact reflectBoundaryEquiv_owner D k
        rw [hOwn1, hOwn2] at hBM
        refine ⟨hBM.1, hBM.2.1, ?_⟩
        simp only [↓reduceIte]
        have hSw := a.eSpec.edgeFT_swap (D.boundary.owner (D.boundary.next k)) (D.boundary.owner k)
        change a.eSpec.edgeFT (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) = _
        rw [hSw, hBM.2.2]; rfl
      hIntVerts := by
        simpa only [reflectCover_interiorSites D] using a.hIntVerts }

/-- Pure table-free central-core alignment for ANY `SkelS3` across
`d ∈ {2, 3, 4, 5}`, `cSS ∈ {0, 1}`, and `modeId ∈ {0, 1, 4, 5}`.
No outer-ring (`sso`, `fan`, `o3`, `o4`, `oWide`) or dual-weight data is required. -/
structure SkelS3CoreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk : SkelS3) (hK : shellCount D = sk.K) (sh : Nat)
    (hWF : checkSkelS3WF sk = true) : Type where
  hdPos : 0 < sk.d
  deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D}
  dddFace : Fin sk.dddEdgeNbrs.size → D.Face
  sddFace : (i : Fin sk.K) → Fin (sk.sddEdgeNbrs.getD i.val #[]).size → D.Face
  dssFace : Fin sk.Kp → D.Face
  earFace : Fin sk.ears.size → D.Face
  hDDD_dir : ∀ j : Fin sk.dddEdgeNbrs.size,
    let (d0, d1, d2, _, _, _) := sk.dddEdgeNbrs[j]
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ hdPos⟩).val
    dirE (dddFace j) = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}
  hDDD_inj : Function.Injective dddFace
  hSDD_dir : ∀ (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size),
    let (du, dv, _, _, _) := (sk.sddEdgeNbrs.getD i.val #[]).getD j.val default
    let s := cRing D hT ha0 hK sh i
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ hdPos⟩).val
    dirE (sddFace i j) = {(s, z du), (z du, z dv), (z dv, s)}
  hSDD_inj : ∀ (i1 i2 : Fin sk.K) j1 j2, sddFace i1 j1 = sddFace i2 j2 → i1 = i2 ∧ j1.val = j2.val
  hDSS_dir : ∀ u : Fin sk.Kp,
    let sAt idx := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    let z k := (deepBij ⟨k % sk.d, Nat.mod_lt _ hdPos⟩).val
    dirE (dssFace u) =
      {(sAt (sk.i2f.getD u.val 0), sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0)),
       (sAt (sk.i2f.getD ((u.val + 1) % sk.Kp) 0), z (sk.dssDeep.getD u.val 0)),
       (z (sk.dssDeep.getD u.val 0), sAt (sk.i2f.getD u.val 0))}
  hDSS_inj : Function.Injective dssFace
  hEar_dir : ∀ e : Fin sk.ears.size,
    let (rep, fm) := sk.ears[e]
    let sAt idx := cRing D hT ha0 hK sh ⟨idx % sk.K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    dirE (earFace e) =
      {(sAt (sk.i2f.getD rep 0), sAt fm),
       (sAt fm, sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0)),
       (sAt (sk.i2f.getD ((rep + 1) % sk.Kp) 0), sAt (sk.i2f.getD rep 0))}
  hEar_inj : Function.Injective earFace

/-! ## Section 4: Direct `D3CleanCoreAlign → SkelS3CoreAlign` Bridge -/

/-- Exact ring shift cancellation matching `D3CleanCoreAlign`'s `dpShift` indexing. -/
theorem cRing_dpShift_cancel
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (fu0 skShift idx : Nat) :
    let hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    cRing D hT ha0 hK (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.dpShift K fu0 skShift false)
      ⟨(idx + K - fu0 % K) % K, Nat.mod_lt _ hKPos⟩ =
    cRing D hT ha0 hK skShift ⟨idx % K, Nat.mod_lt _ hKPos⟩ := by
  intro hKPos
  have hMod : (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.dpShift K fu0 skShift false + (idx + K - fu0 % K) % K) % K =
      (skShift + idx) % K := by
    unfold DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.dpShift
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have hfr : fu0 % K < K := Nat.mod_lt fu0 hKPos
    calc (skShift + fu0 + (idx + K - fu0 % K)) % K
        = (skShift + idx + K + K * (fu0 / K)) % K := by
            congr 1; have := Nat.div_add_mod fu0 K; omega
      _ = (skShift + idx + K) % K := Nat.add_mul_mod_self_left _ _ _
      _ = (skShift + idx) % K := Nat.add_mod_right _ _
  unfold cRing
  simp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellRing,
    DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx, Bool.false_eq_true, ↓reduceIte, hMod,
    Nat.add_mod_mod]

/-- Direct zero-sorry bridge from any `PartitionTree.CoverIso.D3CleanCoreAlign`
(constructed via `PartitionTree.D3Align.d3CleanCoreAlign_of_catalog_coreSig`) to `SkelS3CoreAlign`,
when `sk: SkelS3` shares the geometric fields of `sk301: Skel301`. -/
def d3CleanCoreAlign_to_skelS3CoreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (sk301 : DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline.Skel301) (modeId : Nat)
    (hK301 : shellCount D = sk301.K) (skShift : Nat)
    (hWF301 : DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.checkSkel301D3WF sk301 modeId = true)
    (c3 : D3CleanCoreAlign D hT ha0 sk301 modeId hK301 skShift hWF301)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hK : sk.K = sk301.K) (hKp : sk.Kp = sk301.Kp) (hd : sk.d = sk301.d)
    (hI2f : sk.i2f = sk301.i2f) (hEars : sk.ears = sk301.ears)
    (hDDD : sk.dddEdgeNbrs = sk301.dddEdgeNbrs) (hSDD : sk.sddEdgeNbrs = sk301.sddEdgeNbrs)
    (hDSS : sk.dssDeep = sk301.dssDeep)
    (hDDDInj : Function.Injective c3.dddFace) :
    SkelS3CoreAlign D hT ha0 sk (hK.symm ▸ hK301) skShift hWF := by
  have hdPos : 0 < sk.d := by
    have := (DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso.skel301D3Props_of_wf hWF301).hd; omega
  have hKPos : 0 < sk301.K := hK301 ▸ shellCount_pos_of_residual D hT
  have hRingEq (idx : Nat) :
      cRing D hT ha0 hK301
        (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.dpShift sk301.K (DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.earFu0 sk301 modeId) skShift false)
        ⟨(idx + sk301.K - DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.earFu0 sk301 modeId % sk301.K) % sk301.K, Nat.mod_lt _ hKPos⟩ =
      cRing D hT ha0 (hK.symm ▸ hK301) skShift
        ⟨idx % sk.K, Nat.mod_lt _ (by omega)⟩ := by
    rw [cRing_dpShift_cancel D hT ha0 hK301 (DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.earFu0 sk301 modeId) skShift idx]
    have hGen : ∀ (K1 K2 : Nat) (h1 : shellCount D = K1) (heq : K1 = K2)
        (hP1 : 0 < K1) (hP2 : 0 < K2),
        cRing D hT ha0 h1 skShift ⟨idx % K1, Nat.mod_lt _ hP1⟩ =
        cRing D hT ha0 (heq.symm ▸ h1) skShift ⟨idx % K2, Nat.mod_lt _ hP2⟩ := by
      rintro K1 _ h1 rfl _ _; rfl
    exact hGen sk301.K sk.K hK301 hK.symm hKPos (by omega)
  exact
    { hdPos := hdPos
      deepBij := (finCongr hd).trans c3.deepBij
      dddFace := fun j => c3.dddFace (j.cast (congrArg Array.size hDDD))
      sddFace := fun i j => c3.sddFace (i.cast hK) (j.cast (by rw [hSDD]; rfl))
      dssFace := fun u => c3.dssFace (u.cast hKp)
      earFace := fun e => c3.earFace (e.cast (congrArg Array.size hEars))
      hDDD_dir := fun j => by
        have h := c3.hDDD_dir (j.cast (congrArg Array.size hDDD))
        simpa [hDDD, hd] using h
      hDDD_inj := fun j1 j2 h => by
        have hv := congrArg Fin.val (hDDDInj h); simp only [Fin.val_cast] at hv; exact Fin.ext hv
      hSDD_dir := fun i j => by
        have h := c3.hSDD_dir (i.cast hK) (j.cast (by rw [hSDD]; rfl))
        have hR := hRingEq i.val
        have hiFin : (⟨i.val % sk.K, Nat.mod_lt _ (by omega)⟩ : Fin sk.K) = i :=
          Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [hiFin] at hR
        simpa [hSDD, hd, hR] using h
      hSDD_inj := fun i1 i2 j1 j2 h => by
        have ⟨hi, hj⟩ := c3.hSDD_inj _ _ _ _ h
        have hvi := congrArg Fin.val hi; simp only [Fin.val_cast] at hvi
        exact ⟨Fin.ext hvi, hj⟩
      hDSS_dir := fun u => by
        have h := c3.hDSS_dir (u.cast hKp)
        simpa [hI2f, hDSS, hKp, hd, hRingEq] using h
      hDSS_inj := fun u1 u2 h => by
        have hv := congrArg Fin.val (c3.hDSS_inj h); simp only [Fin.val_cast] at hv; exact Fin.ext hv
      hEar_dir := fun e => by
        have h := c3.hEar_dir (e.cast (congrArg Array.size hEars))
        simpa [hEars, hI2f, hKp, hRingEq] using h
      hEar_inj := fun e1 e2 h => by
        have hv := congrArg Fin.val (c3.hEar_inj h); simp only [Fin.val_cast] at hv; exact Fin.ext hv }

/-! ## Section 5: Fixed Engine-3 Bundle Closure & `PartitionTree.TreeDispatch` Plug-In API -/

/-- Exact `DPPart00..07` Engine-3 (`cSS = 1`, `7` bundles, `120` active leaves, `157`
`(leaf, sid)` pairs, incl. `pt = 59`) checker using `checkK3Schema3BundleFixedWithMemo`
(`earCarryG:= if t == 1 then gFu else 0`). -/
def checkDPEng3FixedBundles (skelData : Array Int) : Bool :=
  match decodeSkelBankS3 skelData with
  | none => false
  | some sb =>
    let pairs : List (Array Payload × Nat × Nat) :=
      [(DPPart01.payloads, 6, 62), (DPPart03.payloads, 8, 57),
       (DPPart04.payloads, 6, 58), (DPPart04.payloads, 7, 60),
       (DPPart04.payloads, 8, 63), (DPPart05.payloads, 8, 59),
       (DPPart07.payloads, 9, 61)]
    let rec go (xs : List (Array Payload × Nat × Nat)) (memo : K2Memo) : Bool :=
      match xs with
      | [] => true
      | (pls, li, pi) :: rest =>
        match pls[li]?.bind (·.decode), PartitionTree.ptreePayloads[pi]?.bind (·.decode) with
        | some dp, some pt =>
          match checkK3Schema3BundleFixedWithMemo dp pt sb memo with
          | none => false
          | some (_, _, memo') => go rest memo'
        | _, _ => false
    go pairs (NativeKernel.VoronoiK2.K2Memo.empty 4096)

/-- Top-level Engine-3 (`120/120` leaves, `7/7` bundles, incl. `pt = 59`) bundle exclusion
theorem bound DIRECTLY to `checkK3Schema3BundleFixedWithMemo`. -/
theorem checkK3Schema3BundleFixed_engine3_excluded_of_align
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (hK2 : VoronoiK2OnlineUbSound)
    {dpData ptreeData : Array Int}
    {skelBank : K2Map (Array Int) SkelS3}
    {memo0 memoFin : K2Memo} {tolOrd tolCut : Int} {pi nChk : Nat}
    (hm0 : NKK2MemoSound 218039432 1000000000 memo0)
    (hChk : checkK3Schema3BundleFixedWithMemo dpData ptreeData skelBank memo0 tolOrd tolCut =
      some (pi, nChk, memoFin))
    {bun : DPBundleS3} {ptb : NativeKernel.VoronoiK3.PartitionTreeBundle}
    {obs : List NativeKernel.VoronoiK3.LeafObligation}
    (hBun : decodeDPBundleS3 dpData = some bun)
    (hPtb : NativeKernel.VoronoiK3.decodePartitionTreeBundle ptreeData = some ptb)
    (hVal : NativeKernel.VoronoiK3.validatePartitionTree ptb.dom ptb.nLeaves ptb.tree = some obs)
    (hK3 : 3 ≤ ptb.dom.K) (hGMaxB : ptb.dom.gMax < 2 ^ 16)
    {ob : NativeKernel.VoronoiK3.LeafObligation} (hob : ob ∈ obs)
    {lid : Nat} (hkind : ob.kind = .active lid)
    {lf : DPLeafS3}
    (hLf : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
      m.insert #[Int.ofNat lf'.leafId] lf')
      (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid] = some lf)
    {sid : Nat} (hsid : sid ∈ ob.sids)
    {sk : SkelS3} {skMeta : SkelMeta}
    (hSkFind : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
      Int.ofNat ptb.dom.cSS, Int.ofNat sid] = some sk)
    (hEar : sk.cSS = 1) (hSkK : sk.K = ptb.dom.K) (hSkWF : checkSkelS3WF sk = true)
    (hH : sk.hShell = skMeta.hShell)
    (hEarM : sk.cSS = 1 → ∀ fm, sk.ears.any (fun (_, m) => m == fm) = true → fm ∈ skMeta.earTips)
    (hExclLen : ∀ w ∈ (compileConstraintsS3 ptb.dom sk sid ob.constraints).exclWords, w.length = ptb.dom.K)
    (hAllModes : ∀ (r1 r2 : DPTableRefS3), r1 ∈ lf.refs.toList → r2 ∈ lf.refs.toList →
      (bun.baseTables.getD r1.bid default).modeId = (bun.baseTables.getD r2.bid default).modeId)
    (hMode45 : ∀ r ∈ lf.refs.toList,
      (bun.baseTables.getD r.bid default).modeId = 4 ∨
      (bun.baseTables.getD r.bid default).modeId = 5)
    {word : List Nat} (hWSumPos : 0 < word.sum)
    (hEarFmWordPos : ∀ mode0, mode0 = 4 ∨ mode0 = 5 →
      1 ≤ (rotateWordLeft (mkSkelMetaS3 sk mode0).fu word).getD 1 0)
    (hwin : wordInObligation (ofNKDomainSpec ptb.dom) skMeta sid word (ofNKLeafObligation ob) = true)
    (mirror : Bool)
    (hAlign : ∀ (modeId : Nat) (path : Nat → Nat × Nat),
      let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
      (∀ t, path t ∈ statesForModeS3 true modeId ptb.dom.gMax) →
      (∀ t < sk.K, (path t).1 = execWord.getD t 0) →
      (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId ptb.dom.gMax (path t)) →
      SkelS3CoverAlignE3 D hT ha0 sk modeId ptb.dom.gMax true execWord path mirror) :
    False := by
  have hKPos : 0 < ptb.dom.K := by omega
  obtain ⟨_, hWLen, _, hWMax, _, _, _, _⟩ := wordInObligation_props hwin
  have hWLenD : word.length = ptb.dom.K := by simpa [ofNKDomainSpec] using hWLen
  have hWLe : ∀ i < ptb.dom.K, word.getD i 0 ≤ ptb.dom.gMax := fun i hi => by
    have hlt : i < word.length := by omega
    exact of_decide_eq_true (List.all_eq_true.mp hWMax _ (by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt))
  have hResolveInv : ∀ (btUniv : Array (Array V301 × Array E301 × Array V301))
      (P : BndTableS3 → Prop) (refs : List DPTableRefS3)
      (a0 a1 : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
        NativeKernel.VoronoiK3.MotherPriceTable)),
      (∀ r ∈ a0, P r.1) →
      (∀ ref ∈ refs, ∀ pa' lxa' lea' p1a' p2a',
        let bt := bun.baseTables.getD ref.bid default
        let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
        P (mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a')) →
      forIn (m := Option) refs a0 (fun ref res => do
        if bun.baseTables.size ≤ ref.bid then none
        else
          let bt := bun.baseTables.getD ref.bid default
          let (Vu, Eu, Ou) := btUniv.getD ref.bid (#[], #[], #[])
          let pa' ← NativeKernel.VoronoiK3.applySparseDelta bt.p ref.sp
          let lxa' ← NativeKernel.VoronoiK3.applySparseDelta bt.lx ref.slx
          let lea' ← NativeKernel.VoronoiK3.applySparseDelta bt.le ref.sle
          let p1a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p1 ref.sp1
          let p2a' ← NativeKernel.VoronoiK3.applySparseDelta bt.p2 ref.sp2
          let tb := mkBndTableS3 bun.den (bt.L + ref.dL) bt.modeId Vu Eu Ou pa' lxa' lea' p1a' p2a'
          let mt : NativeKernel.VoronoiK3.MotherPriceTable := ⟨bt.L, bt.p, bt.lx, bt.le, bt.p1, bt.p2, #[]⟩
          let df : NativeKernel.VoronoiK3.PriceTableDiff := ⟨ref.dL, ref.sp, ref.slx, ref.sle, ref.sp1, ref.sp2, []⟩
          pure (ForInStep.yield (res ++ [(tb, ref.bid, df, mt)]))) = some a1 →
      (∀ r ∈ a1, P r.1) ∧ (a0 ≠ [] ∨ refs ≠ [] → a1 ≠ []) := by
    intro btUniv P refs; induction refs with
    | nil =>
      intro a0 a1 h0 _ h
      simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨h0, fun hne => hne.resolve_right (by simp)⟩
    | cons ref rs ih =>
      intro a0 a1 h0 hRef h
      simp only [List.forIn_cons, Bind.bind, Option.bind] at h
      by_cases hsz : bun.baseTables.size ≤ ref.bid
      · simp only [hsz, ↓reduceIte] at h; cases h
      · simp only [hsz, ↓reduceIte] at h
        cases hp : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p ref.sp with
        | none => rw [hp] at h; cases h
        | some pa' => rw [hp] at h; dsimp only at h; cases hlx : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).lx ref.slx with
          | none => rw [hlx] at h; cases h
          | some lxa' => rw [hlx] at h; dsimp only at h; cases hle : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).le ref.sle with
            | none => rw [hle] at h; cases h
            | some lea' => rw [hle] at h; dsimp only at h; cases hp1 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p1 ref.sp1 with
              | none => rw [hp1] at h; cases h
              | some p1a' => rw [hp1] at h; dsimp only at h; cases hp2 : NativeKernel.VoronoiK3.applySparseDelta (bun.baseTables.getD ref.bid default).p2 ref.sp2 with
                | none => rw [hp2] at h; cases h
                | some p2a' =>
                  rw [hp2] at h; dsimp only at h
                  have hNext := ih _ a1 (fun r hr => by
                    rcases List.mem_append.mp hr with hl | hrr
                    · exact h0 r hl
                    · rcases List.mem_singleton.mp hrr with rfl
                      exact hRef ref List.mem_cons_self pa' lxa' lea' p1a' p2a')
                    (fun rf hrf => hRef rf (List.mem_cons_of_mem _ hrf)) h
                  exact ⟨hNext.1, fun _ => hNext.2 (Or.inl (by simp))⟩
  unfold checkK3Schema3BundleFixedWithMemo at hChk
  simp only [hBun, hPtb, Bind.bind, Option.bind] at hChk
  by_cases hHdr : (bun.nTarget != ptb.dom.nTarget || bun.B != ptb.dom.B ||
      bun.K != ptb.dom.K || bun.d != ptb.dom.d || bun.gMax != ptb.dom.gMax ||
      bun.cSS != ptb.dom.cSS || bun.uNum != 218039432 || bun.uDen != 1000000000 ||
      bun.den ≤ 0) = true
  · simp only [hHdr, ↓reduceIte] at hChk; cases hChk
  · simp only [hHdr, Bool.false_eq_true, ↓reduceIte, hVal] at hChk
    have hHdrP : bun.uNum = 218039432 ∧ bun.uDen = 1000000000 ∧ 0 < bun.den := by
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_le] at hHdr
      exact ⟨hHdr.1.1.2, hHdr.1.2, hHdr.2⟩
    cases hBtLoop : (forIn (m := Option) bun.baseTables
        (#[] : Array (Array V301 × Array E301 × Array V301)) _) with
    | none => rw [hBtLoop] at hChk; cases hChk
    | some btUniv =>
      rw [hBtLoop] at hChk; dsimp only at hChk
      cases hObsLoop : (forIn (m := Option) obs (memo0, 0) _) with
      | none => rw [hObsLoop] at hChk; cases hChk
      | some finPair =>
        have hMemoOne : ∀ {sk' : SkelS3} {sd : Nat} {ob' : NativeKernel.VoronoiK3.LeafObligation}
            {res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)} {mA mO : K2Memo} {ok : Bool},
            NKK2MemoSound 218039432 1000000000 mA →
            checkOneLeafSidS3Fixed bun ptb.dom sk' sd ob' res' mA tolOrd tolCut = some (ok, mO) →
            NKK2MemoSound 218039432 1000000000 mO := by
          intro sk' sd ob' res' mA mO ok hmA h
          unfold checkOneLeafSidS3Fixed at h
          by_cases hct : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).contradiction = true
          · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
          · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h
            cases hEar : (sk'.cSS == 1)
            · simp only [hEar, Bool.not_false, ↓reduceIte] at h
              unfold checkOneLeafSidS3 at h
              simp only [hct, hEar, Bool.false_eq_true, Bool.false_and, Bool.not_false,
                Bool.true_and, ↓reduceIte] at h
              by_cases hg2 : ((ptb.dom.regime == .all) && ((res'.head?.map (·.1.modeId)).getD 4 != 4)) = true
              · simp only [hg2, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
              · simp only [hg2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
                cases hp : evalPoolOnlineS3 _ bun.uNum bun.uDen mA tolOrd tolCut with
                | none => rw [hp] at h; cases h
                | some pr =>
                  rcases pr with ⟨_, _, m1⟩; rw [hp] at h; dsimp only at h
                  have hm1 := (evalPoolOnlineS3_sound hK2 hHdrP.1 hHdrP.2.1 (by rwa [hHdrP.1, hHdrP.2.1]) hp).1
                  rw [hHdrP.1, hHdrP.2.1] at hm1
                  cases hwi : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).wordIn with
                  | some _ =>
                    simp only [hwi, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                  | none =>
                    simp only [hwi] at h
                    by_cases hcp : NativeKernel.VoronoiK3.checkExclCaps (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).exclWords ob'.k5ExclWords = true
                    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                    · simp only [hcp, Bool.not_false, ↓reduceIte] at h; cases h
            · simp only [hEar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hg1 : (((res'.head?.map (·.1.modeId)).getD 4 == 6) && ptb.dom.regime != .bh) = true
              · simp only [hg1, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
              · simp only [hg1, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind] at h
                cases hp : evalPoolOnlineS3 _ bun.uNum bun.uDen mA tolOrd tolCut with
                | none => rw [hp] at h; cases h
                | some pr =>
                  rcases pr with ⟨_, _, m1⟩; rw [hp] at h; dsimp only at h
                  have hm1 := (evalPoolOnlineS3_sound hK2 hHdrP.1 hHdrP.2.1 (by rwa [hHdrP.1, hHdrP.2.1]) hp).1
                  rw [hHdrP.1, hHdrP.2.1] at hm1
                  cases hwi : (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).wordIn with
                  | some _ =>
                    simp only [hwi, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hmA
                  | none =>
                    simp only [hwi] at h
                    by_cases hcp : NativeKernel.VoronoiK3.checkExclCaps (compileConstraintsS3 ptb.dom sk' sd ob'.constraints).exclWords ob'.k5ExclWords = true
                    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ hm1
                    · simp only [hcp, Bool.not_false, ↓reduceIte] at h; cases h
        have hSidEx : ∀ (x' : NativeKernel.VoronoiK3.LeafObligation)
            (res' : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
              NativeKernel.VoronoiK3.MotherPriceTable)) (L : List Nat) (mA mB : K2Memo),
            NKK2MemoSound 218039432 1000000000 mA →
            forIn (m := Option) L mA (fun sid' m => do
              let sk' ← skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
                Int.ofNat ptb.dom.cSS, Int.ofNat sid']
              let (ok, m') ← checkOneLeafSidS3Fixed bun ptb.dom sk' sid' x' res' m tolOrd tolCut
              if !ok then none else pure (ForInStep.yield m')) = some mB →
            NKK2MemoSound 218039432 1000000000 mB ∧
            (∀ sd ∈ L, ∀ sk', skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d,
              Int.ofNat ptb.dom.cSS, Int.ofNat sd] = some sk' →
              ∃ mIn mOut, NKK2MemoSound 218039432 1000000000 mIn ∧
                checkOneLeafSidS3Fixed bun ptb.dom sk' sd x' res' mIn tolOrd tolCut = some (true, mOut)) := by
          intro x' res' L; induction L with
          | nil => intro mA mB hmA hF; simp only [List.forIn_nil, Option.pure_def, Option.some.injEq] at hF; subst hF; exact ⟨hmA, fun _ h => by cases h⟩
          | cons sd _ ihS =>
            intro mA mB hmA hF; simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hsk' : skelBank.find? #[Int.ofNat ptb.dom.K, Int.ofNat ptb.dom.d, Int.ofNat ptb.dom.cSS, Int.ofNat sd] with
            | none => rw [hsk'] at hF; cases hF
            | some sk' =>
              rw [hsk'] at hF; dsimp only at hF
              cases hc : checkOneLeafSidS3Fixed bun ptb.dom sk' sd x' res' mA tolOrd tolCut with
              | none => rw [hc] at hF; cases hF
              | some okm =>
                rcases okm with ⟨ok, mOut⟩; rw [hc] at hF; cases ok
                · simp at hF
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
                  have hRec := ihS mOut mB (hMemoOne hmA hc) hF
                  exact ⟨hRec.1, fun s2 hmem sk2 hsk2 => by
                    rcases List.mem_cons.mp hmem with rfl | hr
                    · rw [hsk'] at hsk2; cases hsk2; exact ⟨mA, mOut, hmA, hc⟩
                    · exact hRec.2 s2 hr sk2 hsk2⟩
        have hForEach : ∀ (L : List NativeKernel.VoronoiK3.LeafObligation) (s0 s1 : K2Memo × Nat)
            (f : NativeKernel.VoronoiK3.LeafObligation → K2Memo × Nat → Option (ForInStep (K2Memo × Nat))),
            (∀ x s fs, NKK2MemoSound 218039432 1000000000 s.1 → f x s = some fs →
              ∃ s', fs = ForInStep.yield s' ∧ NKK2MemoSound 218039432 1000000000 s'.1 ∧
                (x = ob → ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
                  (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4) ∧
                  ((resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨ (resolved.head?.map (·.1.modeId)).getD 4 = 5) ∧
                  NKK2MemoSound 218039432 1000000000 mIn ∧
                  checkOneLeafSidS3Fixed bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut))) →
            NKK2MemoSound 218039432 1000000000 s0.1 →
            forIn L s0 f = some s1 →
            ob ∈ L →
            ∃ resolved mIn mOut, resolved ≠ [] ∧ (∀ r ∈ resolved, r.1.den = bun.den) ∧
              (∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4) ∧
              ((resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨ (resolved.head?.map (·.1.modeId)).getD 4 = 5) ∧
              NKK2MemoSound 218039432 1000000000 mIn ∧
              checkOneLeafSidS3Fixed bun ptb.dom sk sid ob resolved mIn tolOrd tolCut = some (true, mOut) := by
          intro L; induction L with
          | nil => intro _ _ _ _ _ _ h; cases h
          | cons x xs ih =>
            intro s0 s1 f hSt hm hF hM
            simp only [List.forIn_cons, Bind.bind, Option.bind] at hF
            cases hfx : f x s0 with
            | none => rw [hfx] at hF; cases hF
            | some fs =>
              obtain ⟨s', rfl, hm', hOb⟩ := hSt x s0 fs hm hfx
              rw [hfx] at hF; dsimp only at hF
              rcases List.mem_cons.mp hM with rfl | hr
              · exact hOb rfl
              · exact ih s' s1 f hSt hm' hF hr
        have hRes := hForEach obs (memo0, 0) finPair _ (fun x s fs hm hs => by
          by_cases hx : x = ob
          · subst hx
            simp only [hkind, hLf] at hs
            by_cases hEmpty : (lf.refs.isEmpty || 3 < lf.refs.size) = true
            · simp only [hEmpty, ↓reduceIte] at hs; cases hs
            · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
              have hRefNE : lf.refs.toList ≠ [] := fun hn => by
                have hsz : lf.refs.size = 0 := by simpa [Array.length_toList] using congrArg List.length hn
                simp [Array.isEmpty, hsz] at hEmpty
              cases hR : forIn (m := Option) lf.refs [] _ with
              | none => rw [hR] at hs; cases hs
              | some resolved =>
                rw [hR] at hs; dsimp only at hs
                rw [← Array.forIn_toList] at hR
                obtain ⟨hDenR, hNEf⟩ := hResolveInv btUniv (fun tb => tb.den = bun.den)
                  lf.refs.toList [] resolved (by simp) (fun _ _ _ _ _ _ _ => rfl) hR
                have hResNE := hNEf (Or.inr hRefNE)
                have hAllM : ∀ r ∈ resolved, r.1.modeId = (resolved.head?.map (·.1.modeId)).getD 4 := by
                  cases hRL : lf.refs.toList with
                  | nil => exact absurd hRL hRefNE
                  | cons hd _ =>
                    have hM := (hResolveInv btUniv (fun tb => tb.modeId = (bun.baseTables.getD hd.bid default).modeId)
                      lf.refs.toList [] resolved (by simp)
                      (fun rf hrf _ _ _ _ _ => hAllModes rf hd hrf (hRL ▸ List.mem_cons_self)) hR).1
                    intro r hr; rw [hM r hr]
                    cases hResC : resolved with
                    | nil => exact absurd hResC hResNE
                    | cons r0 _ => simpa using (hM r0 (hResC ▸ List.mem_cons_self)).symm
                have hM45 : (resolved.head?.map (·.1.modeId)).getD 4 = 4 ∨
                    (resolved.head?.map (·.1.modeId)).getD 4 = 5 := by
                  cases hRL : lf.refs.toList with
                  | nil => exact absurd hRL hRefNE
                  | cons hd _ =>
                    have hM := (hResolveInv btUniv (fun tb => tb.modeId = (bun.baseTables.getD hd.bid default).modeId)
                      lf.refs.toList [] resolved (by simp)
                      (fun rf hrf _ _ _ _ _ => hAllModes rf hd hrf (hRL ▸ List.mem_cons_self)) hR).1
                    cases hResC : resolved with
                    | nil => exact absurd hResC hResNE
                    | cons r0 _ =>
                      simpa [hM r0 (hResC ▸ List.mem_cons_self)] using hMode45 hd (hRL ▸ List.mem_cons_self)
                cases hSid : forIn (m := Option) x.sids s.1 _ with
                | none => rw [hSid] at hs; cases hs
                | some mNext =>
                  rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                  obtain ⟨hmN, hHit⟩ := hSidEx x resolved x.sids s.1 mNext hm hSid
                  exact ⟨(mNext, s.2 + 1), rfl, hmN, fun _ =>
                    let ⟨mi, mo, hmi, hco⟩ := hHit sid hsid sk hSkFind
                    ⟨resolved, mi, mo, hResNE, hDenR, hAllM, hM45, hmi, hco⟩⟩
          · cases hk : x.kind with
            | empty | cand | k5 =>
              simp only [hk, Option.pure_def, Option.some.injEq] at hs; subst hs
              exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
            | active lid' =>
              simp only [hk] at hs
              cases hlf' : (bun.leaves.foldl (fun (m : K2Map (Array Int) DPLeafS3) lf' =>
                  m.insert #[Int.ofNat lf'.leafId] lf')
                  (K2Map.empty (max 32 (bun.leaves.size * 2)))).find? #[Int.ofNat lid'] with
              | none =>
                simp only [hlf', Option.pure_def, Option.some.injEq] at hs; subst hs
                exact ⟨s, rfl, hm, fun heq => absurd heq hx⟩
              | some lf' =>
                simp only [hlf'] at hs
                by_cases hEmpty : (lf'.refs.isEmpty || 3 < lf'.refs.size) = true
                · simp only [hEmpty, ↓reduceIte] at hs; cases hs
                · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hs
                  cases hR : forIn (m := Option) lf'.refs [] _ with
                  | none => rw [hR] at hs; cases hs
                  | some res' =>
                    rw [hR] at hs; dsimp only at hs
                    cases hSid : forIn (m := Option) x.sids s.1 _ with
                    | none => rw [hSid] at hs; cases hs
                    | some mNext =>
                      rw [hSid] at hs; simp only [Option.pure_def, Option.some.injEq] at hs; subst hs
                      exact ⟨(mNext, s.2 + 1), rfl, (hSidEx x res' x.sids s.1 mNext hm hSid).1, fun heq => absurd heq hx⟩) hm0 hObsLoop hob
        obtain ⟨resolved, mIn, mOut, hResNE, hDenR, hAllM, hM45, hmIn, hOneChk⟩ := hRes
        have hOut := checkOneLeafSidS3Fixed_bound_sound hK2 hHdrP.1 hHdrP.2.1 hHdrP.2.2 hK3 hGMaxB
          hEar hSkK hSkWF hResNE hDenR hAllM hM45 (by rwa [hHdrP.1, hHdrP.2.1]) hOneChk hH hEarM hExclLen hwin
        exact schema3BoundOutcome_engine3_excluded_of_align D hT ha0 hK3 hSkK hGMaxB hSkWF hWLenD hWSumPos hWLe
          hEarFmWordPos hOut.2 mirror hAlign

/-- Clean minimal residual hypothesis reducing ALL `1,039/1,039` Schema-3 DP leaves
(`919` Engine-0 + `120` Engine-3) to table-free `SkelS3CoverAlign` / `SkelS3CoverAlignE3`. -/
abbrev K3TreeSchema3AlignHyp : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    (_bun : DPBundleS3) (dom : NativeKernel.VoronoiK3.DomainSpec)
    (sk : SkelS3) (_sid : Nat) (word : List Nat) (mirror : Bool),
    3 ≤ dom.K → sk.K = dom.K → checkSkelS3WF sk = true →
    (sk.cSS = 0 →
      ∀ (modeId : Nat) (isZMode : Bool) (path : Nat → Nat × Nat),
        (∀ t, path t ∈ statesForModeS3 isZMode modeId dom.gMax) →
        (∀ t < sk.K, (path t).1 = word.getD t 0) →
        (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 isZMode modeId dom.gMax (path t)) →
        Nonempty (SkelS3CoverAlign D hT ha0 sk modeId dom.gMax isZMode word path mirror)) ∧
    (sk.cSS = 1 →
      ∀ (modeId : Nat) (path : Nat → Nat × Nat),
        let execWord := rotateWordLeft (mkSkelMetaS3 sk modeId).fu word
        (∀ t, path t ∈ statesForModeS3 true modeId dom.gMax) →
        (∀ t < sk.K, (path t).1 = execWord.getD t 0) →
        (∀ t, path ((t + 1) % sk.K) ∈ nextStatesS3 true modeId dom.gMax (path t)) →
        Nonempty (SkelS3CoverAlignE3 D hT ha0 sk modeId dom.gMax true execWord path mirror))

/-- Direct `PartitionTree.TreeDispatch` plug-in for all `919` Engine-0 leaves from `K3TreeSchema3AlignHyp`. -/
theorem schema3Engine0_excluded_of_alignHyp
    (hAlign : K3TreeSchema3AlignHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    (hSkWF : checkSkelS3WF sk = true) (hCSS0 : sk.cSS = 0)
    (hWLen : word.length = dom.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax)
    (hBHPos : dom.regime = .bh → ∀ i < dom.K, 1 ≤ word.getD i 0)
    (outcome : Schema3BoundOutcome bun dom sk sid word resolved)
    (mirror : Bool) : False :=
  schema3BoundOutcome_engine0_excluded_of_align D hT ha0 hK3 hSkK hGMaxB hWLen hWSum hWLe hBHPos
    outcome mirror (fun modeId isZMode path h1 h2 h3 =>
      Classical.choice ((hAlign D hT ha0 bun dom sk sid word mirror hK3 hSkK hSkWF).1 hCSS0 modeId isZMode path h1 h2 h3))

/-- Unified Engine-3 exclusion theorem (`120/120` leaves, incl. `pt = 59`) from `K3TreeSchema3AlignHyp`. -/
theorem schema3Engine3_excluded_of_alignHyp
    (hAlign : K3TreeSchema3AlignHyp)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (ha0 : attachedLeafCount D = 0)
    {bun : DPBundleS3} {dom : NativeKernel.VoronoiK3.DomainSpec}
    {sk : SkelS3} {sid : Nat} {word : List Nat}
    {resolved : List (BndTableS3 × Nat × NativeKernel.VoronoiK3.PriceTableDiff ×
      NativeKernel.VoronoiK3.MotherPriceTable)}
    (hK3 : 3 ≤ dom.K) (hSkK : sk.K = dom.K) (hGMaxB : dom.gMax < 2 ^ 16)
    (hSkWF : checkSkelS3WF sk = true) (hCSS1 : sk.cSS = 1)
    (hWLen : word.length = dom.K) (hWSum : 0 < word.sum)
    (hWLe : ∀ i < dom.K, word.getD i 0 ≤ dom.gMax)
    (hEarFmWordPos : ∀ mode0, mode0 = 4 ∨ mode0 = 5 →
      1 ≤ (rotateWordLeft (mkSkelMetaS3 sk mode0).fu word).getD 1 0)
    (outcome : Schema3Engine3BoundOutcome bun dom sk sid word resolved)
    (mirror : Bool) : False :=
  schema3BoundOutcome_engine3_excluded_of_align D hT ha0 hK3 hSkK hGMaxB hSkWF hWLen hWSum hWLe
    hEarFmWordPos outcome mirror (fun modeId path h1 h2 h3 =>
      Classical.choice ((hAlign D hT ha0 bun dom sk sid word mirror hK3 hSkK hSkWF).2 hCSS1 modeId path h1 h2 h3))

end

end DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
