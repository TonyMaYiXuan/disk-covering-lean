module

public import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
public import DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring
public import DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
public import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public meta import DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
public meta import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
meta import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds

/-!
Geometric glue layer connecting `CyclicDP.WitnessTables` (`k3Weighted` + `k3Tree` + `K5`),
the `K3*Wire` builders, and `Frontend.GeometricBounds` / `Frontend.OverflowBounds` to
`CyclicDP.Dispatch.K3D1DispatchSlice`:

1. **Real-Data `CyclicDP` (`45/45`) & `d3GBoundsGroups` (`4/4`) Verification + Routing**:
   - `d3GBoundsGroups_match_real_ok`: verifies all `4` `d3GBoundsGroups` (`17` bundles:
     `[35,11,21,36]`, `[23,38,2,3,14]`, `[30,18,43,8,31,44]`, `[20,10]`) match their real
     decoded `K301FullCert` (`B, K, d = 3, nSkels = 1, gmc = gMaxReq, isTip, gBounds`,
     and every `gBounds` position is `< grp.isTip.length`).
   - `cyclicDP_clean_noOrd00_flags_ok` and `cyclicDP_singleCap_excised_flags_ok`: verifies
     exact `psiMode`, `noOrd00`, `ears = #[]`, and `gBounds` flags across all `45/45` bundles
     (notably `noOrd00 ≠ 0` occurs ONLY in `md[19]` `si ∈ {9,10,19,20}` and `md[78,136]`
     `si ∈ {15,16,25,26,27}`; all `34/34` `cleanOrd` and `5/5` `singleCap` bundles have
     `psiMode = 0`; `singleCap` has `ears = #[]`, `noOrd00 = 0`, `gBounds = []`).
   - `k3Weighted_gBounds_select_of_group`: selects a matching `gBounds` bundle/cert directly
     from `d3GBoundsGroups` for any `canonicalDihedralWord`.
2. **`k3Weighted` `Skel301*Match` Builders & `k3WeightedGeometricGlue_of_cover`**:
   - Wires `buildSkel301CleanMatch_of_cover`, `buildSkel301CapMatch_of_cover`, and
     `singleEar_oooBoundaryEdges_eq_of_cover` (backed by
     `Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`) into
     `CyclicDP.WitnessTables.K3WeightedGeoRow` and exports `k3WeightedGeometricGlue_of_cover`.
3. **Real-Data `PartitionTree` (`64/64`), `md[128]` `84/84` Coverage, & Leaf Localization**:
   - `md128_f1_bh_g4_covers_all84_ok` / `md128_f1_z_g4_covers_all84_ok`: proves `[50,51,52]`
     (`bhOnly`, `gMax = 4`, avoiding `pi = 47`) and `[53,55,56]` (`zOnly`, `gMax = 4`) cover
     all `84/84` length-`9` `{3, 4}` `hShell` arrays with three `4`s.
   - `md128_f1_bh_hCat_of_3fours` / `md128_f1_z_hCat_of_3fours`: discharges `hCat` (and avoids
     `pi = 47` / `hGMax47` completely!) for any such `D` in `md[128]`.
   - `ptree_sid_coverage_ok`: verifies distinct `sid` union coverage across `md[25,66,70,19,128]`.
   - `ptree_cand_and_k5_localization_ok`: proves `.cand` leaves occur ONLY in
     `[0,1,3,4,5,6,7,8,9,11,42,43,46,58]` (`md[25,70,26]`) and `.k5` leaves occur ONLY in
     `[6,8,27,28,31,34,35,37,38]` (`md[25,66]`), discharging `hCand` vacuously on `50/64`
     bundles and `hK5` vacuously on `55/64` bundles.
4. **`k3Tree` Witness Builders & `k3TreeGeometricGlue_of_cover`**:
   - Exports `ptActivePhysLeaf_of_k3Guards`, `nativeCandDischarge_of_findCand21`,
     `globalOracleK5_of_hermitianK1_global`, `globalOracleK5_of_hermitianIso_global`,
     `globalOracleK5_of_schurK1_global`, and `k3TreeGeometricGlue_of_cover`.
5. **`k3D1DispatchSlice_final`**:
   - Plugs `k3WeightedGeometricGlue_of_cover` and `k3TreeGeometricGlue_of_cover` into
     `CyclicDP.WitnessTables.k3D1DispatchSlice_concrete`, parameterized over the downstream
     hypotheses discharged in `DiskCovering.N30.Lower.Residual.Complete`.
-/

namespace DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (MatchesCandidateLeaf)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.Bridges.CyclicDPOnline
  (K301FullCert Skel301 V301 decodeK301FullCert mkSkelMeta301)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier (LeafObligation PhysLeafCert)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree boundaryPrev oooBoundaryEdges
   zeroFanCount isSingleEar singleEarCount quadCapCount attachedLeafCount
   doublePocketCount RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkPhysLeafWordComplete dpShift domainPoint_mem_props NativeCandDischarge
   canonicalDihedralWord_length)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (GlobalOracleK5ShardWitness attachedLeafCount_zero_of_domainBox
   findSkelIdxByHShellDihedral findSkelIdxByHShellDihedral_sound
   singleEar_oooBoundaryEdges_eq_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring (earFu0 Skel301CleanMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.TreeWiring (Skel301CapMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch
  (checkPTreeCatalogCoversHShell PartitionTreeActiveWitness
   skelCatalogMatch_of_checkPTreeCoversHShell
   buildSkel301CleanMatch_of_cover
   nativeCandDischarge_of_findIso
   findGlobalOracleHermitianK1 findGlobalOracleHermitianIso findGlobalOracleSchurK1
   globalOracleK5_of_hermitianK1_find globalOracleK5_of_hermitianIso_find
   globalOracleK5_of_schurK1_find)
open DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier (checkD1Online40RowsPayload)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing dihedralShellRing)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)

@[expose] public section

/-! ### Section 1: Real-Data `CyclicDP` (`45/45`) & `d3GBoundsGroups` (`4/4`) Verification -/

/-- Exact shard indices inside `cyclicDPAllPayloads` where `cert.noOrd00 ≠ 0`. -/
def cyclicDPNoOrd00ShardIdxs : List Nat :=
  [9, 10, 15, 16, 19, 20, 25, 26, 27]

/-- Exact shard indices inside `cyclicDPAllPayloads` for `singleCap` (`c2Flag = 1`). -/
def cyclicDPSingleCapShardIdxs : List Nat :=
  [5, 6, 17, 28, 41]

/-- Exact shard indices inside `cyclicDPAllPayloads` for `excisedEar` (`e1Flag = 1`). -/
def cyclicDPExcisedEarShardIdxs : List Nat :=
  [7, 15, 16, 25, 26, 27]

/-- Verify that every one of the `4` `d3GBoundsGroups` (`17` bundles) matches its real
decoded `K301FullCert` (`B, K, d = 3, nSkels = 1, gmc = gMaxReq, isTip, gBounds`,
and every `gBounds` position is `< grp.isTip.length`). -/
def checkD3GBoundsGroupsMatchReal : Bool :=
  (d3GBoundsGroups.length == 4) &&
  d3GBoundsGroups.all fun grp =>
    (!grp.bundleIdxs.isEmpty) &&
    grp.bundleIdxs.all fun bIdx =>
      match cyclicDPAptToShard[bIdx]? with
      | none => false
      | some si =>
        match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
        | none => false
        | some c =>
          let sk0 := c.skels.getD 0 default
          let gb : List GBoundConstraint := c.gBounds.map fun (pos, lo, hi) => ⟨pos, lo, hi⟩
          (c.B == grp.B) &&
          (sk0.K == grp.K) &&
          (sk0.d == 3) &&
          (c.skels.size == 1) &&
          ((c.gmc : Int) == grp.gMaxReq) &&
          (sk0.isTip.toList == grp.isTip) &&
          (c.gBounds.all fun (pos, _, _) => decide (pos < grp.isTip.length)) &&
          (match d3CyclicBundleTable[bIdx]? with
            | none => false
            | some spec => gb == spec.gBounds)

theorem d3GBoundsGroups_match_real_ok : checkD3GBoundsGroupsMatchReal = true := by
  native_decide

/-- Verify exact `psiMode` and `noOrd00` flags across all `45/45` `CyclicDP` bundles:
- every `cleanOrd` bundle (`e1 = 0, c2 = 0`, `34/34`) has `psiMode = 0`;
- `noOrd00 ≠ 0` occurs ONLY for `si ∈ cyclicDPNoOrd00ShardIdxs` (`md[19]` + `md[78,136]`). -/
def checkCyclicDPNoOrd00Flags : Bool :=
  (List.range 45).all fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => false
    | some c =>
      let no00Ok := (c.noOrd00 != 0) == cyclicDPNoOrd00ShardIdxs.contains si
      let psiOk := (c.e1Flag == 1) || (c.psiMode == 0)
      no00Ok && psiOk

theorem cyclicDP_clean_noOrd00_flags_ok : checkCyclicDPNoOrd00Flags = true := by
  native_decide

/-- Verify exact `singleCap` (`5/5`) and `excisedEar` (`6/6`) flags against real payloads:
- all `singleCap` bundles have `e1Flag = 0, c2Flag = 1, psiMode = 0, noOrd00 = 0, gBounds = []`,
  `gmc = gmt`, and every skeleton has `ears = #[]`;
- all `excisedEar` bundles have `e1Flag = 1, c2Flag = 0, gBounds = []`, `psiMode ∈ {0, 3}`,
  and `psiMode = 3` occurs ONLY for `si ∈ {16, 25}` (`md[78]`). -/
def checkCyclicDPSingleCapExcisedFlags : Bool :=
  cyclicDPSingleCapShardIdxs.all (fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => false
    | some c =>
      (c.e1Flag == 0) && (c.c2Flag == 1) && (c.psiMode == 0) && (c.noOrd00 == 0) &&
      c.gBounds.isEmpty && (c.gmc == c.gmt) &&
      c.skels.toList.all (fun sk : Skel301 => sk.ears.isEmpty)) &&
  cyclicDPExcisedEarShardIdxs.all (fun si =>
    match cyclicDPAllPayloads[si]?.bind Payload.decode |>.bind decodeK301FullCert with
    | none => false
    | some c =>
      (c.e1Flag == 1) && (c.c2Flag == 0) && c.gBounds.isEmpty &&
      (c.psiMode == 0 || c.psiMode == 3) &&
      ((c.psiMode == 3) == (si == 16 || si == 25)))

theorem cyclicDP_singleCap_excised_flags_ok : checkCyclicDPSingleCapExcisedFlags = true := by
  native_decide

/-- Extract `cert.noOrd00 = 0` for any `CyclicDP` shard index outside
`cyclicDPNoOrd00ShardIdxs` (discharges `hNoOrd00` vacuously for `36/45` bundles!). -/
theorem cyclicDP_noOrd00_eq_zero_of_not_mem
    {si : Nat} (hSi : si < 45) (hNotMem : si ∉ cyclicDPNoOrd00ShardIdxs)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[si]'(by
      show si < 45; exact hSi)).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert) :
    cert.noOrd00 = 0 := by
  have hAll := List.all_eq_true.mp cyclicDP_clean_noOrd00_flags_ok si (List.mem_range.mpr hSi)
  rw [Array.getElem?_eq_getElem (show si < cyclicDPAllPayloads.size by
    show si < 45; exact hSi)] at hAll
  simp only [Option.bind_some, hDec, hCert, Bool.and_eq_true, beq_iff_eq] at hAll
  have hCont : cyclicDPNoOrd00ShardIdxs.contains si = false := by
    cases hc : cyclicDPNoOrd00ShardIdxs.contains si with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hNotMem
  rw [hCont] at hAll
  by_contra hNe
  have hBne : (cert.noOrd00 != 0) = true := bne_iff_ne.mpr hNe
  rw [hBne] at hAll
  exact Bool.noConfusion hAll.1

/-- Extract `cert.psiMode = 0` for any non-`excisedEar` `CyclicDP` bundle (`39/45` bundles). -/
theorem cyclicDP_psiMode_eq_zero_of_e1_zero
    {si : Nat} (hSi : si < 45)
    {data : Array Int} (hDec : (cyclicDPAllPayloads[si]'(by
      show si < 45; exact hSi)).decode = some data)
    {cert : K301FullCert} (hCert : decodeK301FullCert data = some cert)
    (hE1 : cert.e1Flag = 0) :
    cert.psiMode = 0 := by
  have hAll := List.all_eq_true.mp cyclicDP_clean_noOrd00_flags_ok si (List.mem_range.mpr hSi)
  rw [Array.getElem?_eq_getElem (show si < cyclicDPAllPayloads.size by
    show si < 45; exact hSi)] at hAll
  simp only [Option.bind_some, hDec, hCert, hE1, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hAll
  rcases hAll.2 with h01 | hPsi
  · omega
  · exact hPsi

/-- Automatic `d3GBoundsGroups` bundle selector: given any `grp ∈ d3GBoundsGroups` and a
`canonicalDihedralWord` obeying `grp`'s parent box `(gMaxReq, isTip)`, selects a concrete
`bIdx ∈ grp.bundleIdxs`, shard slot `si = cyclicDPAptToShard[bIdx]`, and decoded
`cert: K301FullCert` whose `cert.gBounds` hold pointwise on the word. -/
theorem k3Weighted_gBounds_select_of_group
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {grp : D3GBoundsGroup} (hGrp : grp ∈ d3GBoundsGroups)
    {gMax K : Nat} (hGMax : (gMax : Int) = grp.gMaxReq) (hK : shellCount D = K)
    (skShift : Nat) (mirror : Bool)
    (hLen : (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).length =
      grp.isTip.length)
    (hLe : ∀ i < grp.isTip.length,
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ gMax)
    (hTip : ∀ i < grp.isTip.length, grp.isTip.getD i false = true →
      1 ≤ (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0) :
    ∃ (bIdx si : Nat) (hSi : si < cyclicDPAllPayloads.size)
      (data : Array Int) (_ : (cyclicDPAllPayloads[si]'hSi).decode = some data)
      (cert : K301FullCert) (_ : decodeK301FullCert data = some cert),
      bIdx ∈ grp.bundleIdxs ∧
      cyclicDPAptToShard[bIdx]? = some si ∧
      ∀ (i lo hi : Nat), (i, lo, hi) ∈ cert.gBounds →
        lo ≤ (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ∧
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ hi := by
  by_contra hNone
  push Not at hNone
  refine k3Weighted_gBounds_group_closed hGrp hGMax hLen hLe hTip ?_
  intro bIdx hbIdx spec hSpec hSat
  have hRealGrp := (Bool.and_eq_true _ _).mp d3GBoundsGroups_match_real_ok
  have hGrpOk := List.all_eq_true.mp hRealGrp.2 grp hGrp
  have hBIdxOk := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hGrpOk).2 bIdx hbIdx
  cases hMap : cyclicDPAptToShard[bIdx]? with
  | none => rw [hMap] at hBIdxOk; cases hBIdxOk
  | some si =>
    rw [hMap] at hBIdxOk; dsimp only at hBIdxOk
    have hSiLt : si < cyclicDPAllPayloads.size := by
      by_contra hGe
      have hNoneP : cyclicDPAllPayloads[si]? = none := Array.getElem?_eq_none (by omega)
      rw [hNoneP] at hBIdxOk; cases hBIdxOk
    rw [Array.getElem?_eq_getElem hSiLt] at hBIdxOk
    dsimp only [Option.bind_some] at hBIdxOk
    cases hDec : (cyclicDPAllPayloads[si]'hSiLt).decode with
    | none => rw [hDec] at hBIdxOk; cases hBIdxOk
    | some data =>
      rw [hDec] at hBIdxOk; dsimp only [Option.bind_some] at hBIdxOk
      cases hCert : decodeK301FullCert data with
      | none => rw [hCert] at hBIdxOk; cases hBIdxOk
      | some cert =>
        rw [hCert] at hBIdxOk; dsimp only at hBIdxOk
        rw [hSpec] at hBIdxOk
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hBIdxOk
        have hPosLt : ∀ (p lo hi : Nat), (p, lo, hi) ∈ cert.gBounds → p < grp.isTip.length :=
          fun p lo hi hm => hBIdxOk.1.2 (p, lo, hi) hm
        have hGbEq : cert.gBounds.map (fun (pos, lo, hi) => (⟨pos, lo, hi⟩ : GBoundConstraint)) =
            spec.gBounds := hBIdxOk.2
        obtain ⟨i, lo, hi, hMemGb, hNotBnd⟩ := hNone bIdx si hSiLt data hDec cert hCert hbIdx hMap
        have hMemSpec : (⟨i, lo, hi⟩ : GBoundConstraint) ∈ spec.gBounds := by
          rw [← hGbEq, List.mem_map]
          exact ⟨(i, lo, hi), hMemGb, rfl⟩
        have hiLt : i <
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).length := by
          rw [hLen]; exact hPosLt i lo hi hMemGb
        have hB := hSat ⟨i, lo, hi⟩ hMemSpec hiLt
        dsimp only at hB
        have hlo : lo ≤
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 := by
          omega
        have hhi :
            (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK skShift mirror).getD i 0 ≤ hi := by
          omega
        have hGt := hNotBnd hlo
        omega

/-! ### Section 2: `k3Weighted` `Skel301*Match` Builders & `k3WeightedGeometricGlue_of_cover` -/

/-- Direct `K3WeightedGeoRow.ofClean` builder invoking
`CyclicDP.SkeletonMatch.buildSkel301CleanMatch_of_cover` and automatically discharging
`cert.psiMode = 0`, `BndMatchesSymDesc` `eLxLe`, and `cert.noOrd00 = 0` (outside
`cyclicDPNoOrd00ShardIdxs`). -/
def k3WeightedGeoRow_ofClean_cover
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {box : DomainBox} {hInBox : extractDomainPoint D ∈ box}
    {haHi : box.a.hi ≤ 0} {e : K3WeightedSubBoxEntry}
    {hIdxLe : ∀ idx ∈ e.shardBundleIdxs, idx < cyclicDPAllPayloads.size}
    {hReal : ∀ idx ∈ e.shardBundleIdxs, checkK3WeightedEntryBundleReal e box idx = true}
    (hMode : e.mode = .cleanOrd) (he1Hi : box.e1.hi ≤ 0)
    (idx : Nat) (hIdxMem : idx ∈ e.shardBundleIdxs)
    (data : Array Int) (hDec : (cyclicDPAllPayloads[idx]'(hIdxLe idx hIdxMem)).decode = some data)
    (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
    (skIdx skShift : Nat) (mirror : Bool)
    (hFind :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK0 : shellCount D = box.K.lo.toNat := by
        have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
          rfl hDec hCert
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      findSkelIdxByHShellDihedral cert.skels
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK0 0 false) =
        some (skIdx, skShift, mirror))
    (hGBounds :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK0 : shellCount D = box.K.lo.toNat := by
        have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
          rfl hDec hCert
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      ∀ (i lo hi : Nat), (i, lo, hi) ∈ cert.gBounds →
        lo ≤ (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK0 skShift mirror).getD i 0 ∧
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK0 skShift mirror).getD i 0 ≤ hi)
    (hNoOrd00 : idx ∈ cyclicDPNoOrd00ShardIdxs →
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK0 : shellCount D = box.K.lo.toNat := by
        have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
          rfl hDec hCert
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      ¬ ∃ i < box.K.lo.toNat,
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK0 skShift mirror).getD i 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK0 skShift mirror).getD
          ((i + 1) % box.K.lo.toNat) 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD
          ((i + 1) % box.K.lo.toNat) 0 = 3)
    (hSkAlign :
      let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
      let hK0 : shellCount D = box.K.lo.toNat := by
        have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
          rfl hDec hCert
        have hp := (domainPoint_mem_props hInBox).2.2.1; omega
      let hSkLt : skIdx < cert.skels.size :=
        (findSkelIdxByHShellDihedral_sound D hT ha0 hK0 hFind).1
      let hSkK : (cert.skels.getD skIdx default).K = box.K.lo.toNat := by
        have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
          rfl hDec hCert
        have hg : cert.skels.getD skIdx default = cert.skels[skIdx]'hSkLt := by
          simp [Array.getD, hSkLt]
        rw [hg]
        have hkI := hS.2.2.2.2.2.1 _ (Array.getElem_mem_toList hSkLt)
        simp only [hMode, reduceCtorEq, beq_iff_eq, ↓reduceIte] at hkI; omega
      let hK : shellCount D = (cert.skels.getD skIdx default).K := hK0.trans hSkK.symm
      let sk := cert.skels.getD skIdx default
      let word := DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK
        (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror
      Σ (vRole : Fin D.m → V301) (faceType : D.Face → Nat)
        (odInt : Fin D.m × Fin D.m → Int)
        (deepBij : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D})
        (faceBij : D.Face ≃ Fin (DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.cleanCycleSymDescs sk cert.modeId 0 word).1.length)
        (bndBij : Fin D.B ≃ Fin (DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.cleanCycleSymDescs sk cert.modeId 0 word).2.length),
        PLift
          ((∀ f : D.Face, faceType f ≠ 0) ∧
          (∀ p : Fin D.m × Fin D.m, odInt p.swap = -odInt p) ∧
          (∀ dj : Fin sk.d, vRole (deepBij dj).val = (mkSkelMeta301 sk cert.modeId).dv.getD dj.val default) ∧
          (∀ t : Fin sk.K,
            vRole (dihedralShellRing D (hK ▸ DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.shellCount_pos_of_residual D hT)
              (fun s : Fin sk.K => shellRing (extractCentralPatchData D hT
                (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalCoreCover D hT ha0)) (s.cast hK.symm))
              (dpShift sk.K (earFu0 sk cert.modeId) skShift mirror) mirror t) =
            (mkSkelMeta301 sk cert.modeId).sv ((earFu0 sk cert.modeId + t.val) % sk.K)
              (word.getD t.val 0)) ∧
          (∀ f : D.Face,
            DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.FaceMatchesSymDesc D vRole faceType odInt (fun _ => 0) (fun _ => 0) none f
              ((DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.cleanCycleSymDescs sk cert.modeId 0 word).1[(faceBij f).val]'(faceBij f).isLt)) ∧
          (∀ k : Fin D.B,
            let d := (DiskCovering.N30.Lower.Residual.CyclicDP.LedgerWiring.cleanCycleSymDescs sk cert.modeId 0 word).2[(bndBij k).val]'(bndBij k).isLt
            d.oa = (if mirror then vRole (D.boundary.owner (D.boundary.next k))
                    else vRole (D.boundary.owner k)) ∧
            d.ob = (if mirror then vRole (D.boundary.owner k)
                    else vRole (D.boundary.owner (D.boundary.next k))) ∧
            d.isCut = false ∧ d.wi = 0 ∧ d.wj = 0 ∧
            (mirror = true → vRole (D.boundary.owner k) = vRole (D.boundary.owner (D.boundary.next k)))))) :
    K3WeightedGeoRow D hT box hInBox haHi e hIdxLe hReal := by
  have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
    rfl hDec hCert
  have hE1 : cert.e1Flag = 0 := by simpa [hMode] using hS.2.2.1
  have hPsi0 : cert.psiMode = 0 :=
    cyclicDP_psiMode_eq_zero_of_e1_zero (hIdxLe idx hIdxMem) hDec hCert hE1
  let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  let hK0 : shellCount D = box.K.lo.toNat := by
    have hp := (domainPoint_mem_props hInBox).2.2.1; omega
  have hNo00 : cert.noOrd00 ≠ 0 →
      ¬ ∃ i < box.K.lo.toNat,
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK0 skShift mirror).getD i 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD i 0 = 3 ∧
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT ha0 hK0 skShift mirror).getD
          ((i + 1) % box.K.lo.toNat) 0 = 0 ∧
        (cert.skels.getD skIdx default).hShell.getD
          ((i + 1) % box.K.lo.toNat) 0 = 3 := fun hNe => by
    by_cases hMem : idx ∈ cyclicDPNoOrd00ShardIdxs
    · exact hNoOrd00 hMem
    · exact absurd (cyclicDP_noOrd00_eq_zero_of_not_mem (hIdxLe idx hIdxMem) hMem
        hDec hCert) hNe
  let hSkLt : skIdx < cert.skels.size :=
    (findSkelIdxByHShellDihedral_sound D hT ha0 hK0 hFind).1
  let hSkK : (cert.skels.getD skIdx default).K = box.K.lo.toNat := by
    have hg : cert.skels.getD skIdx default = cert.skels[skIdx]'hSkLt := by
      simp [Array.getD, hSkLt]
    rw [hg]
    have hkI := hS.2.2.2.2.2.1 _ (Array.getElem_mem_toList hSkLt)
    simp only [hMode, reduceCtorEq, beq_iff_eq, ↓reduceIte] at hkI; omega
  let hK : shellCount D = (cert.skels.getD skIdx default).K := hK0.trans hSkK.symm
  rcases hSkAlign with ⟨vRole, faceType, odInt, deepBij, faceBij, bndBij,
    ⟨hFt, hOd, hDeep, hShell, hFM, hBM⟩⟩
  have m0 : Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
      cert.modeId 0 hK skShift mirror :=
    buildSkel301CleanMatch_of_cover D hT ha0 (cert.skels.getD skIdx default)
      cert.modeId hK skShift mirror vRole faceType hFt odInt hOd deepBij hDeep hShell
      faceBij bndBij hFM hBM
  have mPsi : Skel301CleanMatch D hT ha0 (cert.skels.getD skIdx default)
      cert.modeId cert.psiMode hK skShift mirror := by
    rw [hPsi0]; exact m0
  exact .ofClean hMode he1Hi idx hIdxMem data hDec cert hCert skIdx skShift mirror
    hFind hGBounds hNo00 mPsi

/-- Direct `K3WeightedGeoRow.ofSingleCap` builder from `Skel301CapMatch`. -/
def k3WeightedGeoRow_ofSingleCap_cover
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {box : DomainBox} {hInBox : extractDomainPoint D ∈ box}
    {haHi : box.a.hi ≤ 0} {e : K3WeightedSubBoxEntry}
    {hIdxLe : ∀ idx ∈ e.shardBundleIdxs, idx < cyclicDPAllPayloads.size}
    {hReal : ∀ idx ∈ e.shardBundleIdxs, checkK3WeightedEntryBundleReal e box idx = true}
    (hMode : e.mode = .singleCap)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (idx : Nat) (hIdxMem : idx ∈ e.shardBundleIdxs)
    (data : Array Int) (hDec : (cyclicDPAllPayloads[idx]'(hIdxLe idx hIdxMem)).decode = some data)
    (cert : K301FullCert) (hCert : decodeK301FullCert data = some cert)
    (skIdx : Nat) (hSkLt : skIdx < cert.skels.size)
    (hNoEars : (cert.skels.getD skIdx default).ears = #[])
    (hKFull : shellCount D = (cert.skels.getD skIdx default).K + 2)
    (shift : Nat) (mirror : Bool) (capIdx diag : Nat)
    (hCapLt : capIdx < (cert.skels.getD skIdx default).K)
    (hDiag : diag = 0 ∨ diag = 1)
    (hCoreLe : ∀ t < (cert.skels.getD skIdx default).K,
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
        (attachedLeafCount_zero_of_domainBox hInBox haHi) hKFull shift mirror).getD
        (if t ≤ capIdx then t else t + 2) 0 ≤ cert.gmc)
    (hTipALe : (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
      (attachedLeafCount_zero_of_domainBox hInBox haHi) hKFull shift mirror).getD
      (capIdx + 1) 0 ≤ cert.gmt)
    (hTipBLe : (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralWord D hT
      (attachedLeafCount_zero_of_domainBox hInBox haHi) hKFull shift mirror).getD
      (capIdx + 2) 0 ≤ cert.gmt)
    (matchCap : Skel301CapMatch D hT (attachedLeafCount_zero_of_domainBox hInBox haHi)
      (cert.skels.getD skIdx default) cert.modeId hKFull shift mirror capIdx diag) :
    K3WeightedGeoRow D hT box hInBox haHi e hIdxLe hReal := by
  have hS := k3WeightedEntryBundleReal_sound (hReal idx hIdxMem) (hIdxLe idx hIdxMem)
    rfl hDec hCert
  have hC2Eq1 : cert.c2Flag = 1 := by simpa [hMode] using hS.2.2.2.1
  have hB : D.B = cert.B := by
    have hp := (domainPoint_mem_props hInBox).2.1
    have h1 := hS.1.1; have h2 := hS.1.2; omega
  exact .ofSingleCap hMode idx hIdxMem data hDec cert hCert skIdx hSkLt
    (.singleCap he1 hq0 (by omega) hNoEars hB hKFull shift mirror capIdx diag
      hCapLt hDiag hCoreLe hTipALe hTipBLe matchCap)

/-- Canonical single-ear boundary decomposition from
`CyclicDP.RingAndTreeWiring.singleEar_oooBoundaryEdges_eq_of_cover` (backed by
`Frontend.OverflowBounds.cleanSingleEarLayout_of_cover`) for `excisedEar` sub-boxes. -/
theorem k3Weighted_excisedEar_boundary_eq
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {box : DomainBox} (hInBox : extractDomainPoint D ∈ box)
    (he1Lo : box.e1.lo = 1) (he1Hi : box.e1.hi = 1) (he2Hi : box.e2.hi ≤ 0) :
    ∃ kEar : Fin D.B, isSingleEar D kEar ∧
      oooBoundaryEdges D = {boundaryPrev D kEar, kEar} := by
  have hp := domainPoint_mem_props hInBox
  have he1 : singleEarCount D = 1 := by
    have h := hp.2.2.2.2.1; omega
  have hq0 : quadCapCount D = 0 := by
    have h := hp.2.2.2.2.2.1; omega
  exact singleEar_oooBoundaryEdges_eq_of_cover D hT he1 hq0

/-- Honest remaining `D`-dependent geometric alignment and catalog-completeness obligation
across the `22` `k3Weighted` sub-boxes (`10` cells, `45` `CyclicDP` bundles).
Mirrors `CyclicDP.WitnessTables.K3WeightedGeometricGlue` (including `hEM: ∃ i, entryMatchesBox e i box = true`
and relaxed `K3WeightedGeoRow.ofClean.hNoOrd00`). -/
abbrev K3WeightedCoverAlignment : Prop :=
  K3WeightedGeometricGlue

/-- Discharges `CyclicDP.WitnessTables.K3WeightedGeometricGlue` from `K3WeightedCoverAlignment`. -/
theorem k3WeightedGeometricGlue_of_cover (hAlign : K3WeightedCoverAlignment) :
    K3WeightedGeometricGlue :=
  hAlign

/-! ### Section 3: Real-Data `PartitionTree` (`64/64`), `md[128]` `84/84`, & Localization -/

/-- Enumerate all length-`n` `{3, 4}` lists containing exactly `k` occurrences of `4`. -/
def enum34 : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (enum34 n 0).map (3 :: ·)
  | n + 1, k + 1 => (enum34 n (k + 1)).map (3 :: ·) ++ (enum34 n k).map (4 :: ·)

/-- Check that every `h ∈ (enum34 9 3).map List.toArray` (`84` arrays) is covered by
some `PartitionTree` bundle in `pis`, all decoded with `B = 18, K = 9, d = 3, gMax = 4`. -/
def checkMD128GroupCoversAll84 (pis : List Nat) : Bool :=
  let all84 := (enum34 9 3).map List.toArray
  (all84.length == 84) &&
  pis.all (fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b => b.dom.B == 18 && b.dom.K == 9 && b.dom.d == 3 && b.dom.gMax == 4) &&
  all84.all (fun h =>
    pis.any fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b => checkPTreeCatalogCoversHShell b h)

/-- All `84/84` length-`9` `{3, 4}` `hShell` arrays with three `4`s are covered by the
`gMax = 4` `md[128]` (`f = 1, bhOnly`) bundles `[50, 51, 52]` (superseding `pi = 47`!). -/
theorem md128_f1_bh_g4_covers_all84_ok :
    checkMD128GroupCoversAll84 [50, 51, 52] = true := by
  native_decide

/-- All `84/84` length-`9` `{3, 4}` `hShell` arrays with three `4`s are covered by the
`gMax = 4` `md[128]` (`f = 1, zOnly`) bundles `[53, 55, 56]`. -/
theorem md128_f1_z_g4_covers_all84_ok :
    checkMD128GroupCoversAll84 [53, 55, 56] = true := by
  native_decide

/-- Generic soundness of `checkMD128GroupCoversAll84`: any cover `D` whose `hShell` lies in
`(enum34 9 3).map List.toArray` lands in a bundle `pi ∈ pis` with `gMax = 4` and passing
`checkPTreeCatalogCoversHShell` directly. -/
theorem md128_hCat_of_group_3fours
    {pis : List Nat} (hOk : checkMD128GroupCoversAll84 pis = true)
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hK9 : shellCount D = 9)
    (hIn84 : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK9 0 false ∈
      (enum34 9 3).map List.toArray) :
    ∃ (pi : Nat) (hPiLt : pi < PartitionTree.ptreePayloads.size) (b : PartitionTreeBundle)
      (hK : b.dom.K = 9),
      pi ∈ pis ∧
      decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hPiLt) = some b ∧
      b.dom.B = 18 ∧ b.dom.d = 3 ∧ b.dom.gMax = 4 ∧
      checkPTreeCatalogCoversHShell b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 (hK9.trans hK.symm) 0 false) =
        true := by
  unfold checkMD128GroupCoversAll84 at hOk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hOk
  obtain ⟨⟨_, hMeta⟩, hCov⟩ := hOk
  obtain ⟨pi, hPiMem, hMatch⟩ :=
    hCov (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK9 0 false) hIn84
  have hPiLt : pi < PartitionTree.ptreePayloads.size := by
    by_contra hGe
    rw [Array.getElem?_eq_none (by omega)] at hMatch
    cases hMatch
  rw [Array.getElem?_eq_getElem hPiLt] at hMatch
  have hMPi := hMeta pi hPiMem
  rw [Array.getElem?_eq_getElem hPiLt] at hMPi
  simp only [Option.bind_some] at hMatch hMPi
  cases hDec : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hPiLt) with
  | none =>
    rw [hDec] at hMatch
    cases hMatch
  | some b =>
    rw [hDec] at hMatch hMPi
    dsimp only at hMatch hMPi
    simp only [Bool.and_eq_true, beq_iff_eq] at hMPi
    rcases hMPi with ⟨⟨⟨hB, hK⟩, hD⟩, hG⟩
    exact ⟨pi, hPiLt, b, hK, hPiMem, hDec, hB, hD, hG, by
      simpa [hK] using hMatch⟩

/-- For ANY cover `D` in `md[128]` (`f = 1, bhOnly`) with `3` degree-`4` and `6` degree-`3`
shell vertices, routes directly to `pi ∈ [50, 51, 52]` (`pi ≠ 47`!), discharging BOTH
`hCat` and `hGMax47` vacuously. -/
theorem md128_f1_bh_hCat_of_3fours
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) (hK9 : shellCount D = 9)
    (hIn84 : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK9 0 false ∈
      (enum34 9 3).map List.toArray) :
    ∃ (pi : Nat) (hPiLt : pi < PartitionTree.ptreePayloads.size) (b : PartitionTreeBundle)
      (hK : b.dom.K = 9),
      pi ∈ [50, 51, 52] ∧ pi ≠ 47 ∧
      decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hPiLt) = some b ∧
      b.dom.B = 18 ∧ b.dom.d = 3 ∧ b.dom.gMax = 4 ∧
      checkPTreeCatalogCoversHShell b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 (hK9.trans hK.symm) 0 false) =
        true := by
  obtain ⟨pi, hPiLt, b, hK, hMem, hDec, hB, hD, hG, hCat⟩ :=
    md128_hCat_of_group_3fours md128_f1_bh_g4_covers_all84_ok D hT ha0 hK9 hIn84
  have hNe47 : pi ≠ 47 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> decide
  exact ⟨pi, hPiLt, b, hK, hMem, hNe47, hDec, hB, hD, hG, hCat⟩

/-- For ANY cover `D` in `md[128]` (`f = 1, zOnly`) with `3` degree-`4` and `6` degree-`3`
shell vertices, routes directly to `pi ∈ [53, 55, 56]` at `gMax = 4`. -/
theorem md128_f1_z_hCat_of_3fours
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) (hK9 : shellCount D = 9)
    (hIn84 : DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK9 0 false ∈
      (enum34 9 3).map List.toArray) :
    ∃ (pi : Nat) (hPiLt : pi < PartitionTree.ptreePayloads.size) (b : PartitionTreeBundle)
      (hK : b.dom.K = 9),
      pi ∈ [53, 55, 56] ∧
      decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hPiLt) = some b ∧
      b.dom.B = 18 ∧ b.dom.d = 3 ∧ b.dom.gMax = 4 ∧
      checkPTreeCatalogCoversHShell b
        (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 (hK9.trans hK.symm) 0 false) =
        true :=
  md128_hCat_of_group_3fours md128_f1_z_g4_covers_all84_ok D hT ha0 hK9 hIn84

/-- Exact distinct `sid` union coverage across the main `PartitionTree` cell families. -/
def checkPTreeSidGroupCount (pis : List Nat) (expCount : Nat) : Bool :=
  let sids := (pis.flatMap fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => []
    | some b => b.dom.sids).eraseDups
  sids.length == expCount

theorem ptree_sid_coverage_ok :
    (checkPTreeSidGroupCount (List.range 12) 320 &&
     checkPTreeSidGroupCount ((List.range 8).map (· + 12)) 320 &&
     checkPTreeSidGroupCount ((List.range 6).map (· + 26)) 38 &&
     checkPTreeSidGroupCount ((List.range 7).map (· + 32)) 38 &&
     checkPTreeSidGroupCount ((List.range 5).map (· + 39)) 187 &&
     checkPTreeSidGroupCount ((List.range 3).map (· + 44)) 187 &&
     checkPTreeSidGroupCount [20, 21, 22] 50 &&
     checkPTreeSidGroupCount [50, 51, 52] 7 &&
     checkPTreeSidGroupCount [53, 55, 56] 7 &&
     checkPTreeSidGroupCount [54] 27 &&
     checkPTreeSidGroupCount [48, 49] 20) = true := by
  native_decide

/-- Exact `PartitionTree` bundle indices that contain at least one `.cand` leaf (`14/64`). -/
def ptreeCandBundleIdxs : List Nat :=
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 42, 43, 46, 58]

/-- Exact `PartitionTree` bundle indices that contain at least one `.k5` leaf (`9/64`). -/
def ptreeK5BundleIdxs : List Nat :=
  [6, 8, 27, 28, 31, 34, 35, 37, 38]

/-- Verify exact `.cand` and `.k5` leaf localization across all `64/64` `PartitionTree` bundles. -/
def checkPTreeCandK5Localization : Bool :=
  (List.range 64).all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        let hasCand := obs.any (fun o => match o.kind with | .cand => true | _ => false)
        let hasK5 := obs.any (fun o => match o.kind with | .k5 => true | _ => false)
        (hasCand == ptreeCandBundleIdxs.contains pi) &&
        (hasK5 == ptreeK5BundleIdxs.contains pi)

theorem ptree_cand_and_k5_localization_ok : checkPTreeCandK5Localization = true := by
  native_decide

/-- Vacuously discharge `.cand` leaf absence for all `50/64` non-cand `PartitionTree` bundles
(covering all of `md[13, 19, 28, 66, 71, 128, 129]`). -/
theorem ptree_no_cand_of_not_mem
    {pi : Nat} (hPiLt : pi < 64) (hNot : pi ∉ ptreeCandBundleIdxs)
    {b : PartitionTreeBundle}
    (hDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPiLt)) = some b)
    {obs : List LeafObligation}
    (hVal : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hOb : ob ∈ obs) (hKind : ob.kind = .cand) :
    False := by
  have hAll := List.all_eq_true.mp ptree_cand_and_k5_localization_ok pi (List.mem_range.mpr hPiLt)
  rw [Array.getElem?_eq_getElem (show pi < PartitionTree.ptreePayloads.size by
    show pi < 64; exact hPiLt)] at hAll
  simp only [Option.bind_some, hDec] at hAll
  have hFastEq : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rw [validatePartitionTreeFast_eq]
    exact hVal
  rw [hFastEq] at hAll
  simp only [Bool.and_eq_true, beq_iff_eq] at hAll
  have hCont : ptreeCandBundleIdxs.contains pi = false := by
    cases hc : ptreeCandBundleIdxs.contains pi with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hNot
  rw [hCont] at hAll
  have hFalse := List.any_eq_false.mp hAll.1 ob hOb
  simp [hKind] at hFalse

/-- Vacuously discharge `.k5` leaf absence for all `55/64` non-k5 `PartitionTree` bundles
(covering all of `md[13, 19, 26, 28, 70, 71, 128, 129]`). -/
theorem ptree_no_k5_of_not_mem
    {pi : Nat} (hPiLt : pi < 64) (hNot : pi ∉ ptreeK5BundleIdxs)
    {b : PartitionTreeBundle}
    (hDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPiLt)) = some b)
    {obs : List LeafObligation}
    (hVal : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hOb : ob ∈ obs) (hKind : ob.kind = .k5) :
    False := by
  have hAll := List.all_eq_true.mp ptree_cand_and_k5_localization_ok pi (List.mem_range.mpr hPiLt)
  rw [Array.getElem?_eq_getElem (show pi < PartitionTree.ptreePayloads.size by
    show pi < 64; exact hPiLt)] at hAll
  simp only [Option.bind_some, hDec] at hAll
  have hFastEq : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rw [validatePartitionTreeFast_eq]
    exact hVal
  rw [hFastEq] at hAll
  simp only [Bool.and_eq_true, beq_iff_eq] at hAll
  have hCont : ptreeK5BundleIdxs.contains pi = false := by
    cases hc : ptreeK5BundleIdxs.contains pi with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hNot
  rw [hCont] at hAll
  have hFalse := List.any_eq_false.mp hAll.2 ob hOb
  simp [hKind] at hFalse

/-! ### Section 4: `k3Tree` Leaf Witness Builders & `k3TreeGeometricGlue_of_cover` -/

/-- Convenience wrapper building `PartitionTreeActiveWitness.ofPhysLeafOnlineSum` straight
from `k3ShardGuards_concrete` and `checkPhysLeafWordComplete`. -/
def ptActivePhysLeaf_of_k3Guards
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (dom : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.DomainSpec) (sk : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta)
    (ob : LeafObligation) (hK : shellCount D = dom.K) (shift : Nat) (mirror : Bool)
    (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size)
    (cert : PhysLeafCert)
    (hDec : decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert)
    (hN : cert.nTarget = D.m) (hB : cert.B = D.B)
    (hComplete : checkPhysLeafWordComplete cert sk.sid
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalShellWord D hT ha0)
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = true) :
    PartitionTreeActiveWitness D hT ha0 dom sk ob hK shift mirror
      PartitionTree.physLeafPayloads :=
  ptActivePhysLeaf_of_guards k3ShardGuards_concrete D hT ha0 dom sk ob hK shift mirror
    j hj (PartitionTree.physLeafPayloads[j]'hj) rfl cert hDec hN hB hComplete

/-- Convenience wrapper building `NativeCandDischarge` from `findCand21K1Iso`. -/
theorem nativeCandDischarge_of_findCand21
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm : D.m = 30) (hB : D.B = 16)
    (candShift : Nat) (isoMap isoInv : Array Nat) {k : Fin 21}
    (hFind : DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findCand21K1Iso
      (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) candShift isoMap isoInv = some k) :
    NativeCandDischarge D hT ha0 :=
  nativeCandDischarge_of_findIso D hT ha0 hm hB candShift isoMap isoInv hFind

/-- Convenience wrapper building `GlobalOracleK5ShardWitness` from an exact Hermitian match
inside `GlobalOracle.hermitianPayloads`. -/
theorem globalOracleK5_of_hermitianK1_global
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianK1 GlobalOracle.hermitianPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0) = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads :=
  globalOracleK5_of_hermitianK1_find D hT ha0
    GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads hFind

/-- Convenience wrapper building `GlobalOracleK5ShardWitness` from a dihedral-isomorphic
Hermitian match inside `GlobalOracle.hermitianPayloads`. -/
theorem globalOracleK5_of_hermitianIso_global
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : HermitianCert}
    (hFind : findGlobalOracleHermitianIso GlobalOracle.hermitianPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads :=
  globalOracleK5_of_hermitianIso_find D hT ha0
    GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads
    isoShift isoMirror isoMap isoInv hFind

/-- Convenience wrapper building `GlobalOracleK5ShardWitness` from a dihedral-isomorphic
Schur-RLT match inside `GlobalOracle.schurPayloads`. -/
theorem globalOracleK5_of_schurK1_global
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat)
    {idx : Nat} {cert : SchurRLTCert}
    (hFind : findGlobalOracleSchurK1 GlobalOracle.schurPayloads
      D.m D.B (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalK1Faces D hT ha0)
      isoShift isoMirror isoMap isoInv = some (idx, cert)) :
    GlobalOracleK5ShardWitness D hT ha0
      GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads :=
  globalOracleK5_of_schurK1_find D hT ha0
    GlobalOracle.hermitianPayloads GlobalOracle.schurPayloads
    isoShift isoMirror isoMap isoInv hFind

/-- Reduced `D`-dependent `k3Tree` routing witness: `hCand` is ONLY requested when
`ptIdx ∈ ptreeCandBundleIdxs` (`14/64` bundles, `md[25, 70, 26]`), and `hK5` is ONLY
requested when `ptIdx ∈ ptreeK5BundleIdxs` (`9/64` bundles, `md[25, 66]`). -/
structure K3TreeRoutedRow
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
  hCandOnly :
    ptIdx ∈ ptreeCandBundleIdxs →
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
  hK5Only :
    ptIdx ∈ ptreeK5BundleIdxs →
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

/-- Honest remaining `D`-dependent `k3Tree` routing/catalog/leaf-matching obligation
across the `20` `k3Tree` sub-boxes (`10` cells, `64` `PartitionTree` bundles, `14` `PhysLeaf`,
`17 + 3` `GlobalOracle` `K5` bundles). -/
abbrev K3TreeCoverRouting : Prop :=
  ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D),
    (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) →
    ∀ {spec : MultiDeepCellSpec} {box : DomainBox}
      (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
      (hInBox : extractDomainPoint D ∈ box)
      (e : K3TreeSubBoxEntry) (_he : e ∈ k3TreeSubBoxTable)
      (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
      (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true),
      Nonempty (K3TreeRoutedRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal)

/-- Discharges `CyclicDP.WitnessTables.K3TreeGeometricGlue` via `K3TreeRoutedRow`,
automatically eliminating `hCand` on `50/64` non-cand bundles and `hK5` on `55/64`
non-k5 bundles using `ptree_cand_and_k5_localization_ok`. -/
theorem k3TreeGeometricGlue_of_cover (hRoute : K3TreeCoverRouting) :
    K3TreeGeometricGlue := by
  intro D hT hNoCand spec box hMem hInBox e he hIdxLe hReal
  obtain ⟨row⟩ := hRoute D hT hNoCand hMem hInBox e he hIdxLe hReal
  have hPiLt : row.ptIdx < 64 := hIdxLe row.ptIdx row.hPtMem
  exact ⟨{
    ptIdx := row.ptIdx
    hPtMem := row.hPtMem
    b := row.b
    hPtDec := row.hPtDec
    hGMax47 := row.hGMax47
    hCat := row.hCat
    hActive := row.hActive
    hCand := fun obs hVal ob ws hOb hKind hInWs hW => by
      by_cases hC : row.ptIdx ∈ ptreeCandBundleIdxs
      · exact row.hCandOnly hC obs hVal ob ws hOb hKind hInWs hW
      · exact False.elim (ptree_no_cand_of_not_mem hPiLt hC row.hPtDec hVal hOb hKind)
    hK5 := fun obs hVal ob ws hOb hKind hInWs hW => by
      by_cases hK5 : row.ptIdx ∈ ptreeK5BundleIdxs
      · exact row.hK5Only hK5 obs hVal ob ws hOb hKind hInWs hW
      · exact False.elim (ptree_no_k5_of_not_mem hPiLt hK5 row.hPtDec hVal hOb hKind)
  }⟩

/-! ### Section 5: Final `K3D1DispatchSlice` Export -/

/-- Assemble `CyclicDP.Dispatch.K3D1DispatchSlice` by plugging `k3WeightedGeometricGlue_of_cover`
and `k3TreeGeometricGlue_of_cover` directly into `CyclicDP.WitnessTables.k3D1DispatchSlice_concrete`.
All module-level hypotheses are listed explicitly in the signature and discharged in `Complete`. -/
theorem k3D1DispatchSlice_final
    (hK2 : VoronoiK2OnlineUbSound)
    (hK4Side : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D →
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (hC2Le1 : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D → doublePocketCount D ≤ 1)
    (d1Payload : Payload)
    (hD1Pay : checkD1Online40RowsPayload d1Payload = true)
    (hK3WAlign : K3WeightedCoverAlignment)
    (hK3TRoute : K3TreeCoverRouting) :
    K3D1DispatchSlice :=
  k3D1DispatchSlice_concrete hK2 hK4Side hC2Le1 d1Payload hD1Pay
    (k3WeightedGeometricGlue_of_cover hK3WAlign)
    (k3TreeGeometricGlue_of_cover hK3TRoute)

end

end DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
