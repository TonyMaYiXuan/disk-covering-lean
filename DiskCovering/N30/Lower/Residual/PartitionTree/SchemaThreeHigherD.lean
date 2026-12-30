module

public import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
Constructs `PartitionTree.SchemaThreeAlign.SkelS3CoreAlign` (with exact mirror/rotation
transport via `optReflectCover` and `rotatePatch`) from a real Voronoi cover `D: C30`
for all `5/5` `(d ∈ {4, 5}, cSS ∈ {0, 1})` classes of `DPPart00..07` (`1,909/1,909`
skeletons in `SkelBank00`):

1. **Engine-0 (`cSS = 0`, unconditional — 0 open hypotheses!)**:
   - `(d=4, cSS=0, B=16, K=10, {bh, z})` (`320` sids, `f ∈ {0, 1, 2}`): `d4_cSS0_B16_K10_coreAlign`
   - `(d=4, cSS=0, B=17, K=9,  {bh, z})` (`187` sids, `f ∈ {0, 1, 2}`): `d4_cSS0_B17_K9_coreAlign`
   - `(d=5, cSS=0, B=16, K=9,  {bh, z})` (`1273` sids, `f ∈ {0, 1, 2, 3}`): `d5_cSS0_B16_K9_coreAlign`
2. **Engine-3 (`cSS = 1`, taking `K3HigherDEarCorePeelHyp` / `K3HigherDEarDegBoundsEx`)**:
   - `(d=4, cSS=1, B=16, K=10, all)` (`107` sids, `f = 1 deg ∈ [5,6]`,
     `f = 2 le2 deg ∈ [4,7] no477`, `f = 2 g3 deg ∈ [5,6]`): `d4_cSS1_B16_K10_coreAlign`
   - `(d=4, cSS=1, B=17, K=9,  all)` (`22` sids, `f = 2 deg ∈ [4,6]`): `d4_cSS1_B17_K9_coreAlign`
3. **Unified dispatcher**: `d45_coreAlign_all5_of_corePeel`.

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeHigherD

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique directed_edge_owners
   positiveTriangle_valid positiveTriangle_vertices directed_or_swap_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent faceBoundary touch touch_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (touching_faces_card_le_two edgeCoefficient edgeCoefficient_eq_filter)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (edge_has_face)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle exists_simpleCycle finRotate_val outgoing incoming)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.NativeKernel.VoronoiK2 (K2Map)
open DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves (SkelS3 decodeSkelS3 decodeSkelBankS3)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount adjacent_of_face interior_degree_ge_four
   interior_edge_second_face_of_mem mem_interiorSites_iff)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites incidentFaces siteDegree deepDegree deepShellSites pureShellSites
   singlePocketCount doublePocketCount singleEarCount quadCapCount attachedLeafCount
   oooBoundaryEdges boundaryEdgeApex boundaryEdgeApex_mem_boundary_or_shell boundaryEdgeFace_val
   disjoint_shell_deep disjoint_boundary_shell disjoint_boundary_deep
   ShellSites_subset_interior DeepSites_subset_interior ShellSites_card DeepSites_card
   shell_union_deep_eq_interior deep_site_degree_split shellNeighborDegree)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (dddFaces ddsFaces dssFaces mem_dddFaces_iff)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (deep_edge_face_double_count deepDddCount deepDdsCount deepBranchCount deep_dss_run_n2_n3_on_cover)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (deep_euler_of_connected deepRingEdges deepRingEdges_mem_iff
   DeepRingStarData deepRingEdges_star_data deepRingEdges_balanced_nonempty
   deepRingEdges_cycle_covers_all)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (interior_cycle_filling_no_untouched_shell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount extractedHShell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData centralPatch_size_eq_shellCount centralPatch_size_pos
   centralFaces centralFaces_card_eq ssoFaces sooFacesClean clean_face_partition shellRing
   dihedralShellRing dihedralShellIdx outsideFace_directedEdges)
open DiskCovering.N30.Lower.Residual.Frontend.Realization (unconditional_b16_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover canonicalDihedralHShell shellCount_pos_of_residual)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring (oooBoundaryEdges_empty_of_counts_zero)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectFaceEquiv reflectFaceEquiv_val reflectCover_ShellSites
   reflectCover_BoundarySites reflectCover_DeepSites reflectCover_shellCount
   reflectCover_deepCount reflectCover_residualTarget reflectCover_attachedLeafCount
   reflectCover_directedEdge_swap)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
  (sssFaces canonHShell insertEarList deep_shell_neighbors_eq_ddsV_image)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDCatalog
  (d4WalkTemplates d5WalkTemplates d4_ncwalks_f0_ok d4_ncwalks_f1_ok d4_ncwalks_f2_ok
   d5_ncwalks_f0_ok d5_ncwalks_f1_ok d5_ncwalks_f2_ok d5_ncwalks_f3_ok
   walkDirEdges onewayCount validOnewayForF searchNCWalks isRotRelabelOfSome hasCrossingList compPos compRunNodup compShellSees
   compHArray evalWalkComp compositions ddsV_nodup ddsF_dir_eq ddsV_vL_eq_vR_of_zero
   CycleDDSStep cycleDDSStep_idx_lt flattenCycleSteps cycle_noncrossing walk_matches_template)
open DiskCovering.N30.Lower.Residual.PartitionTree.HigherDEar
  (K3HigherDEarCorePeelHyp K3HigherDEarDegBoundsEx k3HigherDEarDegBoundsEx_of_corePeel)
open DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
  (C30 optReflectCover)
open DiskCovering.N30.Lower.Residual.PartitionTree.CoverIso (dirE cRing)
open DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeAlign
  (checkSkelS3WF skelBank_wf_of_find SkelS3CoreAlign reflectCover_oooBoundaryEdges_empty_iff)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: Pure `WalkCore → SkelBank00` Verifier (`5/5` Classes, `1,909/1,909` Skeletons) -/

/-- Canonical `(W, dddT, dInt, edges)` specifications for `d = 4` (`f ∈ {0, 1, 2}`). -/
def d4CoreSpecs (f : Nat) : List (List Nat × List (Nat × Nat × Nat) × List Nat × List (Nat × Nat)) :=
  match f with
  | 0 => [
      ([0, 1, 0, 2, 0, 3], [], [3, 1, 1, 1], [(0, 1), (0, 2), (0, 3)]),
      ([0, 1, 0, 2, 3, 2], [], [2, 1, 2, 1], [(0, 1), (0, 2), (2, 3)])
    ]
  | 1 => [
      ([0, 1, 0, 2, 3], [(0, 2, 3)], [3, 1, 2, 2], [(0, 1), (0, 2), (0, 3), (2, 3)])
    ]
  | 2 => [
      ([0, 1, 2, 3], [(0, 1, 2), (0, 2, 3)], [3, 2, 3, 2],
        [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)])
    ]
  | _ => []

/-- Canonical `(W, dddT, dInt, edges)` specifications for `d = 5` (`f ∈ {0, 1, 2, 3}`).
Fixes the `d5Specs 1` typo on `[0, 1, 0, 2, 3, 4, 2]`: `dInt = [2, 1, 3, 2, 2]`,
`edges = [(0, 1), (0, 2), (2, 3), (3, 4), (2, 4)]`. -/
def d5CoreSpecs (f : Nat) : List (List Nat × List (Nat × Nat × Nat) × List Nat × List (Nat × Nat)) :=
  match f with
  | 0 => [
      ([0, 1, 0, 2, 0, 3, 0, 4], [], [4, 1, 1, 1, 1], [(0, 1), (0, 2), (0, 3), (0, 4)]),
      ([0, 1, 0, 2, 0, 3, 4, 3], [], [3, 1, 1, 2, 1], [(0, 1), (0, 2), (0, 3), (3, 4)]),
      ([0, 1, 0, 2, 3, 4, 3, 2], [], [2, 1, 2, 2, 1], [(0, 1), (0, 2), (2, 3), (3, 4)])
    ]
  | 1 => [
      ([0, 1, 0, 2, 0, 3, 4], [(0, 3, 4)], [4, 1, 1, 2, 2],
        [(0, 1), (0, 2), (0, 3), (0, 4), (3, 4)]),
      ([0, 1, 0, 2, 3, 2, 4], [(0, 2, 4)], [3, 1, 3, 1, 2],
        [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4)]),
      ([0, 1, 0, 2, 3, 4, 2], [(2, 3, 4)], [2, 1, 3, 2, 2],
        [(0, 1), (0, 2), (2, 3), (3, 4), (2, 4)])
    ]
  | 2 => [
      ([0, 1, 0, 2, 3, 4], [(0, 2, 3), (0, 3, 4)], [4, 1, 2, 3, 2],
        [(0, 1), (0, 2), (0, 3), (0, 4), (2, 3), (3, 4)]),
      ([0, 1, 0, 2, 3, 4], [(0, 2, 4), (2, 3, 4)], [3, 1, 3, 2, 3],
        [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4), (3, 4)]),
      ([0, 1, 2, 0, 3, 4], [(0, 1, 2), (0, 3, 4)], [4, 2, 2, 2, 2],
        [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])
    ]
  | 3 => [
      ([0, 1, 2, 3, 4], [(0, 1, 2), (0, 2, 3), (0, 3, 4)], [4, 2, 3, 3, 2],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)])
    ]
  | _ => []

/-- Build `(dss, sdd)` indexed by contracted ring index `0..Kp-1` from walk `W` and gap
composition `g` (`∑ g = Kp`). -/
def buildCoreFromComp (Kp : Nat) (W g : List Nat) : Array Nat × Array (List (Nat × Nat)) :=
  let s := W.length
  let res := (List.range s).foldl (fun (dss, sdd, cur) t =>
    let u := W.getD t 0
    let v := W.getD ((t + 1) % s) 0
    let pos := cur % Kp
    let sdd' := sdd.set! pos ((v, u) :: sdd.getD pos [])
    let gt := g.getD t 0
    let dss' := (List.range gt).foldl (fun a r => a.set! ((pos + r) % Kp) v) dss
    (dss', sdd', cur + gt)) (Array.replicate Kp 0, Array.replicate Kp [], 0)
  (res.1, res.2.1)

/-- Mirror of abstract core `(dss, sdd, ddd)` under ring reversal `u ↦ Kp - 1 - u`. -/
def mirrorCore (Kp : Nat) (dss : Array Nat) (sdd : Array (List (Nat × Nat)))
    (ddd : List (Nat × Nat × Nat)) :
    Array Nat × Array (List (Nat × Nat)) × List (Nat × Nat × Nat) :=
  let dss' : Array Nat := (List.range Kp).toArray.map fun u =>
    dss.getD ((Kp - 1 - (u + 1) % Kp) % Kp) 0
  let sdd' : Array (List (Nat × Nat)) := (List.range Kp).toArray.map fun u =>
    (sdd.getD (Kp - 1 - u) []).map fun (du, dv) => (dv, du)
  let ddd' := ddd.map fun (a, b, c) => (a, c, b)
  (dss', sdd', ddd')

def cycTriEq (a b : Nat × Nat × Nat) : Bool :=
  a == b || a == (b.2.1, b.2.2, b.1) || a == (b.2.2, b.1, b.2.1)

/-- Pure non-recursive checker verifying that `sk: SkelS3` matches abstract core
`(K, d, cSS, Kp, dss, sdd, ddd, earPos)` at shift `sh` and deep permutation `perm`. -/
def checkMatchCoreAt (K d cSS Kp : Nat) (dss : Array Nat) (sdd : Array (List (Nat × Nat)))
    (ddd : List (Nat × Nat × Nat)) (earPos : Nat)
    (sk : SkelS3) (sh : Nat) (perm : List Nat) : Bool :=
  (sk.K == K) && (sk.d == d) && (sk.cSS == cSS) && (sk.Kp == Kp) &&
  (sk.dddEdgeNbrs.size == ddd.length) &&
  (sh < Kp) &&
  (perm.length == d) && (perm.eraseDups.length == perm.length) && perm.all (· < d) &&
  (if cSS == 0 then
    (sk.ears.size == 0) && (Kp == K) && (sk.i2f.toList == List.range K)
   else
    match sk.ears.toList with
    | [(rep, fm)] =>
      (Kp + 1 == K) && (rep < Kp) &&
      let fu := sk.i2f.getD rep 0
      (fm == (fu + 1) % K) &&
      (sk.i2f.toList == (List.range K).filter (· != fm)) &&
      ((rep + sh) % Kp == earPos)
    | _ => false) &&
  ((List.range Kp).all fun u =>
    perm.getD (sk.dssDeep.getD u 0) 0 == dss.getD ((u + sh) % Kp) 0) &&
  ((List.range Kp).all fun u =>
    let fu := sk.i2f.getD u 0
    let skR := (sk.sddEdgeNbrs.getD fu #[]).toList.map fun (du, dv, _, _, _) =>
      (perm.getD du 0, perm.getD dv 0)
    let cR := sdd.getD ((u + sh) % Kp) []
    (skR.length == cR.length) && skR.all (cR.contains ·) && cR.all (skR.contains ·)) &&
  (let skD := sk.dddEdgeNbrs.toList.map fun (a, b, c, _, _, _) =>
     (perm.getD a 0, perm.getD b 0, perm.getD c 0)
   ddd.all (fun t => skD.any (cycTriEq t)) && skD.all (fun t => ddd.any (cycTriEq t)))

/-- Structurally-recursive permutation generator on `0..n-1` (soundness comes solely from
`checkMatchCoreAt`). -/
def permsRange : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    (permsRange n).flatMap fun p =>
      (List.range (n + 1)).map fun i => p.take i ++ [n] ++ p.drop i

def checkOneWalkCore (sb : K2Map (Array Int) SkelS3) (hMap : K2Map (Array Int) (List Nat))
    (K d cSS : Nat) (W : List Nat) (ddd : List (Nat × Nat × Nat)) (g : List Nat) (ei : Nat) : Bool :=
  let Kp := K - cSS
  let (dss, sdd) := buildCoreFromComp Kp W g
  let (dssM, sddM, dddM) := mirrorCore Kp dss sdd ddd
  let base := (compHArray g Kp).toList
  let hKey := (if cSS == 0 then canonHShell base.toArray
    else canonHShell (insertEarList base ei).toArray).toArray.map Int.ofNat
  let eiM := (Kp + Kp - 2 - ei) % Kp
  let cands := (hMap.find? hKey).getD []
  let ps := permsRange d
  cands.any fun sid =>
    match sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] with
    | none => false
    | some sk =>
      (List.range Kp).any fun sh =>
        ps.any fun perm =>
          checkMatchCoreAt K d cSS Kp dss sdd ddd ei sk sh perm ||
          checkMatchCoreAt K d cSS Kp dssM sddM dddM eiM sk sh perm

def buildHShellSidMap (skelData : Array Int) (K d cSS f : Nat) : K2Map (Array Int) (List Nat) :=
  match DiskCovering.N30.Lower.NativeKernel.IntStream.readArray decodeSkelS3 skelData 0 with
  | none => K2Map.empty 8
  | some (sks, _) =>
    sks.foldl (fun m sk =>
      if sk.K == K && sk.d == d && sk.cSS == cSS && sk.dddEdgeNbrs.size == f then
        let key := (canonHShell sk.hShell).toArray.map Int.ofNat
        let prev := (m.find? key).getD []
        m.insert key (sk.sid :: prev)
      else m) (K2Map.empty 256)

def checkClassSkelBank (K d cSS f dMin dMax : Nat) (noAdj44 no477 : Bool) : Bool :=
  match SkelBank00.skel_bank_2054.decode with
  | none => false
  | some sd =>
    match decodeSkelBankS3 sd with
    | none => false
    | some sb =>
      let hMap := buildHShellSidMap sd K d cSS f
      let Kp := K - cSS
      let specs := if d == 4 then d4CoreSpecs f else d5CoreSpecs f
      specs.all fun (W, ddd, dInt, es) =>
        (compositions W.length Kp).all fun g =>
          match evalWalkComp d W dInt es Kp dMin dMax noAdj44 no477 g with
          | none => true
          | some _ =>
            (if cSS == 0 then [0] else List.range Kp).all fun ei =>
              checkOneWalkCore sb hMap K d cSS W ddd g ei

/-! #### Verified `native_decide` Core-Match Certificates for all `5/5` Classes. -/

theorem skelBank_d4_cSS0_K10_f0_ok : checkClassSkelBank 10 4 0 0 4 9 false false = true := by
  native_decide
theorem skelBank_d4_cSS0_K10_f1_ok : checkClassSkelBank 10 4 0 1 4 9 false false = true := by
  native_decide
theorem skelBank_d4_cSS0_K10_f2_ok : checkClassSkelBank 10 4 0 2 4 9 false false = true := by
  native_decide

theorem skelBank_d4_cSS0_K9_f0_ok : checkClassSkelBank 9 4 0 0 4 9 false false = true := by
  native_decide
theorem skelBank_d4_cSS0_K9_f1_ok : checkClassSkelBank 9 4 0 1 4 9 false false = true := by
  native_decide
theorem skelBank_d4_cSS0_K9_f2_ok : checkClassSkelBank 9 4 0 2 4 9 false false = true := by
  native_decide

theorem skelBank_d4_cSS1_K10_f1_ok : checkClassSkelBank 10 4 1 1 5 6 false false = true := by
  native_decide
theorem skelBank_d4_cSS1_K10_f2_le2_ok : checkClassSkelBank 10 4 1 2 4 7 false true = true := by
  native_decide
theorem skelBank_d4_cSS1_K10_f2_g3_ok : checkClassSkelBank 10 4 1 2 5 6 false false = true := by
  native_decide

theorem skelBank_d4_cSS1_K9_f2_ok : checkClassSkelBank 9 4 1 2 4 6 false false = true := by
  native_decide

theorem skelBank_d5_cSS0_K9_f0_ok : checkClassSkelBank 9 5 0 0 4 9 true false = true := by
  native_decide
theorem skelBank_d5_cSS0_K9_f1_ok : checkClassSkelBank 9 5 0 1 4 9 true false = true := by
  native_decide
theorem skelBank_d5_cSS0_K9_f2_ok : checkClassSkelBank 9 5 0 2 4 9 true false = true := by
  native_decide
theorem skelBank_d5_cSS0_K9_f3_ok : checkClassSkelBank 9 5 0 3 4 9 true false = true := by
  native_decide

def checkSkelBankEarSddEmpty : Bool :=
  match SkelBank00.skel_bank_2054.decode with
  | none => false
  | some sd =>
    match DiskCovering.N30.Lower.NativeKernel.IntStream.readArray decodeSkelS3 sd 0 with
    | none => false
    | some (sks, _) =>
      (sks.size == 2054) && sks.all fun sk =>
        sk.ears.all fun (_, fm) => (sk.sddEdgeNbrs.getD fm #[]).size == 0

theorem skelBank_ear_sdd_empty_ok : checkSkelBankEarSddEmpty = true := by
  native_decide

theorem skelBank_ear_sdd_empty_of_find
    {skelData : Array Int} {sb : K2Map (Array Int) SkelS3}
    (hSkDec : SkelBank00.skel_bank_2054.decode = some skelData)
    (hSb : decodeSkelBankS3 skelData = some sb)
    {key : Array Int} {sk : SkelS3} (hFind : sb.find? key = some sk)
    {rep fm : Nat} (hSE : sk.ears.toList = [(rep, fm)]) :
    (sk.sddEdgeNbrs.getD fm #[]).size = 0 := by
  let P (s : SkelS3) : Prop := ∀ rep fm, s.ears.toList = [(rep, fm)] → (s.sddEdgeNbrs.getD fm #[]).size = 0
  have h := skelBank_ear_sdd_empty_ok
  unfold checkSkelBankEarSddEmpty at h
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
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => P s) m0.buckets →
          (∀ s ∈ L, P s) →
          DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.NKK2MapEntrySound (fun _ s => P s)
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
        (fun s hs r' fm' hE' => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
          have hS := Array.all_eq_true.mp h.2 i (by simpa using hi)
          have hSEi : sks[i].ears.toList = [(r', fm')] := by simpa [Array.getElem_toList] using hE'
          have h0 := Array.all_eq_true.mp hS 0 (by rw [← Array.length_toList, hSEi]; simp)
          have hPair : sks[i].ears[0]'(by rw [← Array.length_toList, hSEi]; simp) = (r', fm') := by
            have := congrArg (fun xs : List (Nat × Nat) => xs.getD 0 (0, 0)) hSEi
            simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at this
            rwa [List.getElem?_eq_getElem (by rw [hSEi]; simp), Option.getD_some, Array.getElem_toList] at this
          rw [hPair] at h0; exact beq_iff_eq.mp h0)
      rw [Array.foldl_toList] at hEnt
      have hP : P sk := DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves.nkK2Map_find?_sound (by
        intro a b hab
        change (a.size == b.size && DiskCovering.N30.Lower.NativeKernel.IntStream.allIdx a.size fun i =>
          a.getD i 0 == b.getD i 0) = true at hab
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        have hAll : ∀ n i, DiskCovering.N30.Lower.NativeKernel.IntStream.allIdxAux n i
            (fun j => a.getD j 0 == b.getD j 0) = true →
            ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0 := by
          intro n i; induction hk : n - i generalizing i with
          | zero => intro _ _ h1 h2; omega
          | succ _ ih =>
            intro ha j hj1 hj2
            rw [DiskCovering.N30.Lower.NativeKernel.IntStream.allIdxAux] at ha
            simp only [show i < n by omega, ↓reduceIte] at ha
            cases hbi : (a.getD i 0 == b.getD i 0) with
            | false => rw [hbi] at ha; cases ha
            | true =>
              rw [hbi] at ha
              exact if hje : j = i then hje ▸ beq_iff_eq.mp hbi else ih (i + 1) (by omega) ha j (by omega) hj2
        apply Array.ext hab.1; intro i hi1 hi2
        simpa [Array.getD, hi1, hi2] using hAll a.size 0 hab.2 i (Nat.zero_le _) hi1) hEnt hFind
      exact hP rep fm hSE

theorem checkClassSkelBank_sound
    {K d cSS f dMin dMax : Nat} {noAdj44 no477 : Bool}
    (hOk : checkClassSkelBank K d cSS f dMin dMax noAdj44 no477 = true)
    {W : List Nat} {ddd : List (Nat × Nat × Nat)} {dInt : List Nat} {es : List (Nat × Nat)}
    (hSpec : (W, ddd, dInt, es) ∈ (if d == 4 then d4CoreSpecs f else d5CoreSpecs f))
    {g : List Nat} (hComp : g ∈ compositions W.length (K - cSS))
    {ch : List Nat} (hEval : evalWalkComp d W dInt es (K - cSS) dMin dMax noAdj44 no477 g = some ch)
    {ei : Nat} (hEi : ei ∈ (if cSS == 0 then [0] else List.range (K - cSS))) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (sh : Nat) (mir : Bool) (perm : List Nat),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] = some sk ∧
      checkSkelS3WF sk = true ∧
      (let Kp := K - cSS
       let (dss, sdd) := buildCoreFromComp Kp W g
       let (dssM, sddM, dddM) := mirrorCore Kp dss sdd ddd
       let eiM := (Kp + Kp - 2 - ei) % Kp
       if mir then checkMatchCoreAt K d cSS Kp dssM sddM dddM eiM sk sh perm = true
       else checkMatchCoreAt K d cSS Kp dss sdd ddd ei sk sh perm = true) := by
  unfold checkClassSkelBank at hOk
  cases hSd : SkelBank00.skel_bank_2054.decode with
  | none => rw [hSd] at hOk; cases hOk
  | some sd =>
    rw [hSd] at hOk; dsimp only at hOk
    cases hSb : decodeSkelBankS3 sd with
    | none => rw [hSb] at hOk; cases hOk
    | some sb =>
      rw [hSb] at hOk; dsimp only at hOk
      have h1 := List.all_eq_true.mp hOk _ hSpec
      have h2 := List.all_eq_true.mp h1 g hComp
      rw [hEval] at h2; dsimp only at h2
      have h3 := List.all_eq_true.mp h2 ei hEi
      unfold checkOneWalkCore at h3
      obtain ⟨sid, _, hS1⟩ := List.any_eq_true.mp h3
      cases hFind : sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] with
      | none => rw [hFind] at hS1; cases hS1
      | some sk =>
        rw [hFind] at hS1; dsimp only at hS1
        obtain ⟨sh, _, hS2⟩ := List.any_eq_true.mp hS1
        obtain ⟨perm, _, hS3⟩ := List.any_eq_true.mp hS2
        have hWF := skelBank_wf_of_find hSd hSb hFind
        rcases Bool.or_eq_true_iff.mp hS3 with hF | hT
        · exact ⟨sd, sb, sid, sk, sh, false, perm, rfl, hSb, hFind, hWF, hF⟩
        · exact ⟨sd, sb, sid, sk, sh, true, perm, rfl, hSb, hFind, hWF, hT⟩

/-! ## Section 2: Small Helpers & `reflectCover_cRing_rev` -/

private lemma getD0 {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 = xs[i]'hi := by
  simp [List.getD, hi]

private lemma mod_pred_succ {K x : Nat} (hx : x < K) : ((x + K - 1) % K + 1) % K = x := by
  rw [Nat.mod_add_mod, show x + K - 1 + 1 = x + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma mod_add_cancel' {K p x y : Nat} (hx : x < K) (hy : y < K)
    (h : (p + x) % K = (p + y) % K) : x = y := by
  have hKPos : 0 < K := by omega
  have hCan (a : Nat) (ha : a < K) : ((p + a) % K + K - p % K) % K = a := by
    have hpm : p % K < K := Nat.mod_lt p hKPos
    have hple : p % K ≤ p := Nat.mod_le p K
    rw [show (p + a) % K + K - p % K = (p + a) % K + (K - p % K) by omega,
        Nat.mod_add_mod, show p + a + (K - p % K) = a + (p - p % K) + K by omega,
        Nat.add_mod_right,
        show p - p % K = K * (p / K) by have := Nat.div_add_mod p K; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hEq := congrArg (fun z => (z + K - p % K) % K) h
  rwa [hCan x hx, hCan y hy] at hEq

private lemma mod_inv_pair {Kp u : Nat} (hu : u < Kp) :
    (Kp - 1 - (u + 1) % Kp) % Kp = (Kp + Kp - 2 - u) % Kp := by
  by_cases h1 : Kp = 1
  · subst h1; rw [show u = 0 by omega]
  · by_cases hl : u + 1 = Kp
    · rw [hl, Nat.mod_self, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : Kp - 1 < Kp),
          show Kp + Kp - 2 - u = Kp - 1 by omega,
          Nat.mod_eq_of_lt (by omega : Kp - 1 < Kp)]
    · have h2 : 2 ≤ Kp := by omega
      rw [Nat.mod_eq_of_lt (by omega : u + 1 < Kp),
          Nat.mod_eq_of_lt (by omega : Kp - 1 - (u + 1) < Kp),
          show Kp + Kp - 2 - u = (Kp - 2 - u) + Kp by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : Kp - 2 - u < Kp)]
      omega

private lemma mem_compositions' : ∀ (k rem : Nat) (g : List Nat),
    1 ≤ k → g.length = k → g.sum = rem → g ∈ compositions k rem
  | 0, _, _, hk, _, _ => by omega
  | 1, _, [x], _, _, hS => by simp at hS; subst hS; simp [compositions]
  | 1, _, [], _, hL, _ => by simp at hL
  | 1, _, _ :: _ :: _, _, hL, _ => by simp at hL
  | k + 2, rem, x :: xs, _, hL, hS =>
    List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (by simp at hS; omega),
      List.mem_map.mpr ⟨xs, mem_compositions' (k + 1) (rem - x) xs (by omega)
        (by simp at hL; omega) (by simp at hS; omega), rfl⟩⟩
  | _ + 2, _, [], _, hL, _ => by simp at hL

private lemma dir_of_two_verts' {D : C30} (f : D.Face) {a b c : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f)) (hc : c ∈ f.val)
    (hca : c ≠ a) (hcb : c ≠ b) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} := by
  let t := positiveTriangle f
  have hmem (x : Fin D.m) (hx : x ∈ f.val) : x = t.a ∨ x = t.b ∨ x = t.c := by
    rw [← positiveTriangle_vertices f] at hx
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using hx
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
  rcases hmem c hc with rfl | rfl | rfl <;>
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals try exact absurd ha.symm hca
  all_goals try exact absurd hb.symm hcb
  all_goals subst ha hb; unfold directedEdges; ext e; simp; tauto

private lemma dirE_props {D : C30} {f : D.Face} {a b : Fin D.m}
    (h : (a, b) ∈ directedEdges (positiveTriangle f)) :
    a ∈ f.val ∧ b ∈ f.val ∧ a ≠ b := by
  obtain ⟨_, _, ha, hb, hab, _⟩ := directed_edge_owners D.normalizedCover f h
  exact ⟨ha, hb, hab⟩

private lemma face_val_of_dir' {D : C30} {f : D.Face} {a b c : Fin D.m}
    (hd : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    f.val = {a, b, c} := by
  obtain ⟨ha, hb, hab⟩ := dirE_props (by rw [hd]; exact Finset.mem_insert_self _ _)
  obtain ⟨_, hc, hbc⟩ := dirE_props
    (by rw [hd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨_, _, hca⟩ := dirE_props
    (by rw [hd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, f.card]

private lemma cRing_val_eq (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (i : Fin K) :
    let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
    let hP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
    cRing D hT ha0 hK sh i = P.vertex ⟨(sh + i.val) % K, hP.symm ▸ Nat.mod_lt _ i.pos⟩ := by
  intro P hP
  unfold cRing dihedralShellRing dihedralShellIdx shellRing
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact congrArg P.vertex (Fin.ext (by simp))

private lemma cRing_congr (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) {sh1 sh2 : Nat} {i1 i2 : Fin K}
    (h : (sh1 + i1.val) % K = (sh2 + i2.val) % K) :
    cRing D hT ha0 hK sh1 i1 = cRing D hT ha0 hK sh2 i2 := by
  rw [cRing_val_eq D hT ha0 hK sh1 i1, cRing_val_eq D hT ha0 hK sh2 i2]
  exact congrArg _ (Fin.ext h)

private lemma cRing_idx_eq (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) {a b : Nat} (ha : a < K) (hb : b < K)
    (h : a = b) :
    cRing D hT ha0 hK sh ⟨a, ha⟩ = cRing D hT ha0 hK sh ⟨b, hb⟩ := by
  subst h; rfl

private lemma cRing_shell' (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) (i : Fin K) :
    cRing D hT ha0 hK sh i ∈ ShellSites D := by
  rw [cRing_val_eq D hT ha0 hK sh i]
  exact (Finset.mem_inter.mp ((extractCentralPatchData D hT (canonicalCoreCover D hT ha0)).vertex_mem _)).2

private lemma cRing_inj' (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) :
    Function.Injective (cRing D hT ha0 hK sh) := by
  intro i j hij
  rw [cRing_val_eq D hT ha0 hK sh i, cRing_val_eq D hT ha0 hK sh j] at hij
  exact Fin.ext (mod_add_cancel' i.isLt j.isLt (congrArg Fin.val
    ((extractCentralPatchData D hT (canonicalCoreCover D hT ha0)).vertex.injective hij)))

private lemma cRing_surj' (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat) {v : Fin D.m} (hv : v ∈ ShellSites D) :
    ∃ i : Fin K, cRing D hT ha0 hK sh i = v := by
  have hImg : Finset.univ.image (cRing D hT ha0 hK sh) = ShellSites D :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact cRing_shell' D hT ha0 hK sh i)
      (by rw [Finset.card_image_of_injective _ (cRing_inj' D hT ha0 hK sh), Finset.card_univ,
              Fintype.card_fin, ShellSites_card, hK])
  rw [← hImg] at hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨i, rfl⟩

/-- Exact cyclic reversal of `cRing` under `reflectCover` (independent of `supIdx`). -/
theorem reflectCover_cRing_rev (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅) {K : Nat} (hK : shellCount D = K) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' := (reflectCover_shellCount D).trans hK
    let hKP : 0 < K := hK ▸ shellCount_pos_of_residual D hT
    ∃ off : Nat, ∀ i : Fin K,
      cRing D' hT' ha0' hK' off i = cRing D hT ha0 hK 0 ⟨(K - 1 - i.val) % K, Nat.mod_lt _ hKP⟩ := by
  intro D' hT' ha0' hK' hKP
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  let P' := extractCentralPatchData D' hT' (canonicalCoreCover D' hT' ha0')
  have hP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hP' : P'.size = K := (centralPatch_size_eq_shellCount P').trans hK'
  have hClean' : oooBoundaryEdges D' = ∅ := (reflectCover_oooBoundaryEdges_empty_iff D hT.1).mpr hClean
  have hPart' := clean_face_partition D' hT' (canonicalCoreCover D' hT' ha0') P' hClean'
  have hS0 : cRing D hT ha0 hK 0 ⟨(K - 1) % K, Nat.mod_lt _ hKP⟩ ∈ ShellSites D' := by
    rw [reflectCover_ShellSites]; exact cRing_shell' D hT ha0 hK 0 _
  obtain ⟨offFin, hOff0⟩ := cRing_surj' D' hT' ha0' hK' 0 hS0
  have hOffEq : cRing D' hT' ha0' hK' offFin.val ⟨0, hKP⟩ =
      cRing D hT ha0 hK 0 ⟨(K - 1) % K, Nat.mod_lt _ hKP⟩ := by
    rw [cRing_val_eq D' hT' ha0' hK' offFin.val ⟨0, hKP⟩]
    rw [cRing_val_eq D' hT' ha0' hK' 0 offFin] at hOff0
    simpa [Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt offFin.isLt] using hOff0
  have hStep : ∀ (t : Nat) (ht : t < K),
      cRing D' hT' ha0' hK' offFin.val ⟨t, ht⟩ =
      cRing D hT ha0 hK 0 ⟨(K - 1 - t) % K, Nat.mod_lt _ hKP⟩ := by
    intro t; induction t with
    | zero => intro _; simpa using hOffEq
    | succ m ih =>
      intro hm
      have hCur := ih (by omega)
      let jPrev : Fin K := ⟨K - 2 - m, by omega⟩
      let jCur : Fin K := ⟨K - 1 - m, by omega⟩
      have hJPrevE : jPrev = ⟨(K - 2 - m) % K, Nat.mod_lt _ hKP⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hJCurE : jCur = ⟨(K - 1 - m) % K, Nat.mod_lt _ hKP⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hRotP : finRotate P.size (jPrev.cast hP.symm) = jCur.cast hP.symm :=
        Fin.ext (by rw [finRotate_val]; simp [jPrev, jCur, hP,
          Nat.mod_eq_of_lt (show K - 2 - m + 1 < K by omega)]; omega)
      let fD := P.outsideFace (jPrev.cast hP.symm)
      have hv1 : P.vertex (jPrev.cast hP.symm) = cRing D hT ha0 hK 0 jPrev := by
        rw [cRing_val_eq D hT ha0 hK 0 jPrev]
        exact congrArg P.vertex (Fin.ext (by simp [jPrev, Nat.mod_eq_of_lt (by omega : K - 2 - m < K)]))
      have hv2 : P.vertex (jCur.cast hP.symm) = cRing D hT ha0 hK 0 jCur := by
        rw [cRing_val_eq D hT ha0 hK 0 jCur]
        exact congrArg P.vertex (Fin.ext (by simp [jCur, Nat.mod_eq_of_lt (by omega : K - 1 - m < K)]))
      have hDirD : (cRing D hT ha0 hK 0 jCur, cRing D hT ha0 hK 0 jPrev) ∈ dirE fD := by
        have h1 := outsideFace_directedEdges P (jPrev.cast hP.symm)
        rw [hRotP, hv1, hv2] at h1; dsimp [dirE, fD]; rw [h1]; exact Finset.mem_insert_self _ _
      let fRefl : D'.Face := reflectFaceEquiv D fD
      have hDirR : (cRing D hT ha0 hK 0 jPrev, cRing D' hT' ha0' hK' offFin.val ⟨m, by omega⟩) ∈
          dirE fRefl := by
        rw [hCur, ← hJCurE]; exact reflectCover_directedEdge_swap D fD hDirD
      have hO : P.support (jPrev.cast hP.symm) ∈ BoundarySites D' := by
        rw [reflectCover_BoundarySites]; exact P.support_outer _
      have hOIn : P.support (jPrev.cast hP.symm) ∈ fRefl.val := by
        rw [reflectFaceEquiv_val, P.outside_vertices]; simp
      have hA_S : cRing D' hT' ha0' hK' offFin.val ⟨m, by omega⟩ ∈ ShellSites D' :=
        cRing_shell' D' hT' ha0' hK' offFin.val _
      have hB_S : cRing D hT ha0 hK 0 jPrev ∈ ShellSites D' := by
        rw [reflectCover_ShellSites]; exact cRing_shell' D hT ha0 hK 0 jPrev
      have hB_F : cRing D hT ha0 hK 0 jPrev ∈ fRefl.val :=
        (dirE_props hDirR).1
      have hA_F : cRing D' hT' ha0' hK' offFin.val ⟨m, by omega⟩ ∈ fRefl.val :=
        (dirE_props hDirR).2.1
      have hAB_ne : cRing D' hT' ha0' hK' offFin.val ⟨m, by omega⟩ ≠ cRing D hT ha0 hK 0 jPrev :=
        (dirE_props hDirR).2.2.symm
      have hfMem : fRefl ∈ centralFaces D' ∪ ssoFaces P' ∪ sooFacesClean D' := by
        rw [hPart'.2.2.2]; exact Finset.mem_univ _
      have hSSO : fRefl ∈ ssoFaces P' := by
        rcases Finset.mem_union.mp hfMem with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exfalso
            have hIn : P.support (jPrev.cast hP.symm) ∈ D'.interiorSites :=
              (Finset.mem_filter.mp h1).2 hOIn
            exact (mem_interiorSites_iff D' _).mp hIn hO
          · exact h2
        · exfalso
          obtain ⟨k, _, hkE⟩ := Finset.mem_image.mp h3
          rw [← hkE, boundaryEdgeFace_val D' k] at hA_F hB_F
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA_F hB_F
          have hNotB (x : Fin D'.m) (hx : x ∈ ShellSites D') (b : Fin D'.B) :
              x ≠ D'.boundary.owner b := fun he =>
            Finset.disjoint_left.mp (disjoint_boundary_shell D') (he ▸ D'.boundary.owner_boundary b) hx
          have h1 : cRing D' hT' ha0' hK' offFin.val ⟨m, by omega⟩ = boundaryEdgeApex D' k := by
            rcases hA_F with h | h | h
            · exact (hNotB _ hA_S k h).elim
            · exact (hNotB _ hA_S _ h).elim
            · exact h
          have h2 : cRing D hT ha0 hK 0 jPrev = boundaryEdgeApex D' k := by
            rcases hB_F with h | h | h
            · exact (hNotB _ hB_S k h).elim
            · exact (hNotB _ hB_S _ h).elim
            · exact h
          exact hAB_ne (h1.trans h2.symm)
      obtain ⟨idx, _, hIdxF⟩ := Finset.mem_image.mp hSSO
      have hDirO : (P'.vertex (finRotate P'.size idx), P'.vertex idx) ∈ dirE (P'.outsideFace idx) := by
        dsimp [dirE]; rw [outsideFace_directedEdges P' idx]
        exact Finset.mem_insert_self _ _
      have hOv := P'.outside_vertices idx
      rw [← hIdxF] at hA_F hB_F hDirR
      have hAEq : P'.vertex idx = cRing D' hT' ha0' hK' offFin.val ⟨m, by omega⟩ := by
        have hSupB := P'.support_outer idx; rw [hOv] at hA_F hB_F
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA_F hB_F
        have hA' := hA_F.elim Or.inl fun h => h.elim Or.inr fun hb =>
          (Finset.disjoint_left.mp (disjoint_boundary_shell D') (hb ▸ hSupB) hA_S).elim
        have hB' := hB_F.elim Or.inl fun h => h.elim Or.inr fun hb =>
          (Finset.disjoint_left.mp (disjoint_boundary_shell D') (hb ▸ hSupB) hB_S).elim
        rcases hA' with h1 | h1
        · exact h1.symm
        · rcases hB' with h2 | h2
          · exfalso; rw [← h2, ← h1] at hDirO
            exact positive_no_reverse D'.normalizedCover (P'.outsideFace idx) hDirR hDirO
          · exact absurd (h1.trans h2.symm) hAB_ne
      have hBEq : P'.vertex (finRotate P'.size idx) = cRing D hT ha0 hK 0 jPrev := by
        have hSupB := P'.support_outer idx; rw [hOv] at hB_F
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB_F
        rcases hB_F with h | h | hb
        · exact absurd (hAEq.symm.trans h.symm) hAB_ne
        · exact h.symm
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D') (hb ▸ hSupB) hB_S).elim
      have hIdxEq : idx = ⟨(offFin.val + m) % P'.size, Nat.mod_lt _ (centralPatch_size_pos D' hT' P')⟩ := by
        apply P'.vertex.injective
        rw [hAEq, cRing_val_eq D' hT' ha0' hK' offFin.val ⟨m, by omega⟩]
        exact congrArg P'.vertex (Fin.ext (by simp [hP']))
      have hNextV : P'.vertex (finRotate P'.size idx) =
          cRing D' hT' ha0' hK' offFin.val ⟨m + 1, hm⟩ := by
        rw [hIdxEq, cRing_val_eq D' hT' ha0' hK' offFin.val ⟨m + 1, hm⟩]
        exact congrArg P'.vertex (Fin.ext (by rw [finRotate_val]; simp [hP', Nat.mod_add_mod, Nat.add_assoc]))
      rw [← hNextV, hBEq, hJPrevE]
      exact cRing_idx_eq D hT ha0 hK 0 _ _ (congrArg (· % K) (by omega))
  exact ⟨offFin.val, fun i => hStep i.val i.isLt⟩

/-! ## Section 3: `WalkCore`, `walkCore_mirror`, and `walkCore_to_skelS3CoreAlign` -/

/-- Pure geometric core alignment record for ANY `d ∈ {4, 5}, cSS ∈ {0, 1}` Voronoi cover `D`,
before matching against a specific `SkelS3` from `SkelBank00`. -/
structure WalkCore (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (K d cSS : Nat) (hK : shellCount D = K) (hd : deepCount D = d) (sh : Nat) : Type where
  Kp : Nat
  hKp : Kp + cSS = K
  hKpPos : 0 < Kp
  hdPos : 0 < d
  i2f : List Nat
  hI2fLen : i2f.length = Kp
  hI2fLt : ∀ (u : Nat), u < Kp → i2f.getD u 0 < K
  ears : List (Nat × Nat)
  hEars : if cSS = 0 then ears = [] ∧ Kp = K ∧ i2f = List.range K
          else ∃ rep fm, ears = [(rep, fm)] ∧ Kp + 1 = K ∧ rep < Kp ∧
            fm = (i2f.getD rep 0 + 1) % K ∧ i2f = (List.range K).filter (· != fm)
  deepBij : Fin d ≃ {v : Fin D.m // v ∈ DeepSites D}
  dss : Array Nat
  sdd : Array (List (Nat × Nat))
  ddd : List (Nat × Nat × Nat)
  hDssSz : dss.size = Kp
  hSddSz : sdd.size = Kp
  hSddNd : ∀ u < Kp, (sdd.getD u []).Nodup
  hDddNd : ddd.Nodup
  hDddDisj : ∀ i j : Fin ddd.length, i ≠ j → ¬ (cycTriEq ddd[i] ddd[j] = true)
  dssFace : Fin Kp → D.Face
  sddFace : (u : Fin Kp) → Fin (sdd.getD u.val []).length → D.Face
  dddFace : Fin ddd.length → D.Face
  earFace : Fin ears.length → D.Face
  hDSS_dir : ∀ u : Fin Kp,
    let sAt idx := cRing D hT ha0 hK sh ⟨idx % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    let z k := (deepBij ⟨k % d, Nat.mod_lt _ hdPos⟩).val
    dirE (dssFace u) =
      {(sAt (i2f.getD u.val 0), sAt (i2f.getD ((u.val + 1) % Kp) 0)),
       (sAt (i2f.getD ((u.val + 1) % Kp) 0), z (dss.getD u.val 0)),
       (z (dss.getD u.val 0), sAt (i2f.getD u.val 0))}
  hDSS_inj : Function.Injective dssFace
  hSDD_dir : ∀ (u : Fin Kp) (r : Fin (sdd.getD u.val []).length),
    let (du, dv) := (sdd.getD u.val []).getD r.val (0, 0)
    let s := cRing D hT ha0 hK sh ⟨i2f.getD u.val 0 % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    let z k := (deepBij ⟨k % d, Nat.mod_lt _ hdPos⟩).val
    dirE (sddFace u r) = {(s, z du), (z du, z dv), (z dv, s)}
  hSDD_inj : ∀ (u1 u2 : Fin Kp) r1 r2, sddFace u1 r1 = sddFace u2 r2 → u1 = u2 ∧ r1.val = r2.val
  hDDD_dir : ∀ j : Fin ddd.length,
    let (d0, d1, d2) := ddd[j]
    let z k := (deepBij ⟨k % d, Nat.mod_lt _ hdPos⟩).val
    dirE (dddFace j) = {(z d0, z d1), (z d1, z d2), (z d2, z d0)}
  hDDD_inj : Function.Injective dddFace
  hEar_dir : ∀ e : Fin ears.length,
    let (rep, fm) := ears[e]
    let sAt idx := cRing D hT ha0 hK sh ⟨idx % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
    dirE (earFace e) =
      {(sAt (i2f.getD rep 0), sAt fm),
       (sAt fm, sAt (i2f.getD ((rep + 1) % Kp) 0)),
       (sAt (i2f.getD ((rep + 1) % Kp) 0), sAt (i2f.getD rep 0))}
  hEar_inj : Function.Injective earFace

private lemma list_nodup_of_eraseDups_len {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.eraseDups.length = xs.length) : xs.Nodup := by
  have hLenF : ∀ (ys : List α) (a : α), a ∈ ys → (ys.filter (fun b => !b == a)).length < ys.length := by
    intro ys a; induction ys with
    | nil => intro ha; cases ha
    | cons b bs ih =>
      intro ha; simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hb
      · simp; exact List.length_filter_le (fun x => !x == a) bs
      · have h1 := ih hb
        split_ifs
        · simp only [List.length_cons]; omega
        · omega
  have hSubLen : ∀ (n : Nat) (ys : List α), ys.length ≤ n → ys.eraseDups.length ≤ ys.length := by
    intro n; induction n with
    | zero => intro ys h; cases ys with | nil => simp | cons _ _ => simp at h
    | succ m ih =>
      intro ys h
      cases ys with
      | nil => simp
      | cons a as =>
        have hED : (a :: as).eraseDups = a :: (as.filter (fun b => !b == a)).eraseDups := by
          simp [List.eraseDups_cons]
        rw [hED, List.length_cons, List.length_cons]
        have hFL : (as.filter (fun b => !b == a)).length ≤ m :=
          (List.length_filter_le _ as).trans (by simp at h; omega)
        have h1 := ih _ hFL
        have h2 := List.length_filter_le (fun b => !b == a) as
        omega
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have hED : (a :: as).eraseDups = a :: (as.filter (fun b => !b == a)).eraseDups := by
      simp [List.eraseDups_cons]
    rw [hED, List.length_cons, List.length_cons] at h
    have hFLe : (as.filter (fun b => !b == a)).eraseDups.length ≤ (as.filter (fun b => !b == a)).length :=
      hSubLen _ _ le_rfl
    have hNotMem : a ∉ as := fun ha => by have := hLenF as a ha; omega
    have hFiltEq : as.filter (fun b => !b == a) = as :=
      List.filter_eq_self.mpr fun x hx => by simp [show x ≠ a from fun e => hNotMem (e ▸ hx)]
    rw [hFiltEq] at h
    exact List.nodup_cons.mpr ⟨hNotMem, ih (by omega)⟩

private noncomputable def perm_to_equiv {d : Nat} {perm : List Nat}
    (hLen : perm.length = d) (hNd : perm.Nodup) (hLt : ∀ x ∈ perm, x < d) :
    Fin d ≃ Fin d :=
  Equiv.ofBijective (fun j => ⟨perm.getD j.val 0, by
      have : j.val < perm.length := hLen ▸ j.isLt
      rw [List.getD_eq_getElem _ _ this]; exact hLt _ (List.getElem_mem this)⟩)
    (Finite.injective_iff_bijective.mp fun i j hij => by
      have h1 : i.val < perm.length := hLen ▸ i.isLt
      have h2 : j.val < perm.length := hLen ▸ j.isLt
      have hEq : perm[i.val]'h1 = perm[j.val]'h2 := by
        have := congrArg Fin.val hij
        dsimp only at this
        rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
      exact Fin.ext ((List.Nodup.getElem_inj_iff hNd).mp hEq))

private lemma filter_range_eq_split {K f0 : Nat} (hf0 : f0 < K) :
    (List.range K).filter (· != f0) =
      List.range f0 ++ (List.range (K - 1 - f0)).map (f0 + 1 + ·) := by
  have hEqSp : List.range K =
      List.range f0 ++ [f0] ++ (List.range (K - 1 - f0)).map (f0 + 1 + ·) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2; simp only [List.getElem_range]
      by_cases c1 : i < f0
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
      · by_cases c2 : i = f0
        · subst c2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hEqSp, List.filter_append, List.filter_append]
  have hA : (List.range f0).filter (· != f0) = List.range f0 :=
    List.filter_eq_self.mpr fun x hx => by simp [Nat.ne_of_lt (List.mem_range.mp hx)]
  have hB : ([f0] : List Nat).filter (· != f0) = [] := by simp
  have hC : ((List.range (K - 1 - f0)).map (f0 + 1 + ·)).filter (· != f0) =
      (List.range (K - 1 - f0)).map (f0 + 1 + ·) :=
    List.filter_eq_self.mpr fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp; omega
  rw [hA, hB, hC]; simp

private lemma filter_range_length {K f0 : Nat} (hf0 : f0 < K) :
    ((List.range K).filter (· != f0)).length = K - 1 := by
  rw [filter_range_eq_split hf0]; simp; omega

private lemma filt_range_getD {K f0 k : Nat} (hf0 : f0 < K) (hk : k < K - 1) :
    ((List.range K).filter (· != f0)).getD k 0 = if k < f0 then k else k + 1 := by
  rw [filter_range_eq_split hf0]
  have hLen : (List.range f0 ++ (List.range (K - 1 - f0)).map (f0 + 1 + ·)).length = K - 1 := by
    simp; omega
  rw [List.getD_eq_getElem _ _ (by rw [hLen]; exact hk)]
  by_cases c1 : k < f0
  · rw [ite_eq_left c1, List.getElem_append_left (by simp; exact c1)]; simp
  · rw [ite_eq_right c1, List.getElem_append_right (by simp; omega)]; simp; omega

private lemma i2f_shift_at {K f0 r0 m : Nat} (hK2 : 2 ≤ K) (hf0 : f0 < K) (hr0 : r0 < K - 1)
    (hF0 : f0 = (((List.range K).filter (· != f0)).getD r0 0 + 1) % K) (hm : m < K - 1) :
    ((List.range K).filter (· != f0)).getD ((r0 + 1 + m) % (K - 1)) 0 = (f0 + 1 + m) % K := by
  have hR0 : r0 = if f0 = 0 then K - 2 else f0 - 1 := by
    rw [filt_range_getD hf0 hr0] at hF0
    by_cases hf0z : f0 = 0
    · subst hf0z; simp only [↓reduceIte, show ¬(r0 < 0) by omega] at hF0 ⊢
      by_cases h1 : r0 + 2 < K
      · rw [Nat.mod_eq_of_lt h1] at hF0; omega
      · rw [show r0 + 2 = (r0 + 2 - K) + K by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hF0; omega
    · simp only [hf0z, ↓reduceIte]
      split_ifs at hF0 with hrlt
      · rw [Nat.mod_eq_of_lt (by omega)] at hF0; omega
      · by_cases h1 : r0 + 2 < K
        · rw [Nat.mod_eq_of_lt h1] at hF0; omega
        · rw [show r0 + 2 = K by omega, Nat.mod_self] at hF0; omega
  rw [filt_range_getD hf0 (Nat.mod_lt _ (by omega)), hR0]
  by_cases hf0z : f0 = 0
  · subst hf0z; simp only [↓reduceIte]
    have h1 : (K - 2 + 1 + m) % (K - 1) = m := by
      rw [show K - 2 + 1 + m = m + (K - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    rw [h1, ite_eq_right (by omega : ¬(m < 0)), Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 + m < K)]; omega
  · simp only [hf0z, ↓reduceIte]
    by_cases c1 : f0 + m < K - 1
    · have h1 : (f0 - 1 + 1 + m) % (K - 1) = f0 + m := by
        rw [show f0 - 1 + 1 + m = f0 + m by omega, Nat.mod_eq_of_lt c1]
      rw [h1, ite_eq_right (by omega : ¬(f0 + m < f0)),
          Nat.mod_eq_of_lt (by omega : f0 + 1 + m < K)]; omega
    · have h1 : (f0 - 1 + 1 + m) % (K - 1) = f0 + m - (K - 1) := by
        rw [show f0 - 1 + 1 + m = (f0 + m - (K - 1)) + (K - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, ite_eq_left (by omega : f0 + m - (K - 1) < f0),
          show f0 + 1 + m = (f0 + m - (K - 1)) + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_self_lt {a K : Nat} (h1 : K ≤ a) (h2 : a < 2 * K) :
    a % K = a - K := by
  have h : a = (a - K) + K := by omega
  have hM := congrArg (· % K) h
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - K < K)] at hM
  exact hM

set_option maxHeartbeats 800000 in
/-- Transport a `WalkCore` on `D` directly to a mirrored `WalkCore` on `reflectCover D`. -/
theorem walkCore_mirror
    {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hClean : oooBoundaryEdges D = ∅)
    {K d cSS : Nat} {hK : shellCount D = K} {hd : deepCount D = d} {shW : Nat}
    (wc : WalkCore D hT ha0 K d cSS hK hd shW)
    (hCSS : cSS = 0 ∨ cSS = 1) :
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' := (reflectCover_shellCount D).trans hK
    let hd' := (reflectCover_deepCount D).trans hd
    let m := mirrorCore wc.Kp wc.dss wc.sdd wc.ddd
    ∃ (shM : Nat) (wc' : WalkCore D' hT' ha0' K d cSS hK' hd' shM),
      wc'.Kp = wc.Kp ∧ wc'.dss = m.1 ∧ wc'.sdd = m.2.1 ∧ wc'.ddd = m.2.2 ∧
      (cSS = 1 → ∃ rep fm rep' fm', wc.ears = [(rep, fm)] ∧ wc'.ears = [(rep', fm')] ∧
        rep' = (wc.Kp + wc.Kp - 2 - rep) % wc.Kp) := by
  intro D' hT' ha0' hK' hd' m
  have hKP : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hKpP : 0 < wc.Kp := wc.hKpPos
  obtain ⟨off, hOff⟩ := reflectCover_cRing_rev D hT ha0 hClean hK
  let off' := (off + K - shW % K) % K
  have hRevSh (idx : Nat) (hIdx : idx < K) :
      cRing D' hT' ha0' hK' off' ⟨idx, hIdx⟩ =
      cRing D hT ha0 hK shW ⟨(K - 1 - idx) % K, Nat.mod_lt _ hKP⟩ := by
    have h1 : cRing D' hT' ha0' hK' off' ⟨idx, hIdx⟩ =
        cRing D' hT' ha0' hK' off ⟨(idx + K - shW % K) % K, Nat.mod_lt _ hKP⟩ := by
      unfold cRing dihedralShellRing dihedralShellIdx
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; apply Fin.ext
      change (off' + idx) % K = (off + (idx + K - shW % K) % K) % K
      dsimp only [off']
      have hsw := Nat.mod_lt shW hKP
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      exact congrArg (· % K) (by omega)
    rw [h1, hOff]
    unfold cRing dihedralShellRing dihedralShellIdx
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; apply Fin.ext
    change (0 + (K - 1 - (idx + K - shW % K) % K) % K) % K = (shW + (K - 1 - idx) % K) % K
    rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ hKP), Nat.add_mod_mod]
    have hsm := Nat.mod_lt shW hKP
    have hple := Nat.mod_le shW K
    have hM1 : (idx + K - shW % K) % K =
        if shW % K ≤ idx then idx - shW % K else idx + K - shW % K := by
      by_cases hle : shW % K ≤ idx
      · rw [ite_eq_left hle, show idx + K - shW % K = (idx - shW % K) + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hle, Nat.mod_eq_of_lt (by omega)]
    rw [hM1]; split_ifs with hle
    · rw [show K - 1 - (idx - shW % K) = K - 1 - idx + shW % K by omega,
          Nat.add_mod_mod]
      exact congrArg (· % K) (by omega)
    · rw [show K - 1 - (idx + K - shW % K) = shW % K - 1 - idx by omega,
          show shW + (K - 1 - idx) = (shW % K - 1 - idx) + K + K * (shW / K) by
            have := Nat.div_add_mod shW K; omega,
          Nat.add_mul_mod_self_left, Nat.add_mod_right]
  have hMirrorD : ∀ (f : D.Face) {a b c : Fin D.m},
      dirE f = {(a, b), (b, c), (c, a)} →
      dirE (reflectFaceEquiv D f) = {(a, c), (c, b), (b, a)} := fun f a b c hd => by
    have hAB : (a, b) ∈ directedEdges (positiveTriangle f) := by
      change (a, b) ∈ dirE f; rw [hd]; simp
    have hBC : (b, c) ∈ directedEdges (positiveTriangle f) := by
      change (b, c) ∈ dirE f; rw [hd]; simp
    have hCA : (c, a) ∈ directedEdges (positiveTriangle f) := by
      change (c, a) ∈ dirE f; rw [hd]; simp
    have h1 := reflectCover_directedEdge_swap D f hAB
    obtain ⟨_, _, _, hc, h23, _⟩ := directed_edge_owners D.normalizedCover f hBC
    obtain ⟨_, _, _, _, h31, _⟩ := directed_edge_owners D.normalizedCover f hCA
    have hcF : c ∈ (reflectFaceEquiv D f).val := by rw [reflectFaceEquiv_val]; exact hc
    have hRes := dir_of_two_verts' (reflectFaceEquiv D f) h1 hcF h23.symm h31
    dsimp [dirE]; rw [hRes]; ext x; simp; tauto
  let hDeepBij' : Fin d ≃ {v : Fin D'.m // v ∈ DeepSites D'} :=
    wc.deepBij.trans (Equiv.subtypeEquivRight fun v => by rw [reflectCover_DeepSites])
  have hM1Sz : m.1.size = wc.Kp := by simp [m, mirrorCore]
  have hM2Sz : m.2.1.size = wc.Kp := by simp [m, mirrorCore]
  have hM1At (u : Nat) (hu : u < wc.Kp) :
      m.1.getD u 0 = wc.dss.getD ((wc.Kp - 1 - (u + 1) % wc.Kp) % wc.Kp) 0 := by
    simp [m, mirrorCore, Array.getD, hu]
  have hM2At (u : Nat) (hu : u < wc.Kp) :
      m.2.1.getD u [] = (wc.sdd.getD (wc.Kp - 1 - u) []).map fun (du, dv) => (dv, du) := by
    simp [m, mirrorCore, Array.getD, hu]
  have hM3Len : m.2.2.length = wc.ddd.length := by simp [m, mirrorCore]
  have hSddNd' : ∀ u < wc.Kp, (m.2.1.getD u []).Nodup := fun u hu => by
    rw [hM2At u hu]
    exact (wc.hSddNd (wc.Kp - 1 - u) (by omega)).map fun (a, b) (c, d) h => by
      simp at h; exact Prod.ext h.2 h.1
  have hDddNd' : m.2.2.Nodup :=
    wc.hDddNd.map fun (a, b, c) (x, y, z) h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  have hDddDisj' : ∀ i j : Fin m.2.2.length, i ≠ j → ¬ (cycTriEq m.2.2[i] m.2.2[j] = true) :=
    fun i j hij h => wc.hDddDisj ⟨i.val, hM3Len ▸ i.isLt⟩ ⟨j.val, hM3Len ▸ j.isLt⟩
      (fun he => hij (Fin.ext (by simpa using congrArg Fin.val he))) (by
        have hI : m.2.2[i] = (wc.ddd[i.val]'(hM3Len ▸ i.isLt) |> fun (a, b, c) => (a, c, b)) := by
          change (wc.ddd.map fun (a, b, c) => (a, c, b))[i.val] = _; rw [List.getElem_map]
        have hJ : m.2.2[j] = (wc.ddd[j.val]'(hM3Len ▸ j.isLt) |> fun (a, b, c) => (a, c, b)) := by
          change (wc.ddd.map fun (a, b, c) => (a, c, b))[j.val] = _; rw [List.getElem_map]
        rw [hI, hJ] at h
        unfold cycTriEq at h ⊢
        rcases hA : wc.ddd[i.val]'(hM3Len ▸ i.isLt) with ⟨a1, a2, a3⟩
        rcases hB : wc.ddd[j.val]'(hM3Len ▸ j.isLt) with ⟨b1, b2, b3⟩
        rw [hA, hB] at h; dsimp only at h
        simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h ⊢
        rcases h with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩ <;> simp)
  have hDssInjAux : ∀ u1 u2 : Fin wc.Kp,
      (wc.Kp - 1 - (u1.val + 1) % wc.Kp) % wc.Kp =
      (wc.Kp - 1 - (u2.val + 1) % wc.Kp) % wc.Kp → u1 = u2 := fun u1 u2 hV => by
    by_cases hKp1 : wc.Kp = 1
    · exact Fin.ext (by have := u1.isLt; have := u2.isLt; omega)
    have hKp2 : 2 ≤ wc.Kp := by omega
    rw [mod_inv_pair u1.isLt, mod_inv_pair u2.isLt] at hV
    have h1 := u1.isLt; have h2 := u2.isLt
    by_cases c1 : u1.val + 1 = wc.Kp <;> by_cases c2 : u2.val + 1 = wc.Kp
    · exact Fin.ext (by omega)
    · rw [show wc.Kp + wc.Kp - 2 - u1.val = wc.Kp - 1 by omega,
          Nat.mod_eq_of_lt (by omega : wc.Kp - 1 < wc.Kp),
          show wc.Kp + wc.Kp - 2 - u2.val = (wc.Kp - 2 - u2.val) + wc.Kp by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - u2.val < wc.Kp)] at hV; omega
    · rw [show wc.Kp + wc.Kp - 2 - u2.val = wc.Kp - 1 by omega,
          Nat.mod_eq_of_lt (by omega : wc.Kp - 1 < wc.Kp),
          show wc.Kp + wc.Kp - 2 - u1.val = (wc.Kp - 2 - u1.val) + wc.Kp by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - u1.val < wc.Kp)] at hV; omega
    · rw [show wc.Kp + wc.Kp - 2 - u1.val = (wc.Kp - 2 - u1.val) + wc.Kp by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - u1.val < wc.Kp),
          show wc.Kp + wc.Kp - 2 - u2.val = (wc.Kp - 2 - u2.val) + wc.Kp by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - u2.val < wc.Kp)] at hV
      exact Fin.ext (by omega)
  rcases hCSS with rfl | rfl
  · have hWcE := wc.hEars; simp only [↓reduceIte] at hWcE
    refine ⟨off', {
      Kp := wc.Kp, hKp := wc.hKp, hKpPos := wc.hKpPos, hdPos := wc.hdPos,
      i2f := wc.i2f, hI2fLen := wc.hI2fLen, hI2fLt := wc.hI2fLt, ears := [],
      hEars := by simp [hWcE],
      deepBij := hDeepBij', dss := m.1, sdd := m.2.1, ddd := m.2.2,
      hDssSz := hM1Sz, hSddSz := hM2Sz, hSddNd := hSddNd', hDddNd := hDddNd',
      hDddDisj := hDddDisj',
      dssFace := fun u => reflectFaceEquiv D
        (wc.dssFace ⟨(wc.Kp - 1 - (u.val + 1) % wc.Kp) % wc.Kp, Nat.mod_lt _ hKpP⟩),
      sddFace := fun u r => reflectFaceEquiv D
        (wc.sddFace ⟨wc.Kp - 1 - u.val, by have := u.isLt; omega⟩
          ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (by rw [hM2At u.val u.isLt, List.length_map])⟩),
      dddFace := fun j => reflectFaceEquiv D (wc.dddFace ⟨j.val, hM3Len ▸ j.isLt⟩),
      earFace := fun e => absurd e.isLt (by simp),
      hDSS_dir := fun u => by
        dsimp only
        let uPrev := (wc.Kp - 1 - (u.val + 1) % wc.Kp) % wc.Kp
        have hUPrevLt : uPrev < wc.Kp := Nat.mod_lt _ hKpP
        have hUPrev1 : (uPrev + 1) % wc.Kp = wc.Kp - 1 - u.val := by
          dsimp [uPrev]
          by_cases hl : u.val + 1 = wc.Kp
          · rw [hl, Nat.mod_self, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : wc.Kp - 1 < wc.Kp),
                show wc.Kp - 1 + 1 = wc.Kp by omega, Nat.mod_self]; omega
          · have hu1 := u.isLt
            rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < wc.Kp),
                Nat.mod_eq_of_lt (by omega : wc.Kp - 1 - (u.val + 1) < wc.Kp),
                Nat.mod_eq_of_lt (by omega : wc.Kp - 1 - (u.val + 1) + 1 < wc.Kp)]
            omega
        have hKpEq : wc.Kp = K := hWcE.2.1
        have hIAt (x : Nat) (hx : x < K) : wc.i2f.getD x 0 = x := by
          rw [hWcE.2.2, getD0 (by rw [List.length_range]; exact hx), List.getElem_range]
        have hU_K : u.val < K := by have := u.isLt; omega
        have hU1_K : (u.val + 1) % wc.Kp < K := by have := Nat.mod_lt (u.val + 1) hKpP; omega
        have hUP_K : uPrev < K := by omega
        have hUP1_K : (uPrev + 1) % wc.Kp < K := by have := Nat.mod_lt (uPrev + 1) hKpP; omega
        have hD := hMirrorD _ (wc.hDSS_dir ⟨uPrev, hUPrevLt⟩); dsimp only at hD
        have hCU : cRing D' hT' ha0' hK' off' ⟨wc.i2f.getD u.val 0 % K, Nat.mod_lt _ hKP⟩ =
            cRing D hT ha0 hK shW ⟨wc.i2f.getD ((uPrev + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKP⟩ := by
          rw [cRing_idx_eq D' hT' ha0' hK' off' _ hU_K (by rw [hIAt u.val hU_K, Nat.mod_eq_of_lt hU_K]),
              hRevSh u.val hU_K]
          exact cRing_idx_eq D hT ha0 hK shW _ _ (by
            rw [hIAt ((uPrev + 1) % wc.Kp) hUP1_K, hUPrev1,
                Nat.mod_eq_of_lt (by have := u.isLt; omega : wc.Kp - 1 - u.val < K),
                Nat.mod_eq_of_lt (by have := u.isLt; omega : K - 1 - u.val < K)]
            omega)
        have hCU1 : cRing D' hT' ha0' hK' off' ⟨wc.i2f.getD ((u.val + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKP⟩ =
            cRing D hT ha0 hK shW ⟨wc.i2f.getD uPrev 0 % K, Nat.mod_lt _ hKP⟩ := by
          rw [cRing_idx_eq D' hT' ha0' hK' off' _ hU1_K (by rw [hIAt ((u.val + 1) % wc.Kp) hU1_K, Nat.mod_eq_of_lt hU1_K]),
              hRevSh ((u.val + 1) % wc.Kp) hU1_K]
          exact cRing_idx_eq D hT ha0 hK shW _ _ (by
            rw [hIAt uPrev hUP_K, Nat.mod_eq_of_lt hUP_K]
            dsimp [uPrev]
            generalize (u.val + 1) % wc.Kp = q
            rw [hKpEq])
        rw [hM1At u.val u.isLt, hCU, hCU1, hD]
        have hDeepEq : (hDeepBij' ⟨wc.dss.getD uPrev 0 % d, Nat.mod_lt _ wc.hdPos⟩).val =
            (wc.deepBij ⟨wc.dss.getD uPrev 0 % d, Nat.mod_lt _ wc.hdPos⟩).val := rfl
        rw [hDeepEq]
        exact Finset.ext fun x => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl),
      hDSS_inj := fun u1 u2 hEq => by
        have hV := congrArg Fin.val (wc.hDSS_inj ((reflectFaceEquiv D).injective hEq))
        exact hDssInjAux u1 u2 hV,
      hSDD_dir := fun u r => by
        dsimp only
        have hrL : r.val < (wc.sdd.getD (wc.Kp - 1 - u.val) []).length :=
          Nat.lt_of_lt_of_eq r.isLt (by rw [hM2At u.val u.isLt, List.length_map])
        have hKpEq : wc.Kp = K := hWcE.2.1
        have hIAt (x : Nat) (hx : x < K) : wc.i2f.getD x 0 = x := by
          rw [hWcE.2.2, getD0 (by rw [List.length_range]; exact hx), List.getElem_range]
        have hD := hMirrorD _ (wc.hSDD_dir ⟨wc.Kp - 1 - u.val, by have := u.isLt; omega⟩ ⟨r.val, hrL⟩)
        dsimp only at hD
        have hPair : (m.2.1.getD u.val []).getD r.val (0, 0) =
            ((wc.sdd.getD (wc.Kp - 1 - u.val) []).getD r.val (0, 0)).swap := by
          have h1 : r.val < (m.2.1.getD u.val []).length := r.isLt
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hrL]
          have hEqM : m.2.1.getD u.val [] = (wc.sdd.getD (wc.Kp - 1 - u.val) []).map fun (du, dv) => (dv, du) :=
            hM2At u.val u.isLt
          have hG : ∀ (l1 l2 : List (Nat × Nat)) (_ : l1 = l2) (k : Nat)
              (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k]'hk1 = l2[k]'hk2 := by
            rintro _ _ rfl _ _ _; rfl
          rw [hG _ _ hEqM r.val h1 (by rw [List.length_map]; exact hrL), List.getElem_map]
          cases (wc.sdd.getD (wc.Kp - 1 - u.val) [])[r.val]; rfl
        have hU_K : u.val < K := by have := u.isLt; omega
        have hUR_K : wc.Kp - 1 - u.val < K := by have := u.isLt; omega
        have hCU : cRing D' hT' ha0' hK' off' ⟨wc.i2f.getD u.val 0 % K, Nat.mod_lt _ hKP⟩ =
            cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩ := by
          rw [cRing_idx_eq D' hT' ha0' hK' off' _ hU_K (by rw [hIAt u.val hU_K, Nat.mod_eq_of_lt hU_K]), hRevSh u.val hU_K]
          exact cRing_idx_eq D hT ha0 hK shW _ _ (by
            rw [hIAt (wc.Kp - 1 - u.val) hUR_K, Nat.mod_eq_of_lt hUR_K,
                Nat.mod_eq_of_lt (by have := u.isLt; omega : K - 1 - u.val < K)]
            omega)
        rw [hPair, hCU, hD]
        have hEqDeep : ∀ k : Nat, (hDeepBij' ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val =
            (wc.deepBij ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val := fun _ => rfl
        simp only [hEqDeep]
        have hGoal : ∀ (q1 q2 : Nat × Nat), q1 = q2 →
            ({(cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩,
               (wc.deepBij ⟨q1.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q1.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               (wc.deepBij ⟨q1.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q1.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩)} : Finset _) =
            {(cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩,
               (wc.deepBij ⟨q2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               (wc.deepBij ⟨q2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩)} := by
          rintro _ _ rfl; rfl
        exact hGoal _ _ (by
          rw [List.getD_eq_getElem?_getD]
          cases (wc.sdd.getD (wc.Kp - 1 - u.val) [])[r.val]? <;> rfl),
      hSDD_inj := fun u1 u2 r1 r2 hEq => by
        obtain ⟨hu, hr⟩ := wc.hSDD_inj _ _ _ _ ((reflectFaceEquiv D).injective hEq)
        have huv := congrArg Fin.val hu; dsimp only at huv
        exact ⟨Fin.ext (by have := u1.isLt; have := u2.isLt; omega), hr⟩,
      hDDD_dir := fun j => by
        dsimp only; have hD := hMirrorD _ (wc.hDDD_dir ⟨j.val, hM3Len ▸ j.isLt⟩)
        have hEqM : m.2.2[j] = (wc.ddd[j.val]'(hM3Len ▸ j.isLt) |> fun (a, b, c) => (a, c, b)) := by
          change (wc.ddd.map fun (a, b, c) => (a, c, b))[j.val] = _; rw [List.getElem_map]
        rw [hEqM]
        have hEqDeep : ∀ k : Nat, (hDeepBij' ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val =
            (wc.deepBij ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val := fun _ => rfl
        have hD' : ∀ (t : Nat × Nat × Nat), wc.ddd[j.val]'(hM3Len ▸ j.isLt) = t →
            dirE (reflectFaceEquiv D (wc.dddFace ⟨j.val, hM3Len ▸ j.isLt⟩)) =
            {((wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
              (wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
             ((wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
              (wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
             ((wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
              (wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val)} := fun t ht => by
          have : dirE (wc.dddFace ⟨j.val, hM3Len ▸ j.isLt⟩) =
              {((wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
                (wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
               ((wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
                (wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
               ((wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
                (wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val)} := by
            rw [← ht]; exact wc.hDDD_dir ⟨j.val, hM3Len ▸ j.isLt⟩
          exact hMirrorD _ this
        rcases hQ : wc.ddd[j.val]'(hM3Len ▸ j.isLt) with ⟨a, b, c⟩
        rw [hD' (a, b, c) hQ]
        dsimp only
        rw [hEqDeep a, hEqDeep b, hEqDeep c],
      hDDD_inj := fun j1 j2 hEq =>
        Fin.ext (by simpa using congrArg Fin.val (wc.hDDD_inj ((reflectFaceEquiv D).injective hEq))),
      hEar_dir := fun e => absurd e.isLt (by simp),
      hEar_inj := fun e1 _ _ => absurd e1.isLt (by simp) },
      rfl, rfl, rfl, rfl, fun h => by omega⟩
  · have hWcE := wc.hEars; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hWcE
    obtain ⟨rep, fm, hEarsW, hKpK, hRepLt, hFmEq, hI2fW⟩ := hWcE
    have hK2 : 2 ≤ K := by omega
    have hFmLt : fm < K := by rw [hFmEq]; exact Nat.mod_lt _ hKP
    let rep' := (wc.Kp + wc.Kp - 2 - rep) % wc.Kp
    have hRep'Lt : rep' < wc.Kp := Nat.mod_lt _ hKpP
    let fm' := (K - 1 - fm) % K
    have hFm'Lt : fm' < K := Nat.mod_lt _ hKP
    let i2f' := (List.range K).filter (· != fm')
    have hI2f'Len : i2f'.length = wc.Kp := by rw [filter_range_length hFm'Lt]; omega
    have hI2f'At (u : Nat) (hu : u < wc.Kp) :
        i2f'.getD u 0 = (K - 1 - wc.i2f.getD (wc.Kp - 1 - u) 0) % K := by
      rw [filt_range_getD hFm'Lt (by omega), hI2fW, filt_range_getD hFmLt (by omega)]
      have hInv (x : Nat) (hx : x < K) : (K - 1 - x) % K = K - 1 - x := Nat.mod_eq_of_lt (by omega)
      change (if u < (K - 1 - fm) % K then u else u + 1) =
        (K - 1 - (if wc.Kp - 1 - u < fm then wc.Kp - 1 - u else wc.Kp - 1 - u + 1)) % K
      rw [hInv fm hFmLt]
      split_ifs with h1 h2
      · rw [hInv (wc.Kp - 1 - u) (by omega)]; omega
      · rw [hInv (wc.Kp - 1 - u + 1) (by omega)]; omega
      · rw [hInv (wc.Kp - 1 - u) (by omega)]; omega
      · rw [hInv (wc.Kp - 1 - u + 1) (by omega)]; omega
    have hR1 : wc.Kp - 1 - rep' = (rep + 1) % wc.Kp := by
      dsimp [rep']
      by_cases hl : rep + 1 = wc.Kp
      · rw [hl, Nat.mod_self, show wc.Kp + wc.Kp - 2 - rep = wc.Kp - 1 by omega,
            Nat.mod_eq_of_lt (by omega : wc.Kp - 1 < wc.Kp)]; omega
      · have hE : wc.Kp + wc.Kp - 2 - rep = (wc.Kp - 2 - rep) + wc.Kp := by omega
        rw [hE, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - rep < wc.Kp),
            Nat.mod_eq_of_lt (by omega : rep + 1 < wc.Kp)]; omega
    have hFm'Eq : fm' = (i2f'.getD rep' 0 + 1) % K := by
      rw [hI2f'At rep' hRep'Lt, hR1]
      have hFv : wc.i2f.getD ((rep + 1) % wc.Kp) 0 = (fm + 1) % K := by
        have hS := i2f_shift_at hK2 hFmLt (by omega : rep < K - 1) (by rw [← hI2fW]; exact hFmEq) (m := 0) (by omega : 0 < K - 1)
        have hKpEq' : K - 1 = wc.Kp := by omega
        rw [← hI2fW, hKpEq', Nat.add_zero] at hS
        exact hS
      rw [hFv]; dsimp [fm']
      by_cases hfL : fm + 1 = K
      · have h1 : (fm + 1) % K = 0 := by rw [hfL, Nat.mod_self]
        rw [h1, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : K - 1 < K),
            show K - 1 + 1 = K by omega, Nat.mod_self,
            show K - 1 - fm = 0 by omega, Nat.zero_mod]
      · have h1 : (fm + 1) % K = fm + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (K - 1 - (fm + 1)) % K = K - 1 - (fm + 1) := Nat.mod_eq_of_lt (by omega)
        have h3 : (K - 1 - (fm + 1) + 1) % K = K - 1 - fm := by
          rw [show K - 1 - (fm + 1) + 1 = K - 1 - fm by omega]; exact Nat.mod_eq_of_lt (by omega)
        have h4 : (K - 1 - fm) % K = K - 1 - fm := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2, h3, h4]
    have hMapBack (u : Nat) (hu : u < wc.Kp) :
        cRing D' hT' ha0' hK' off' ⟨i2f'.getD u 0 % K, Nat.mod_lt _ hKP⟩ =
        cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u) 0 % K, Nat.mod_lt _ hKP⟩ := by
      have hAt : i2f'.getD u 0 % K = (K - 1 - wc.i2f.getD (wc.Kp - 1 - u) 0) % K := by
        rw [hI2f'At u hu, Nat.mod_mod]
      have h1 : cRing D' hT' ha0' hK' off' ⟨i2f'.getD u 0 % K, Nat.mod_lt _ hKP⟩ =
          cRing D' hT' ha0' hK' off' ⟨(K - 1 - wc.i2f.getD (wc.Kp - 1 - u) 0) % K, Nat.mod_lt _ hKP⟩ :=
        congrArg _ (Fin.ext hAt)
      rw [h1, hRevSh _ (Nat.mod_lt _ hKP)]
      have hVlt : wc.i2f.getD (wc.Kp - 1 - u) 0 < K := wc.hI2fLt _ (by omega)
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega : K - 1 - wc.i2f.getD (wc.Kp - 1 - u) 0 < K),
          Nat.mod_eq_of_lt (by omega : K - 1 - (K - 1 - wc.i2f.getD (wc.Kp - 1 - u) 0) < K),
          Nat.mod_eq_of_lt hVlt]; omega
    refine ⟨off', {
      Kp := wc.Kp, hKp := wc.hKp, hKpPos := wc.hKpPos, hdPos := wc.hdPos,
      i2f := i2f', hI2fLen := hI2f'Len,
      hI2fLt := fun u hu => by rw [hI2f'At u hu]; exact Nat.mod_lt _ hKP,
      ears := [(rep', fm')],
      hEars := by simp only [show (1 = 0) ↔ False by decide, ↓reduceIte]
                  exact ⟨rep', fm', rfl, hKpK, hRep'Lt, hFm'Eq, rfl⟩,
      deepBij := hDeepBij', dss := m.1, sdd := m.2.1, ddd := m.2.2,
      hDssSz := hM1Sz, hSddSz := hM2Sz, hSddNd := hSddNd', hDddNd := hDddNd',
      hDddDisj := hDddDisj',
      dssFace := fun u => reflectFaceEquiv D
        (wc.dssFace ⟨(wc.Kp - 1 - (u.val + 1) % wc.Kp) % wc.Kp, Nat.mod_lt _ hKpP⟩),
      sddFace := fun u r => reflectFaceEquiv D
        (wc.sddFace ⟨wc.Kp - 1 - u.val, by have := u.isLt; omega⟩
          ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (by rw [hM2At u.val u.isLt, List.length_map])⟩),
      dddFace := fun j => reflectFaceEquiv D (wc.dddFace ⟨j.val, hM3Len ▸ j.isLt⟩),
      earFace := fun _ => reflectFaceEquiv D (wc.earFace ⟨0, by simp [hEarsW]⟩),
      hDSS_dir := fun u => by
        dsimp only
        let uPrev := (wc.Kp - 1 - (u.val + 1) % wc.Kp) % wc.Kp
        have hUPrevLt : uPrev < wc.Kp := Nat.mod_lt _ hKpP
        have hUPrev1 : (uPrev + 1) % wc.Kp = wc.Kp - 1 - u.val := by
          dsimp [uPrev]
          by_cases hl : u.val + 1 = wc.Kp
          · rw [hl, Nat.mod_self, Nat.sub_zero, Nat.mod_eq_of_lt (by omega : wc.Kp - 1 < wc.Kp),
                show wc.Kp - 1 + 1 = wc.Kp by omega, Nat.mod_self]; omega
          · have hu1 := u.isLt
            have hSub : wc.Kp - 1 - (u.val + 1) = wc.Kp - 2 - u.val := by omega
            rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < wc.Kp), hSub,
                Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - u.val < wc.Kp),
                Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - u.val + 1 < wc.Kp)]
            omega
        have hD := hMirrorD _ (wc.hDSS_dir ⟨uPrev, hUPrevLt⟩); dsimp only at hD
        rw [hM1At u.val u.isLt, hMapBack u.val u.isLt,
            hMapBack ((u.val + 1) % wc.Kp) (Nat.mod_lt _ hKpP)]
        have hBack : wc.Kp - 1 - (u.val + 1) % wc.Kp = uPrev :=
          (Nat.mod_eq_of_lt (by have := Nat.sub_le (wc.Kp - 1) ((u.val + 1) % wc.Kp); omega)).symm
        have hFinU : (⟨uPrev % wc.Kp, Nat.mod_lt _ hKpP⟩ : Fin wc.Kp) = ⟨uPrev, hUPrevLt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hUPrevLt)
        rw [hBack, ← hUPrev1,
            show wc.dssFace ⟨uPrev % wc.Kp, Nat.mod_lt _ hKpP⟩ = wc.dssFace ⟨uPrev, hUPrevLt⟩ from
              congrArg wc.dssFace hFinU,
            hD, show wc.dss.getD (uPrev % wc.Kp) 0 = wc.dss.getD uPrev 0 from by
              rw [Nat.mod_eq_of_lt hUPrevLt]]
        exact Finset.ext fun x => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hEqD' : (hDeepBij' ⟨wc.dss[uPrev]?.getD 0 % d, Nat.mod_lt _ wc.hdPos⟩).val =
              (wc.deepBij ⟨wc.dss[uPrev]?.getD 0 % d, Nat.mod_lt _ wc.hdPos⟩).val := rfl
          simp only [List.getD_eq_getElem?_getD]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl (by simp [hEqD']))
            · exact Or.inr (Or.inr (by simp [hEqD']))
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (by simp [hEqD'])
            · exact Or.inr (Or.inl (by simp [hEqD'])),
      hDSS_inj := fun u1 u2 hEq =>
        hDssInjAux u1 u2 (by simpa using congrArg Fin.val (wc.hDSS_inj ((reflectFaceEquiv D).injective hEq))),
      hSDD_dir := fun u r => by
        dsimp only
        have hrL : r.val < (wc.sdd.getD (wc.Kp - 1 - u.val) []).length :=
          Nat.lt_of_lt_of_eq r.isLt (by rw [hM2At u.val u.isLt, List.length_map])
        have hD := hMirrorD _ (wc.hSDD_dir ⟨wc.Kp - 1 - u.val, by have := u.isLt; omega⟩ ⟨r.val, hrL⟩)
        dsimp only at hD
        have hPair : (m.2.1.getD u.val []).getD r.val (0, 0) =
            ((wc.sdd.getD (wc.Kp - 1 - u.val) []).getD r.val (0, 0)).swap := by
          have h1 : r.val < (m.2.1.getD u.val []).length := r.isLt
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hrL]
          have hEqM : m.2.1.getD u.val [] = (wc.sdd.getD (wc.Kp - 1 - u.val) []).map fun (du, dv) => (dv, du) :=
            hM2At u.val u.isLt
          have hG : ∀ (l1 l2 : List (Nat × Nat)) (_ : l1 = l2) (k : Nat)
              (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k]'hk1 = l2[k]'hk2 := by
            rintro _ _ rfl _ _ _; rfl
          rw [hG _ _ hEqM r.val h1 (by rw [List.length_map]; exact hrL), List.getElem_map]
          cases (wc.sdd.getD (wc.Kp - 1 - u.val) [])[r.val]; rfl
        rw [hPair, hMapBack u.val u.isLt, hD]
        have hEqDeep : ∀ k : Nat, (hDeepBij' ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val =
            (wc.deepBij ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val := fun _ => rfl
        simp only [hEqDeep]
        have hGoal : ∀ (q1 q2 : Nat × Nat), q1 = q2 →
            ({(cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩,
               (wc.deepBij ⟨q1.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q1.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               (wc.deepBij ⟨q1.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q1.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩)} : Finset _) =
            {(cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩,
               (wc.deepBij ⟨q2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               (wc.deepBij ⟨q2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
              ((wc.deepBij ⟨q2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
               cRing D hT ha0 hK shW ⟨wc.i2f.getD (wc.Kp - 1 - u.val) 0 % K, Nat.mod_lt _ hKP⟩)} := by
          rintro _ _ rfl; rfl
        exact hGoal _ _ (by
          rw [List.getD_eq_getElem?_getD]
          cases (wc.sdd.getD (wc.Kp - 1 - u.val) [])[r.val]? <;> rfl),
      hSDD_inj := fun u1 u2 r1 r2 hEq => by
        obtain ⟨hu, hr⟩ := wc.hSDD_inj _ _ _ _ ((reflectFaceEquiv D).injective hEq)
        have huv := congrArg Fin.val hu; dsimp only at huv
        exact ⟨Fin.ext (by have := u1.isLt; have := u2.isLt; omega), hr⟩,
      hDDD_dir := fun j => by
        dsimp only; have hD := hMirrorD _ (wc.hDDD_dir ⟨j.val, hM3Len ▸ j.isLt⟩)
        have hEqM : m.2.2[j] = (wc.ddd[j.val]'(hM3Len ▸ j.isLt) |> fun (a, b, c) => (a, c, b)) := by
          change (wc.ddd.map fun (a, b, c) => (a, c, b))[j.val] = _; rw [List.getElem_map]
        rw [hEqM]
        have hEqDeep : ∀ k : Nat, (hDeepBij' ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val =
            (wc.deepBij ⟨k % d, Nat.mod_lt _ wc.hdPos⟩).val := fun _ => rfl
        have hD' : ∀ (t : Nat × Nat × Nat), wc.ddd[j.val]'(hM3Len ▸ j.isLt) = t →
            dirE (reflectFaceEquiv D (wc.dddFace ⟨j.val, hM3Len ▸ j.isLt⟩)) =
            {((wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
              (wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
             ((wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
              (wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
             ((wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
              (wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val)} := fun t ht => by
          have : dirE (wc.dddFace ⟨j.val, hM3Len ▸ j.isLt⟩) =
              {((wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
                (wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val),
               ((wc.deepBij ⟨t.2.1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
                (wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val),
               ((wc.deepBij ⟨t.2.2 % d, Nat.mod_lt _ wc.hdPos⟩).val,
                (wc.deepBij ⟨t.1 % d, Nat.mod_lt _ wc.hdPos⟩).val)} := by
            rw [← ht]; exact wc.hDDD_dir ⟨j.val, hM3Len ▸ j.isLt⟩
          exact hMirrorD _ this
        rcases hQ : wc.ddd[j.val]'(hM3Len ▸ j.isLt) with ⟨a, b, c⟩
        rw [hD' (a, b, c) hQ]
        dsimp only
        rw [hEqDeep a, hEqDeep b, hEqDeep c],
      hDDD_inj := fun j1 j2 hEq =>
        Fin.ext (by simpa using congrArg Fin.val (wc.hDDD_inj ((reflectFaceEquiv D).injective hEq))),
      hEar_dir := fun e => by
        have he0 : e.val = 0 := Nat.lt_one_iff.mp e.isLt
        have hE0 := hMirrorD _ (wc.hEar_dir ⟨0, by simp [hEarsW]⟩)
        dsimp only at hE0 ⊢
        have hE0' : dirE (reflectFaceEquiv D (wc.earFace ⟨0, by simp [hEarsW]⟩)) =
            {(cRing D hT ha0 hK shW ⟨wc.i2f.getD rep 0 % K, Nat.mod_lt _ hKP⟩,
              cRing D hT ha0 hK shW ⟨wc.i2f.getD ((rep + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKP⟩),
             (cRing D hT ha0 hK shW ⟨wc.i2f.getD ((rep + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKP⟩,
              cRing D hT ha0 hK shW ⟨fm % K, Nat.mod_lt _ hKP⟩),
             (cRing D hT ha0 hK shW ⟨fm % K, Nat.mod_lt _ hKP⟩,
              cRing D hT ha0 hK shW ⟨wc.i2f.getD rep 0 % K, Nat.mod_lt _ hKP⟩)} := by
          have : dirE (wc.earFace ⟨0, by simp [hEarsW]⟩) =
              {(cRing D hT ha0 hK shW ⟨wc.i2f.getD rep 0 % K, Nat.mod_lt _ hKP⟩,
                cRing D hT ha0 hK shW ⟨fm % K, Nat.mod_lt _ hKP⟩),
               (cRing D hT ha0 hK shW ⟨fm % K, Nat.mod_lt _ hKP⟩,
                cRing D hT ha0 hK shW ⟨wc.i2f.getD ((rep + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKP⟩),
               (cRing D hT ha0 hK shW ⟨wc.i2f.getD ((rep + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKP⟩,
                cRing D hT ha0 hK shW ⟨wc.i2f.getD rep 0 % K, Nat.mod_lt _ hKP⟩)} := by
            have h := wc.hEar_dir ⟨0, by simp [hEarsW]⟩
            simp only [hEarsW] at h
            exact h
          exact hMirrorD _ this
        have heE : [(rep', fm')][e] = (rep', fm') := by change [(rep', fm')][e.val] = _; simp
        rw [heE]; dsimp only
        rw [hMapBack rep' hRep'Lt, hMapBack ((rep' + 1) % wc.Kp) (Nat.mod_lt _ hKpP)]
        have hR2 : wc.Kp - 1 - (rep' + 1) % wc.Kp = rep := by
          dsimp [rep']
          by_cases hl : rep + 1 = wc.Kp
          · rw [show rep = wc.Kp - 1 by omega, show wc.Kp + wc.Kp - 2 - (wc.Kp - 1) = wc.Kp - 1 by omega,
                Nat.mod_eq_of_lt (by omega : wc.Kp - 1 < wc.Kp),
                show wc.Kp - 1 + 1 = wc.Kp by omega, Nat.mod_self]; omega
          · have hE : wc.Kp + wc.Kp - 2 - rep = (wc.Kp - 2 - rep) + wc.Kp := by omega
            rw [hE, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - rep < wc.Kp),
                Nat.mod_eq_of_lt (by omega : wc.Kp - 2 - rep + 1 < wc.Kp)]; omega
        have hFmMap : cRing D' hT' ha0' hK' off' ⟨fm' % K, Nat.mod_lt _ hKP⟩ =
            cRing D hT ha0 hK shW ⟨fm % K, Nat.mod_lt _ hKP⟩ := by
          have hF1 : (⟨fm' % K, Nat.mod_lt _ hKP⟩ : Fin K) = ⟨fm', hFm'Lt⟩ := Fin.ext (Nat.mod_eq_of_lt hFm'Lt)
          rw [hF1, hRevSh fm' hFm'Lt]
          congr 1; apply Fin.ext; dsimp only [fm']
          rw [Nat.mod_eq_of_lt (by omega : K - 1 - fm < K),
              Nat.mod_eq_of_lt (by omega : K - 1 - (K - 1 - fm) < K),
              Nat.mod_eq_of_lt hFmLt]; omega
        rw [hR1, hR2, hFmMap, hE0']
        exact Finset.ext fun x => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl) <;>
            first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl),
      hEar_inj := fun e1 e2 _ => Fin.ext (by
        have h1 : e1.val < 1 := e1.isLt
        have h2 : e2.val < 1 := e2.isLt
        omega) },
      rfl, rfl, rfl, rfl, fun _ => ⟨rep, fm, rep', fm', hEarsW, rfl, rfl⟩⟩

set_option maxHeartbeats 800000 in
/-- Construct `SkelS3CoreAlign` directly from `WalkCore` + verified `checkMatchCoreAt = true`. -/
theorem walkCore_to_skelS3CoreAlign
    {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K d cSS : Nat} {hK : shellCount D = K} {hd : deepCount D = d} {shW : Nat}
    (wc : WalkCore D hT ha0 K d cSS hK hd shW)
    (sk : SkelS3) (hWF : checkSkelS3WF sk = true)
    (hFmEmpty : ∀ rep fm, sk.ears.toList = [(rep, fm)] → (sk.sddEdgeNbrs.getD fm #[]).size = 0)
    (sh : Nat) (perm : List Nat) (earPos : Nat)
    (hEarPos : cSS = 1 → ∃ rep fm, wc.ears = [(rep, fm)] ∧ rep = earPos)
    (hMatch : checkMatchCoreAt K d cSS wc.Kp wc.dss wc.sdd wc.ddd earPos sk sh perm = true) :
    ∃ shSk : Nat,
      Nonempty (SkelS3CoreAlign D hT ha0 sk (by
        unfold checkMatchCoreAt at hMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
        exact hMatch.1.1.1.1.1.1.1.1.1.1.1.1.symm ▸ hK) shSk hWF) := by
  unfold checkMatchCoreAt at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSkK, hSkD⟩, hSkC⟩, hSkKp⟩, hDddSz⟩, hShLt⟩, hPLen⟩, hPNdB⟩, hPLt⟩, hEarOk⟩, hDssOk⟩, hSddOk⟩, hDddOk⟩ := hMatch
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hPNd : perm.Nodup := list_nodup_of_eraseDups_len hPNdB
  have hPLt' : ∀ x ∈ perm, x < d := fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hPLt x hx)
  let pEq : Fin d ≃ Fin d := perm_to_equiv hPLen hPNd hPLt'
  let deepBij' : Fin sk.d ≃ {v : Fin D.m // v ∈ DeepSites D} := (finCongr hSkD).trans (pEq.trans wc.deepBij)
  have hWFUnpack :
      sk.cSS ≤ 1 ∧ sk.dssDeep.size = sk.Kp ∧ sk.sddEdgeNbrs.size = sk.K := by
    have hWFd := hWF; unfold checkSkelS3WF at hWFd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWFd
    obtain ⟨⟨⟨⟨⟨⟨hHdr, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hWFd
    exact ⟨hHdr.1.1.1.1.1.1.1.1.1.2, hHdr.1.1.1.2, hHdr.2⟩
  have hZ (k : Nat) (hk : k < d) :
      (deepBij' ⟨k % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val =
      (wc.deepBij ⟨perm.getD k 0 % d, Nat.mod_lt _ wc.hdPos⟩).val := by
    have hk' : k % sk.d = k := by rw [hSkD]; exact Nat.mod_eq_of_lt hk
    have hpLt : perm.getD k 0 < d := by
      have h1 : k < perm.length := hPLen ▸ hk
      rw [List.getD_eq_getElem _ _ h1]; exact hPLt' _ (List.getElem_mem h1)
    have hFin : pEq ⟨k % sk.d, by rw [hSkD]; exact Nat.mod_lt _ wc.hdPos⟩ = ⟨perm.getD k 0 % d, Nat.mod_lt _ wc.hdPos⟩ :=
      Fin.ext (by
        dsimp only [pEq, perm_to_equiv, Equiv.ofBijective_apply]
        have hKeq : k % sk.d = k := hk'
        rw [hKeq, Nat.mod_eq_of_lt hpLt])
    exact congrArg (fun x => (wc.deepBij x).val) hFin
  have hArrListGetD (a : Array Nat) (u : Nat) : a.toList.getD u 0 = a.getD u 0 := by
    by_cases h : u < a.size <;> simp [Array.getD, List.getD, h]
  have hSkI2fSurj : ∀ i : Fin sk.K,
      (sk.sddEdgeNbrs.getD i.val #[]).size > 0 → ∃ u : Fin wc.Kp, sk.i2f.getD u.val 0 = i.val := by
    intro i hiPos
    by_cases hc0 : cSS = 0
    · subst hc0; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hEarOk
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      have hL := congrArg (fun xs : List Nat => xs.getD i.val 0) hEarOk.2
      rw [hArrListGetD, getD0 (by rw [List.length_range]; rw [← hSkK]; exact i.isLt), List.getElem_range] at hL
      exact hL
    · have hC1 : cSS = 1 := by have := hWFUnpack.1; omega
      subst hC1; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hEarOk
      cases hSE : sk.ears.toList with
      | nil => rw [hSE] at hEarOk; cases hEarOk
      | cons hd tl =>
        cases tl with
        | cons _ _ => rw [hSE] at hEarOk; cases hEarOk
        | nil =>
          rcases hd with ⟨rep, fm⟩; rw [hSE] at hEarOk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
          obtain ⟨⟨hKpK1, _⟩, ⟨⟨hFmEq, hI2fS⟩, _⟩⟩ := hEarOk
          have hNeFm : i.val ≠ fm := fun he => by
            have := hFmEmpty rep fm hSE; rw [← he] at this; omega
          have hKpK : wc.Kp = K - 1 := by omega
          have hFmLt : fm < K := by rw [hFmEq]; exact Nat.mod_lt _ hKPos
          have hiLtK : i.val < K := hSkK ▸ i.isLt
          refine ⟨⟨if i.val < fm then i.val else i.val - 1, by split_ifs <;> omega⟩, ?_⟩
          have hAt := congrArg (fun xs : List Nat => xs.getD (if i.val < fm then i.val else i.val - 1) 0) hI2fS
          rw [hArrListGetD] at hAt
          have hIdxLt : (if i.val < fm then i.val else i.val - 1) < K - 1 := by
            split_ifs <;> omega
          rw [hAt, filt_range_getD hFmLt hIdxLt]
          split_ifs <;> omega
  have hRingAlign : ∃ shSk : Nat,
      (∀ (u : Nat) (hu : u < wc.Kp),
        cRing D hT ha0 hK shSk ⟨sk.i2f.getD u 0 % K, Nat.mod_lt _ hKPos⟩ =
        cRing D hT ha0 hK shW ⟨wc.i2f.getD ((u + sh) % wc.Kp) 0 % K, Nat.mod_lt _ hKPos⟩) ∧
      (∀ rep fm, sk.ears.toList = [(rep, fm)] →
        ∃ repW fmW, wc.ears = [(repW, fmW)] ∧
          cRing D hT ha0 hK shSk ⟨fm % K, Nat.mod_lt _ hKPos⟩ =
          cRing D hT ha0 hK shW ⟨fmW % K, Nat.mod_lt _ hKPos⟩) := by
    by_cases hC0 : cSS = 0
    · subst hC0; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hEarOk
      have hWcE := wc.hEars; simp only [↓reduceIte] at hWcE
      refine ⟨(shW + sh) % K, fun u hu => ?_, fun _ _ h => by
        have := congrArg List.length h; rw [Array.length_toList, hEarOk.1.1] at this; cases this⟩
      have huK : u < K := by have := hWcE.2.1; omega
      have h1 : sk.i2f.getD u 0 = u := by
        have hL := congrArg (fun xs : List Nat => xs.getD u 0) hEarOk.2
        rw [hArrListGetD, getD0 (by rw [List.length_range]; exact huK), List.getElem_range] at hL
        exact hL
      have h2 : wc.i2f.getD ((u + sh) % wc.Kp) 0 = (u + sh) % K := by
        have hlt : (u + sh) % K < K := Nat.mod_lt _ hKPos
        rw [hWcE.2.1, hWcE.2.2, getD0 (by rw [List.length_range]; exact hlt), List.getElem_range]
      exact cRing_congr D hT ha0 hK (by
        dsimp only; rw [h1, h2, Nat.mod_eq_of_lt huK, Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
        exact congrArg (· % K) (by omega))
    · have hC1 : cSS = 1 := by have := hWFUnpack.1; omega
      subst hC1; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hEarOk
      obtain ⟨repW, fmW, hWEq, hWRep⟩ := hEarPos rfl
      have hWcE := wc.hEars; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte, hWEq] at hWcE
      obtain ⟨repW', fmW', hPair, hKpK, hRepWLt, hFmWEq, hI2fW⟩ := hWcE
      have hEqRF := List.cons.inj hPair
      have hR := Prod.mk.inj hEqRF.1
      rcases hR with ⟨rfl, rfl⟩
      cases hSE : sk.ears.toList with
      | nil => rw [hSE] at hEarOk; cases hEarOk
      | cons hd tl =>
        cases tl with
        | cons _ _ => rw [hSE] at hEarOk; cases hEarOk
        | nil =>
          rcases hd with ⟨rep, fm⟩; rw [hSE] at hEarOk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
          obtain ⟨⟨_, hRepLt⟩, ⟨⟨hFmEq, hI2fS⟩, hRepSh⟩⟩ := hEarOk
          have hFmLt : fm < K := by rw [hFmEq]; exact Nat.mod_lt _ hKPos
          have hFmWLt : fmW < K := by rw [hFmWEq]; exact Nat.mod_lt _ hKPos
          refine ⟨(shW + fmW + K - fm) % K, fun u hu => ?_, fun r' f' hRF => ?_⟩
          · let m := (u + wc.Kp - (rep + 1) % wc.Kp) % wc.Kp
            have hmLt : m < wc.Kp := Nat.mod_lt _ wc.hKpPos
            have huEq : (rep + 1 + m) % wc.Kp = u := by
              dsimp [m]; rw [Nat.add_mod_mod, show rep + 1 + (u + wc.Kp - (rep + 1) % wc.Kp) =
                u + wc.Kp + wc.Kp * ((rep + 1) / wc.Kp) by
                  have := Nat.div_add_mod (rep + 1) wc.Kp; have := Nat.mod_lt (rep + 1) wc.hKpPos; omega,
                Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
            have huShEq : (repW + 1 + m) % wc.Kp = (u + sh) % wc.Kp := by
              rw [hWRep, ← hRepSh,
                  show (rep + sh) % wc.Kp + 1 + m = (rep + sh) % wc.Kp + (1 + m) by omega,
                  Nat.mod_add_mod,
                  show rep + sh + (1 + m) = (rep + 1 + m) + sh by omega,
                  ← Nat.mod_add_mod (rep + 1 + m), huEq]
            have hK2 : 2 ≤ K := by have := wc.hKpPos; omega
            have hKpSub : wc.Kp = K - 1 := by omega
            have hSVal : sk.i2f.getD u 0 = (fm + 1 + m) % K := by
              rw [← huEq, hKpSub]
              have h := i2f_shift_at hK2 hFmLt (by omega : rep < K - 1)
                (by have hL := congrArg (fun xs : List Nat => xs.getD rep 0) hI2fS
                    rw [hArrListGetD] at hL
                    rw [← hL]; exact hFmEq) (by omega : m < K - 1)
              have hAt := congrArg (fun xs : List Nat => xs.getD ((rep + 1 + m) % (K - 1)) 0) hI2fS
              rw [hArrListGetD] at hAt
              rw [hAt]; exact h
            have hWVal : wc.i2f.getD ((u + sh) % wc.Kp) 0 = (fmW + 1 + m) % K := by
              rw [← huShEq, hKpSub]
              have h := i2f_shift_at hK2 hFmWLt (by omega : repW < K - 1)
                (by rw [← hI2fW]; exact hFmWEq) (by omega : m < K - 1)
              rw [hI2fW]; exact h
            exact cRing_congr D hT ha0 hK (by
              dsimp only; rw [hSVal, hWVal]
              simp only [Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
              rw [show (shW + fmW + K - fm) + (fm + 1 + m) = (shW + (fmW + 1 + m)) + K by omega, Nat.add_mod_right])
          · simp at hRF; rcases hRF with ⟨rfl, rfl⟩
            refine ⟨repW, fmW, hWEq, cRing_congr D hT ha0 hK (by
              dsimp only; simp only [Nat.mod_add_mod, Nat.add_mod_mod]
              rw [show (shW + fmW + K - fm) + fm = (shW + fmW) + K by omega, Nat.add_mod_right])⟩
  obtain ⟨shSk, hRing, hEarRing⟩ := hRingAlign
  have hSddMatch (i : Fin sk.K) (j : Fin (sk.sddEdgeNbrs.getD i.val #[]).size) :
      ∃ (uW : Fin wc.Kp) (rW : Fin (wc.sdd.getD uW.val []).length),
        cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩ =
          cRing D hT ha0 hK shW ⟨wc.i2f.getD uW.val 0 % K, Nat.mod_lt _ hKPos⟩ ∧
        (wc.sdd.getD uW.val []).getD rW.val (0, 0) =
          (perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 0,
           perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 0) := by
    obtain ⟨u, hu⟩ := hSkI2fSurj i (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    let uW : Fin wc.Kp := ⟨(u.val + sh) % wc.Kp, Nat.mod_lt _ wc.hKpPos⟩
    have hAt := List.all_eq_true.mp hSddOk u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hAt
    rw [hu] at hAt
    have hInSkR : (perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 0,
        perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 0) ∈
        (sk.sddEdgeNbrs.getD i.val #[]).toList.map fun (du, dv, _, _, _) =>
          (perm.getD du 0, perm.getD dv 0) :=
      List.mem_map.mpr ⟨(sk.sddEdgeNbrs.getD i.val #[]).getD j.val default,
        by simp only [Array.getD, j.isLt, ↓reduceDIte]; exact Array.getElem_mem_toList j.isLt, rfl⟩
    obtain ⟨r, hr, hEqR⟩ := List.getElem_of_mem (hAt.1.2 _ hInSkR)
    refine ⟨uW, ⟨r, hr⟩, ?_, by rw [List.getD_eq_getElem _ _ hr]; exact hEqR⟩
    rw [← hu]; exact hRing u.val u.isLt
  have hSddRowInj (u : Fin wc.Kp) :
      ((sk.sddEdgeNbrs.getD (sk.i2f.getD u.val 0) #[]).toList.map fun (du, dv, _, _, _) =>
        (perm.getD du 0, perm.getD dv 0)).Nodup := by
    let i := sk.i2f.getD u.val 0; let uW := (u.val + sh) % wc.Kp
    let skR := (sk.sddEdgeNbrs.getD i #[]).toList.map fun (du, dv, _, _, _) =>
      (perm.getD du 0, perm.getD dv 0)
    let cR := wc.sdd.getD uW []
    have hAt := List.all_eq_true.mp hSddOk u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hAt
    let f : Fin skR.length → Fin cR.length := fun j =>
      ⟨cR.idxOf skR[j], List.idxOf_lt_length_of_mem (hAt.1.2 _ (List.getElem_mem j.isLt))⟩
    have hSurj : Function.Surjective f := fun r => by
      obtain ⟨j, hj, hJEq⟩ := List.getElem_of_mem (hAt.2 _ (List.getElem_mem r.isLt))
      exact ⟨⟨j, hj⟩, Fin.ext (by
        dsimp [f]; rw [hJEq]
        exact List.Nodup.idxOf_getElem (wc.hSddNd uW (Nat.mod_lt _ wc.hKpPos)) r.val r.isLt)⟩
    have hBij := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hSurj, by simp only [Fintype.card_fin]; exact hAt.1.1⟩).1
    exact List.nodup_iff_injective_getElem.mpr fun j1 j2 hE =>
      hBij (Fin.ext (congrArg cR.idxOf hE))
  have hDddMapIdx (j : Fin sk.dddEdgeNbrs.size) :
      wc.ddd.findIdx (cycTriEq (perm.getD sk.dddEdgeNbrs[j].1 0,
        perm.getD sk.dddEdgeNbrs[j].2.1 0, perm.getD sk.dddEdgeNbrs[j].2.2.1 0)) < wc.ddd.length := by
    set t := (perm.getD sk.dddEdgeNbrs[j].1 0, perm.getD sk.dddEdgeNbrs[j].2.1 0,
      perm.getD sk.dddEdgeNbrs[j].2.2.1 0)
    have hMem : t ∈ sk.dddEdgeNbrs.toList.map (fun (a, b, c, _, _, _) =>
        (perm.getD a 0, perm.getD b 0, perm.getD c 0)) :=
      List.mem_map.mpr ⟨sk.dddEdgeNbrs[j], Array.getElem_mem_toList j.isLt, rfl⟩
    obtain ⟨t', ht', hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hDddOk.2 t hMem)
    exact List.findIdx_lt_length_of_exists ⟨t', ht', hc⟩
  have hDddMapInj : Function.Injective (fun j : Fin sk.dddEdgeNbrs.size =>
      (⟨wc.ddd.findIdx (cycTriEq (perm.getD sk.dddEdgeNbrs[j].1 0,
        perm.getD sk.dddEdgeNbrs[j].2.1 0, perm.getD sk.dddEdgeNbrs[j].2.2.1 0)),
       hDddMapIdx j⟩ : Fin wc.ddd.length)) := by
    have hCycSym (a b : Nat × Nat × Nat) (h : cycTriEq a b = true) : cycTriEq b a = true := by
      unfold cycTriEq at h ⊢
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
      simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h ⊢
      rcases h with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩ <;> simp
    have hCycTr (a b c : Nat × Nat × Nat) (h1 : cycTriEq a b = true) (h2 : cycTriEq b c = true) :
        cycTriEq a c = true := by
      unfold cycTriEq at h1 h2 ⊢
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
      simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at h1 h2 ⊢
      rcases h1 with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩ <;> simp
    have hSurj : Function.Surjective (fun j : Fin sk.dddEdgeNbrs.size =>
        (⟨wc.ddd.findIdx (cycTriEq (perm.getD sk.dddEdgeNbrs[j].1 0,
          perm.getD sk.dddEdgeNbrs[j].2.1 0, perm.getD sk.dddEdgeNbrs[j].2.2.1 0)),
         hDddMapIdx j⟩ : Fin wc.ddd.length)) := by
      intro k
      obtain ⟨t, ht, hCyc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hDddOk.1 wc.ddd[k] (List.getElem_mem k.isLt))
      obtain ⟨⟨a, b, c, f1, f2, f3⟩, hMem, hTEq⟩ := List.mem_map.mp ht
      obtain ⟨j, hj, hJEq⟩ := List.getElem_of_mem hMem
      have hj' : j < sk.dddEdgeNbrs.size := by simpa using hj
      let jF : Fin sk.dddEdgeNbrs.size := ⟨j, hj'⟩
      refine ⟨jF, Fin.ext ?_⟩
      have hSpec := List.findIdx_getElem (w := hDddMapIdx jF)
      have hEqT : (perm.getD sk.dddEdgeNbrs[jF].1 0, perm.getD sk.dddEdgeNbrs[jF].2.1 0,
          perm.getD sk.dddEdgeNbrs[jF].2.2.1 0) = t := by
        have hG : sk.dddEdgeNbrs[jF] = (a, b, c, f1, f2, f3) := by simpa [jF, Array.getElem_toList] using hJEq
        rw [hG]; exact hTEq
      rw [← hEqT] at hCyc
      by_contra hne
      exact wc.hDddDisj k ⟨_, hDddMapIdx jF⟩ (fun e => hne (congrArg Fin.val e).symm)
        (hCycTr _ _ _ hCyc hSpec)
    exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hSurj, by simp [hDddSz]⟩).1
  refine ⟨shSk, ⟨{
    hdPos := hSkD.symm ▸ wc.hdPos
    deepBij := deepBij'
    dddFace := fun j => wc.dddFace ⟨wc.ddd.findIdx (cycTriEq (perm.getD sk.dddEdgeNbrs[j].1 0,
      perm.getD sk.dddEdgeNbrs[j].2.1 0, perm.getD sk.dddEdgeNbrs[j].2.2.1 0)), hDddMapIdx j⟩
    sddFace := fun i j =>
      let hEx := hSddMatch i j
      wc.sddFace (Classical.choose hEx) (Classical.choose (Classical.choose_spec hEx))
    dssFace := fun u => wc.dssFace ⟨(u.val + sh) % wc.Kp, Nat.mod_lt _ wc.hKpPos⟩
    earFace := fun e =>
      let hNE : wc.ears.length ≠ 0 := by
        cases hW : wc.ears with
        | nil =>
          have hE := wc.hEars
          by_cases hc : cSS = 0
          · subst hc; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hEarOk
            have hSZ : sk.ears.size = 0 := hEarOk.1.1
            exact absurd e.isLt (by omega)
          · have hc1 : cSS = 1 := by have := hWFUnpack.1; omega
            subst hc1; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hE
            obtain ⟨_, _, h1, _⟩ := hE; rw [h1] at hW; cases hW
        | cons _ _ => simp
      wc.earFace ⟨0, Nat.pos_of_ne_zero hNE⟩
    hDDD_dir := fun j => by
      dsimp only
      set a := sk.dddEdgeNbrs[j].1; set b := sk.dddEdgeNbrs[j].2.1; set c := sk.dddEdgeNbrs[j].2.2.1
      have hIdxLt := hDddMapIdx j
      have hSpec : cycTriEq (perm.getD a 0, perm.getD b 0, perm.getD c 0)
          (wc.ddd[wc.ddd.findIdx (cycTriEq (perm.getD a 0, perm.getD b 0, perm.getD c 0))]'hIdxLt) = true :=
        List.findIdx_getElem (w := hIdxLt)
      have hHd := wc.hDDD_dir ⟨_, hIdxLt⟩
      have hWFd := hWF; unfold checkSkelS3WF at hWFd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWFd
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hDddB⟩, _⟩, _⟩, _⟩ := hWFd
      have hABC := Array.all_eq_true.mp hDddB j.val j.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hABC
      have hSwap3 : ∀ (x y z x' y' z' : Fin D.m), x = x' → y = y' → z = z' →
          ({(x, y), (y, z), (z, x)} : Finset _) = {(x', y'), (y', z'), (z', x')} := by
        rintro _ _ _ _ _ _ rfl rfl rfl; rfl
      have hZa := hZ a (hSkD ▸ hABC.1.1.1.1.1.1.1.1)
      have hZb := hZ b (hSkD ▸ hABC.1.1.1.1.1.1.1.2)
      have hZc := hZ c (hSkD ▸ hABC.1.1.1.1.1.1.2)
      have hDddEq : ({((deepBij' ⟨a % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val,
                       (deepBij' ⟨b % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val),
                      ((deepBij' ⟨b % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val,
                       (deepBij' ⟨c % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val),
                      ((deepBij' ⟨c % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val,
                       (deepBij' ⟨a % sk.d, Nat.mod_lt _ (hSkD.symm ▸ wc.hdPos)⟩).val)} : Finset _) =
          {((wc.deepBij ⟨perm.getD a 0 % d, Nat.mod_lt _ wc.hdPos⟩).val,
            (wc.deepBij ⟨perm.getD b 0 % d, Nat.mod_lt _ wc.hdPos⟩).val),
           ((wc.deepBij ⟨perm.getD b 0 % d, Nat.mod_lt _ wc.hdPos⟩).val,
            (wc.deepBij ⟨perm.getD c 0 % d, Nat.mod_lt _ wc.hdPos⟩).val),
           ((wc.deepBij ⟨perm.getD c 0 % d, Nat.mod_lt _ wc.hdPos⟩).val,
            (wc.deepBij ⟨perm.getD a 0 % d, Nat.mod_lt _ wc.hdPos⟩).val)} :=
        hSwap3 _ _ _ _ _ _ hZa hZb hZc
      rw [hDddEq, hHd]
      have hGet : wc.ddd.get ⟨wc.ddd.findIdx (cycTriEq (perm.getD a 0, perm.getD b 0, perm.getD c 0)), hIdxLt⟩ =
          wc.ddd[wc.ddd.findIdx (cycTriEq (perm.getD a 0, perm.getD b 0, perm.getD c 0))]'hIdxLt := rfl
      rw [hGet]
      generalize wc.ddd[wc.ddd.findIdx (cycTriEq (perm.getD a 0, perm.getD b 0, perm.getD c 0))]'hIdxLt = q at hSpec ⊢
      rcases q with ⟨q1, q2, q3⟩
      unfold cycTriEq at hSpec
      simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hSpec
      rcases hSpec with (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) | ⟨e1, e2, e3⟩
      · rw [← e1, ← e2, ← e3]
      · rw [← e1, ← e2, ← e3]
        exact Finset.ext fun x => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
      · rw [← e1, ← e2, ← e3]
        exact Finset.ext fun x => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
    hDDD_inj := fun j1 j2 hEq => hDddMapInj (wc.hDDD_inj hEq),
    hSDD_dir := fun i j => by
      dsimp only
      let uW := Classical.choose (hSddMatch i j)
      let rW := Classical.choose (Classical.choose_spec (hSddMatch i j))
      have hSp := Classical.choose_spec (Classical.choose_spec (hSddMatch i j))
      have hiK : i.val < K := by rw [← hSkK]; exact i.isLt
      have hRingEq : cRing D hT ha0 hK shW ⟨wc.i2f.getD uW.val 0 % K, Nat.mod_lt _ hKPos⟩ =
          cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩ := hSp.1.symm
      rw [wc.hSDD_dir]
      have hSwap : ∀ (x : Fin D.m) (a b : Fin D.m),
          (x = cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩) →
          ({(x, a), (a, b), (b, x)} : Finset _) =
          {(cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩, a),
           (a, b), (b, cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩)} := by
        rintro _ _ _ rfl; rfl
      have hPairEq : (wc.sdd.getD uW.val []).getD rW.val (0, 0) =
          (perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 0,
           perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 0) := hSp.2
      have hPair1 : ((wc.sdd.getD uW.val []).getD rW.val (0, 0)).1 =
          perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 0 := congrArg Prod.fst hPairEq
      have hPair2 : ((wc.sdd.getD uW.val []).getD rW.val (0, 0)).2 =
          perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 0 := congrArg Prod.snd hPairEq
      rw [hSwap _ _ _ hRingEq]
      have hWFd := hWF; unfold checkSkelS3WF at hWFd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWFd
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hSddB⟩, _⟩, _⟩ := hWFd
      have hiSz : i.val < sk.sddEdgeNbrs.size := by simp [hWFUnpack.2.2]
      have hRowB := Array.all_eq_true.mp hSddB i.val hiSz
      have hjSz : j.val < sk.sddEdgeNbrs[i.val].size := by
        simpa [Array.getD, hiSz] using j.isLt
      have hE := Array.all_eq_true.mp hRowB j.val hjSz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hE
      have hdu : ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 < d := by
        rw [← hSkD]; simpa [Array.getD, hiSz, hjSz] using hE.1.1.1.1.1
      have hdv : ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 < d := by
        rw [← hSkD]; simpa [Array.getD, hiSz, hjSz] using hE.1.1.1.1.2
      rw [hZ _ hdu, hZ _ hdv]
      have hD1 : (wc.deepBij ⟨((wc.sdd.getD uW.val []).getD rW.val (0, 0)).1 % d, Nat.mod_lt _ wc.hdPos⟩).val =
          (wc.deepBij ⟨perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 0 % d, Nat.mod_lt _ wc.hdPos⟩).val :=
        congrArg (fun x => (wc.deepBij ⟨x % d, Nat.mod_lt _ wc.hdPos⟩).val) hPair1
      have hD2 : (wc.deepBij ⟨((wc.sdd.getD uW.val []).getD rW.val (0, 0)).2 % d, Nat.mod_lt _ wc.hdPos⟩).val =
          (wc.deepBij ⟨perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 0 % d, Nat.mod_lt _ wc.hdPos⟩).val :=
        congrArg (fun x => (wc.deepBij ⟨x % d, Nat.mod_lt _ wc.hdPos⟩).val) hPair2
      have hSkCI : cRing D hT ha0 (hK.trans hSkK.symm) shSk i =
          cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩ := by
        unfold cRing dihedralShellRing dihedralShellIdx
        exact Fin.ext (by simp [hSkK, Nat.mod_eq_of_lt hiK])
      rw [hSkCI]
      have hT : ∀ (p q : Fin D.m × Fin D.m), p = q →
          ({(cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩, p.1),
            (p.1, p.2),
            (p.2, cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩)} : Finset _) =
          {(cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩, q.1),
            (q.1, q.2),
            (q.2, cRing D hT ha0 hK shSk ⟨i.val % K, Nat.mod_lt _ hKPos⟩)} := by
        rintro _ _ rfl; rfl
      have hP12 :
          ((wc.deepBij ⟨((wc.sdd.getD uW.val []).getD rW.val (0, 0)).1 % d, Nat.mod_lt _ wc.hdPos⟩).val,
           (wc.deepBij ⟨((wc.sdd.getD uW.val []).getD rW.val (0, 0)).2 % d, Nat.mod_lt _ wc.hdPos⟩).val) =
          ((wc.deepBij ⟨perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).1 0 % d, Nat.mod_lt _ wc.hdPos⟩).val,
           (wc.deepBij ⟨perm.getD ((sk.sddEdgeNbrs.getD i.val #[]).getD j.val default).2.1 0 % d, Nat.mod_lt _ wc.hdPos⟩).val) :=
        Prod.ext hD1 hD2
      have hLHS := hT _ _ hP12
      dsimp only [uW, rW] at hLHS
      exact hLHS,
    hSDD_inj := fun i1 i2 j1 j2 hEq => by
      obtain ⟨huW, hrW⟩ := wc.hSDD_inj _ _ _ _ hEq
      have hSp1 := Classical.choose_spec (Classical.choose_spec (hSddMatch i1 j1))
      have hSp2 := Classical.choose_spec (Classical.choose_spec (hSddMatch i2 j2))
      have hCI : cRing D hT ha0 hK shSk ⟨i1.val % K, Nat.mod_lt _ hKPos⟩ =
          cRing D hT ha0 hK shSk ⟨i2.val % K, Nat.mod_lt _ hKPos⟩ := by
        rw [hSp1.1, huW, ← hSp2.1]
      have h1K : i1.val < K := by rw [← hSkK]; exact i1.isLt
      have h2K : i2.val < K := by rw [← hSkK]; exact i2.isLt
      have hI12 : i1 = i2 := Fin.ext (by
        have h := congrArg Fin.val (cRing_inj' D hT ha0 hK shSk hCI)
        dsimp only at h
        rwa [Nat.mod_eq_of_lt h1K, Nat.mod_eq_of_lt h2K] at h)
      subst hI12; refine ⟨rfl, ?_⟩
      have hGetEq : ∀ (u1 u2 : Fin wc.Kp) (r1 : Fin (wc.sdd.getD u1.val []).length)
          (r2 : Fin (wc.sdd.getD u2.val []).length), u1 = u2 → r1.val = r2.val →
          (wc.sdd.getD u1.val []).getD r1.val (0, 0) = (wc.sdd.getD u2.val []).getD r2.val (0, 0) := by
        rintro _ _ _ _ rfl h; congr 1
      have hPE : (perm.getD ((sk.sddEdgeNbrs.getD i1.val #[]).getD j1.val default).1 0,
          perm.getD ((sk.sddEdgeNbrs.getD i1.val #[]).getD j1.val default).2.1 0) =
          (perm.getD ((sk.sddEdgeNbrs.getD i1.val #[]).getD j2.val default).1 0,
           perm.getD ((sk.sddEdgeNbrs.getD i1.val #[]).getD j2.val default).2.1 0) :=
        hSp1.2.symm.trans ((hGetEq _ _ _ _ huW hrW).trans hSp2.2)
      obtain ⟨u, hu⟩ := hSkI2fSurj i1 (Nat.lt_of_le_of_lt (Nat.zero_le _) j1.isLt)
      have hNd := hSddRowInj u; simp only [hu] at hNd
      have hiSz1 : i1.val < sk.sddEdgeNbrs.size := hWFUnpack.2.2.symm ▸ i1.isLt
      have hjSz1 : j1.val < sk.sddEdgeNbrs[i1.val].size := by simpa [Array.getD, hiSz1] using j1.isLt
      have hjSz2 : j2.val < sk.sddEdgeNbrs[i1.val].size := by simpa [Array.getD, hiSz1] using j2.isLt
      have hG1 : (sk.sddEdgeNbrs.getD i1.val #[]).getD j1.val default = sk.sddEdgeNbrs[i1.val][j1.val] := by
        simp [Array.getD, hiSz1, hjSz1]
      have hG2 : (sk.sddEdgeNbrs.getD i1.val #[]).getD j2.val default = sk.sddEdgeNbrs[i1.val][j2.val] := by
        simp [Array.getD, hiSz1, hjSz2]
      have hPE' : (perm.getD sk.sddEdgeNbrs[i1.val][j1.val].1 0, perm.getD sk.sddEdgeNbrs[i1.val][j1.val].2.1 0) =
          (perm.getD sk.sddEdgeNbrs[i1.val][j2.val].1 0, perm.getD sk.sddEdgeNbrs[i1.val][j2.val].2.1 0) := by
        rw [hG1, hG2] at hPE; exact hPE
      have hJ := (List.nodup_iff_injective_getElem.mp hNd)
        (a₁ := ⟨j1.val, by simpa [Array.getD, hiSz1] using j1.isLt⟩)
        (a₂ := ⟨j2.val, by simpa [Array.getD, hiSz1] using j2.isLt⟩)
        (by simpa [Array.getD, hiSz1] using hPE')
      exact Fin.mk.inj hJ
    hDSS_dir := fun u => by
      have hU : u.val < wc.Kp := hSkKp ▸ u.isLt
      have hNU : (u.val + 1) % sk.Kp < wc.Kp :=
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ (hSkKp.symm ▸ wc.hKpPos)) hSkKp
      have hd0 := wc.hDSS_dir ⟨(u.val + sh) % wc.Kp, Nat.mod_lt _ wc.hKpPos⟩
      have hStep : ((u.val + sh) % wc.Kp + 1) % wc.Kp = ((u.val + 1) % sk.Kp + sh) % wc.Kp := by
        have hM : (u.val + 1) % sk.Kp = (u.val + 1) % wc.Kp := congrArg (fun n => (u.val + 1) % n) hSkKp
        rw [hM, Nat.mod_add_mod, Nat.mod_add_mod]
        exact congrArg (· % wc.Kp) (by omega)
      have hDssAt := beq_iff_eq.mp (List.all_eq_true.mp hDssOk u.val (List.mem_range.mpr hU))
      have hWFd := hWF; unfold checkSkelS3WF at hWFd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWFd
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hDssB⟩, _⟩ := hWFd
      have hUSz : u.val < sk.dssDeep.size := hWFUnpack.2.1.symm ▸ u.isLt
      have hDssLt : sk.dssDeep.getD u.val 0 < d := by
        have hB := decide_eq_true_eq.mp (Array.all_eq_true.mp hDssB u.val hUSz)
        rw [← hSkD]; simp only [Array.getD, hUSz, ↓reduceDIte]; exact hB
      have hR1 := hRing u.val hU
      have hR2 : cRing D hT ha0 hK shSk ⟨sk.i2f.getD ((u.val + 1) % sk.Kp) 0 % K, Nat.mod_lt _ hKPos⟩ =
          cRing D hT ha0 hK shW ⟨wc.i2f.getD (((u.val + sh) % wc.Kp + 1) % wc.Kp) 0 % K, Nat.mod_lt _ hKPos⟩ :=
        (hRing ((u.val + 1) % sk.Kp) hNU).trans (by
          congr 1; apply Fin.ext; dsimp only; rw [hStep])
      have hCRingCast : ∀ (k1 k2 : Nat) (hk1 : shellCount D = k1) (hk2 : shellCount D = k2)
          (heq : k1 = k2) (x : Nat) (h1 : 0 < k1) (h2 : 0 < k2),
          cRing D hT ha0 hk1 shSk ⟨x % k1, Nat.mod_lt _ h1⟩ =
          cRing D hT ha0 hk2 shSk ⟨x % k2, Nat.mod_lt _ h2⟩ := by
        rintro _ _ _ _ rfl _ _ _; rfl
      have hSkC1 := hCRingCast sk.K K (hK.trans hSkK.symm) hK hSkK (sk.i2f.getD u.val 0) (hSkK.symm ▸ hKPos) hKPos
      have hSkC2 := hCRingCast sk.K K (hK.trans hSkK.symm) hK hSkK (sk.i2f.getD ((u.val + 1) % sk.Kp) 0) (hSkK.symm ▸ hKPos) hKPos
      dsimp only at hd0 ⊢
      rw [hSkC1, hSkC2, hR1, hR2, hZ _ hDssLt, hDssAt]
      exact hd0
    hDSS_inj := fun u1 u2 hEq => by
      have hV := congrArg Fin.val (wc.hDSS_inj hEq); dsimp only at hV
      exact Fin.ext (mod_add_cancel' (Nat.lt_of_lt_of_eq u1.isLt hSkKp) (Nat.lt_of_lt_of_eq u2.isLt hSkKp) (by
        rw [Nat.add_comm sh, Nat.add_comm sh]; exact hV))
    hEar_dir := fun e => by
      have hWFd := hWF; unfold checkSkelS3WF at hWFd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWFd
      obtain ⟨⟨⟨⟨⟨⟨_, hEarWF⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hWFd
      have hSE_ex : sk.ears.toList = [] ∨ ∃ hd, sk.ears.toList = [hd] := by
        cases h : sk.ears.toList with
        | nil => exact Or.inl rfl
        | cons hd tl => cases tl with
          | nil => exact Or.inr ⟨hd, rfl⟩
          | cons _ _ => cases hCS : sk.cSS <;> simp [h, hCS, ← Array.length_toList] at hEarWF
      rcases hSE_ex with hSE | ⟨⟨rep, fm⟩, hSE⟩
      · have : e.val < sk.ears.toList.length := by simp
        rw [hSE] at this; simp at this
      · obtain ⟨repW, fmW, hWEq, hFmR⟩ := hEarRing rep fm hSE
        have he0 : e.val = 0 := by
          have : e.val < sk.ears.toList.length := by simp
          rw [hSE] at this; simp at this; omega
        have hGetE : sk.ears[e] = (rep, fm) := by
          have h0 : sk.ears.toList[0]'(by rw [hSE]; exact Nat.zero_lt_succ 0) = (rep, fm) := by
            simp only [hSE, List.getElem_cons_zero]
          have h1 : sk.ears.toList[e.val]'(by rw [Array.length_toList]; exact e.isLt) = (rep, fm) := by
            simpa only [he0] using h0
          have h2 : sk.ears[e] = sk.ears.toList[e.val]'(by rw [Array.length_toList]; exact e.isLt) := rfl
          rw [h2]; exact h1
        have hC1' : cSS = 1 := by
          by_contra hc0; have hcZ : cSS = 0 := by have := hWFUnpack.1; omega
          simp [hcZ] at hEarOk
          have : sk.ears.toList.length = 0 := by rw [hEarOk.1.1]; rfl
          rw [hSE] at this; cases this
        subst hC1'; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte, hSE,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEarOk
        obtain ⟨⟨_, hRepLt'⟩, ⟨⟨_, _⟩, hRepSh'⟩⟩ := hEarOk
        have hRepSh : (rep + sh) % wc.Kp = repW := by
          obtain ⟨r', f', hE', hR'⟩ := hEarPos rfl
          rw [hWEq] at hE'; have hEq := Prod.mk.inj (List.cons.inj hE').1
          exact hRepSh'.trans (hR'.symm.trans hEq.1.symm)
        have hRep1Sh : ((rep + 1) % sk.Kp + sh) % wc.Kp = (repW + 1) % wc.Kp := by
          have hM : (rep + 1) % sk.Kp = (rep + 1) % wc.Kp := congrArg (fun n => (rep + 1) % n) hSkKp
          rw [hM, Nat.mod_add_mod, show rep + 1 + sh = rep + sh + 1 by omega,
              ← Nat.mod_add_mod (rep + sh), hRepSh]
        have hE0 := wc.hEar_dir ⟨0, by simp [hWEq]⟩
        simp only [hWEq] at hE0
        have hRep1Lt : (rep + 1) % sk.Kp < wc.Kp :=
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (hSkKp.symm ▸ wc.hKpPos)) hSkKp
        have hR1 := (hRing rep hRepLt').trans
          (cRing_idx_eq D hT ha0 hK shW (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) (by rw [hRepSh]))
        have hR2 := (hRing ((rep + 1) % sk.Kp) hRep1Lt).trans
          (cRing_idx_eq D hT ha0 hK shW (Nat.mod_lt _ hKPos) (Nat.mod_lt _ hKPos) (by rw [hRep1Sh]))
        have hCR (x : Nat) :
            cRing D hT ha0 (hK.trans hSkK.symm) shSk ⟨x % sk.K, Nat.mod_lt _ (hSkK.symm ▸ hKPos)⟩ =
            cRing D hT ha0 hK shSk ⟨x % K, Nat.mod_lt _ hKPos⟩ := by
          unfold cRing dihedralShellRing dihedralShellIdx
          exact Fin.ext (by simp [hSkK])
        dsimp only
        rw [hGetE, hCR, hCR, hCR, hR1, hR2, hFmR]
        exact hE0
    hEar_inj := fun e1 e2 _ => by
      have hWFd := hWF; unfold checkSkelS3WF at hWFd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWFd
      obtain ⟨⟨⟨⟨⟨⟨_, hEarWF⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hWFd
      have hLe1 : sk.ears.size ≤ 1 := by
        cases hSE : sk.ears.toList with
        | nil => simp [← Array.length_toList, hSE]
        | cons _ tl => cases tl with
          | nil => simp [← Array.length_toList, hSE]
          | cons _ _ => cases hCS : sk.cSS <;> simp [hSE, hCS, ← Array.length_toList] at hEarWF
      exact Fin.ext (by omega) }⟩⟩

/-! ## Section 4: General `ddd` Orientation & `WalkCore` Extraction (`d ∈ {4, 5}, cSS ∈ {0, 1}`) -/

private structure RingD (D : C30) where
  C : SimpleCycle (deepRingEdges D)
  st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)
  hImgDS : Finset.univ.image C.vertex = deepShellSites D
  hGe4 : 4 ≤ C.length
  hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D
  hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext
  hPrev : ∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev
  hFOutEq : ∀ i : Fin C.length, (st i).fOut = (st (finRotate C.length i)).fIn
  hVRL : ∀ i : Fin C.length, (st i).vR = (st (finRotate C.length i)).vL
  hFOutInj : Function.Injective (fun i : Fin C.length => (st i).fOut)
  hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF
  hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card
  hEulerD : (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D

private abbrev RingD.fin {D : C30} (dr : RingD D) (o : Nat) : Fin dr.C.length :=
  ⟨(0 + o) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩
private abbrev RingD.stAt {D : C30} (dr : RingD D) (o : Nat) := dr.st (dr.fin o)
private lemma RingD.fin_lt {D : C30} (dr : RingD D) {a : Nat} (ha : a < dr.C.length) :
    dr.fin a = ⟨a, ha⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt ha])
private lemma RingD.fin_eq {D : C30} (dr : RingD D) {a b : Nat}
    (h : a % dr.C.length = b % dr.C.length) : dr.fin a = dr.fin b := Fin.ext (by simpa [RingD.fin] using h)
private lemma stD_val {D : C30} (dr : RingD D) {i j : Fin dr.C.length} (h : i = j) {α}
    (f : ∀ k, DeepRingStarData D (dr.C.vertex k) → α) : f i (dr.st i) = f j (dr.st j) := by
  subst h; rfl

private lemma step_face_eq' {D : C30} {C : SimpleCycle (deepRingEdges D)}
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)} {i0 : Nat}
    (p : CycleDDSStep D C st i0) {o r : Nat} (ho : p.off = o) (hr : p.r = r)
    (hrLt : r < (st ⟨(i0 + o) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length) :
    p.face = (st ⟨(i0 + o) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF[r]'hrLt := by
  rcases p with ⟨o', ho', r', hr'⟩; dsimp only at ho hr; subst ho; subst hr; rfl

private lemma zero_chain_vRL' {D : C30} (dr : RingD D) (a k : Nat)
    (hZ : ∀ j, 0 < j → j < k → (dr.stAt (a + j)).ddsF.length = 0) (hk : 0 < k) :
    (dr.stAt a).vR = (dr.stAt (a + k)).vL := by
  have hRot (x) : finRotate dr.C.length (dr.fin x) = dr.fin (x + 1) :=
    Fin.ext (by rw [finRotate_val]; simp [Nat.mod_add_mod])
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; have hV := dr.hVRL (dr.fin a); rwa [hRot a] at hV
    · have hV := dr.hVRL (dr.fin (a + m)); rw [hRot (a + m)] at hV
      have hL : (dr.stAt (a + m + 1)).vL = (dr.stAt (a + (m + 1))).vL :=
        stD_val dr (dr.fin_eq (by rw [Nat.add_assoc])) (fun _ st => st.vL)
      exact (ih (fun j h1 h2 => hZ j h1 (by omega)) (by omega)).trans
        ((ddsV_vL_eq_vR_of_zero _ (hZ m (by omega) (by omega))).trans (hV.trans hL))

private lemma flatMap_finRange_lex' {n : Nat} {β : Type} (len : Fin n → Nat)
    (mk : ∀ i : Fin n, Fin (len i) → β) (key : β → Nat × Nat)
    (hkey : ∀ i r, key (mk i r) = (i.val, r.val)) :
    let xs := (List.finRange n).flatMap fun i => (List.finRange (len i)).map (mk i)
    (∀ t1 t2 (h1 : t1 < xs.length) (h2 : t2 < xs.length), t1 < t2 →
      (key (xs[t1]'h1)).1 < (key (xs[t2]'h2)).1 ∨
      ((key (xs[t1]'h1)).1 = (key (xs[t2]'h2)).1 ∧ (key (xs[t1]'h1)).2 < (key (xs[t2]'h2)).2)) ∧
    (∀ i r, ∃ t, ∃ (ht : t < xs.length), xs[t]'ht = mk i r) := by
  have hAux : ∀ (is : List (Fin n)), is.Pairwise (·.val < ·.val) →
      let ys := is.flatMap fun i => (List.finRange (len i)).map (mk i)
      (∀ t1 t2 (h1 : t1 < ys.length) (h2 : t2 < ys.length), t1 < t2 →
        (key (ys[t1]'h1)).1 < (key (ys[t2]'h2)).1 ∨
        ((key (ys[t1]'h1)).1 = (key (ys[t2]'h2)).1 ∧ (key (ys[t1]'h1)).2 < (key (ys[t2]'h2)).2)) ∧
      (∀ i ∈ is, ∀ r, ∃ t, ∃ (ht : t < ys.length), ys[t]'ht = mk i r) := by
    intro is; induction is with
    | nil => intro _; exact ⟨fun _ _ h1 => by simp at h1, fun _ h => by simp at h⟩
    | cons a rest ih =>
      intro hPw; have ⟨hH, hT⟩ := List.pairwise_cons.mp hPw; have ⟨iL, iC⟩ := ih hT
      set B := (List.finRange (len a)).map (mk a)
      set R := rest.flatMap fun i => (List.finRange (len i)).map (mk i)
      have hKB (i) (hi : i < B.length) : key (B[i]'hi) = (a.val, i) := by
        change key (((List.finRange (len a)).map (mk a))[i]'hi) = (a.val, i)
        rw [List.getElem_map, List.getElem_finRange, hkey]; rfl
      refine ⟨fun t1 t2 h1 h2 h12 => ?_, fun i hi r => ?_⟩
      · have hCons : (a :: rest).flatMap (fun i => (List.finRange (len i)).map (mk i)) = B ++ R :=
          List.flatMap_cons
        simp only [hCons, List.length_append] at h1 h2 ⊢
        by_cases c1 : t1 < B.length <;> by_cases c2 : t2 < B.length
        · rw [List.getElem_append_left c1, List.getElem_append_left c2, hKB t1 c1, hKB t2 c2]
          exact Or.inr ⟨rfl, h12⟩
        · rw [List.getElem_append_left c1, List.getElem_append_right (by omega), hKB t1 c1]
          obtain ⟨j, hj, hjM⟩ := List.mem_flatMap.mp (List.getElem_mem (show t2 - B.length < R.length by omega))
          obtain ⟨s, _, hsE⟩ := List.mem_map.mp hjM
          rw [← hsE, hkey]; exact Or.inl (hH j hj)
        · omega
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact iL (t1 - B.length) (t2 - B.length) (by omega) (by omega) (by omega)
      · have hCons : (a :: rest).flatMap (fun i => (List.finRange (len i)).map (mk i)) = B ++ R :=
          List.flatMap_cons
        simp only [hCons, List.length_append]
        rcases List.mem_cons.mp hi with rfl | hR
        · exact ⟨r.val, by simp only [B, List.length_map, List.length_finRange]; omega,
            by rw [List.getElem_append_left (by simp [B])]; simp [B]⟩
        · obtain ⟨t, ht, hE⟩ := iC i hR r
          refine ⟨B.length + t, by omega, ?_⟩
          rw [List.getElem_append_right (by omega)]
          exact (show R[B.length + t - B.length]'(by omega) = R[t]'ht by congr 1; omega).trans hE
  have hPw : (List.finRange n).Pairwise (·.val < ·.val) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj h => by simp [List.getElem_finRange, h]
  exact ⟨(hAux _ hPw).1, fun i r => (hAux _ hPw).2 i (List.mem_finRange i) r⟩

private lemma coeff_two_faces' {D : C30} {coeff : D.Face → ZMod 2} {cyc : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cyc)
    {u v : Fin D.m} (hadj : VoronoiAdjacent D.center u v)
    {f1 f2 : D.Face} (hne : f1 ≠ f2) (h1u : u ∈ f1.val) (h1v : v ∈ f1.val)
    (h2u : u ∈ f2.val) (h2v : v ∈ f2.val) :
    coeff f1 + coeff f2 = cyc (edgeOfAdjacent hadj) := by
  let e := edgeOfAdjacent hadj; have hEval := congrFun hfill e; rw [Finset.sum_apply] at hEval
  have hFilt : Finset.univ.filter (fun f => touch f e) = {f1, f2} :=
    (Finset.eq_of_subset_of_card_le (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, *]⟩)
      (by rw [Finset.card_pair hne]; exact touching_faces_card_le_two D.normalizedCover e)).symm
  have h1 := edgeCoefficient_eq_filter coeff e; unfold edgeCoefficient at h1
  rw [hFilt, Finset.sum_pair hne] at h1
  exact h1.symm.trans (by simpa [Pi.smul_apply, smul_eq_mul] using hEval)

private lemma deepRing_base_d45 (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30) :
    Nonempty (RingD D) := by
  have hConn := deepGraphConnected_of_m30 D hT hm30
  have hBN := deepRingEdges_balanced_nonempty D hT hConn
  let C : SimpleCycle (deepRingEdges D) := Classical.choice (exists_simpleCycle hBN.1 hBN.2)
  have hCov := deepRingEdges_cycle_covers_all D hConn C
  have hDS (i : Fin C.length) : C.vertex i ∈ deepShellSites D := by
    rw [← hCov.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hS (i : Fin C.length) : C.vertex i ∈ ShellSites D := (Finset.mem_filter.mp (hDS i)).1
  let st (i : Fin C.length) : DeepRingStarData D (C.vertex i) :=
    deepRingEdges_star_data D hConn (C.vertex i) (hDS i)
  have hNext (i : Fin C.length) : C.vertex (finRotate C.length i) = (st i).sNext := by
    have hm : (C.vertex i, C.vertex (finRotate C.length i)) ∈ outgoing (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨C.edge_mem i, rfl⟩
    rw [(st i).out_eq, Finset.mem_singleton] at hm; exact congrArg Prod.snd hm
  have hPrev (i : Fin C.length) : C.vertex ((finRotate C.length).symm i) = (st i).sPrev := by
    have hE : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ deepRingEdges D := by
      have h := C.edge_mem ((finRotate C.length).symm i); rwa [(finRotate C.length).apply_symm_apply i] at h
    have hm : (C.vertex ((finRotate C.length).symm i), C.vertex i) ∈ incoming (deepRingEdges D) (C.vertex i) :=
      Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(st i).in_eq, Finset.mem_singleton] at hm; exact congrArg Prod.fst hm
  have hFOutEq (i : Fin C.length) : (st i).fOut = (st (finRotate C.length i)).fIn :=
    directed_edge_unique D.normalizedCover _ _ (C.vertex i, C.vertex (finRotate C.length i))
      (by rw [hNext i]; exact (st i).fOut_dir)
      (by have hP := hPrev (finRotate C.length i); rw [(finRotate C.length).symm_apply_apply] at hP
          rw [hP]; exact (st _).fIn_dir)
  have hVRL (i : Fin C.length) : (st i).vR = (st (finRotate C.length i)).vL := by
    have hSet : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
        {(st (finRotate C.length i)).vL, C.vertex i, C.vertex (finRotate C.length i)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st (finRotate C.length i)).fIn_val
      have hP := hPrev (finRotate C.length i); rw [(finRotate C.length).symm_apply_apply i] at hP
      rw [← hP] at h2; rw [← h1, ← h2, hFOutEq i]
    have hRmem : (st i).vR ∈ ({(st (finRotate C.length i)).vL, C.vertex i,
        C.vertex (finRotate C.length i)} : Finset (Fin D.m)) := by rw [← hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
    rcases hRmem with hEq | h1 | h2
    · exact hEq
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (h1.symm ▸ hS i) (st i).vR_mem).elim
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D)
        (h2.symm ▸ hS (finRotate C.length i)) (st i).vR_mem).elim
  have hFOutInj : Function.Injective (fun i : Fin C.length => (st i).fOut) := by
    intro i j hij; dsimp only at hij
    have hVal : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
        {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
      have h1 := (st i).fOut_val; rw [← hNext i] at h1
      have h2 := (st j).fOut_val; rw [← hNext j] at h2; rw [← h1, ← h2, hij]
    have hiM : C.vertex i ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by
      rw [← hVal]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiM
    rcases hiM with hD | hEq | hSwap
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD.symm ▸ (st j).vR_mem)).elim
    · exact C.vertex_injective hEq
    · have hiN : C.vertex (finRotate C.length i) ∈
          ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset (Fin D.m)) := by
        rw [← hVal]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiN
      rcases hiN with hD | hRev | hEqN
      · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (hD.symm ▸ (st j).vR_mem)).elim
      · have hDirI : (C.vertex i, C.vertex (finRotate C.length i)) ∈ directedEdges (positiveTriangle (st i).fOut) := by
          rw [hNext i]; exact (st i).fOut_dir
        have hDirJ : (C.vertex j, C.vertex (finRotate C.length j)) ∈ directedEdges (positiveTriangle (st i).fOut) := by
          rw [hij, hNext j]; exact (st j).fOut_dir
        rw [← hSwap, ← hRev] at hDirJ
        exact (positive_no_reverse D.normalizedCover _ hDirI hDirJ).elim
      · have hv := congrArg Fin.val ((C.vertex_injective hSwap).trans (C.vertex_injective hEqN).symm)
        rw [finRotate_val] at hv
        have := i.isLt; have := hCov.2
        by_cases hlt : i.val + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hv; omega
  have hDdsUniq : ∀ f ∈ ddsFaces D, ∃! i : Fin C.length, f ∈ (st i).ddsF := by
    intro f hf; have hCard := (Finset.mem_filter.mp hf).2
    have hSubS : (f.val \ DeepSites D).card = 1 := by
      have hC := congrArg Finset.card (Finset.sdiff_union_inter f.val (DeepSites D))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), f.card, hCard] at hC; omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp hSubS
    have hsMem : s ∈ f.val \ DeepSites D := by rw [hsEq]; simp
    have hsF := (Finset.mem_sdiff.mp hsMem).1; have hsND := (Finset.mem_sdiff.mp hsMem).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by rw [hCard]; omega)
    have hadj := adjacent_of_face D f (a := z) (b := s) (fun h => hsND (by rw [← h]; exact (Finset.mem_inter.mp hz).2))
      (Finset.mem_inter.mp hz).1 hsF
    have hsI := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1 (mem_neighbors.mpr hadj)
    have hsDS : s ∈ deepShellSites D :=
      Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hsI).resolve_right hsND, z, (Finset.mem_inter.mp hz).2, hadj.symm⟩
    rw [← hCov.1] at hsDS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsDS
    refine ⟨i, ((st i).ddsF_iff f).mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsF⟩, hf⟩), ?_⟩
    intro j hj; have hInc := Finset.mem_inter.mp (((st j).ddsF_iff f).mp hj)
    have hMemS : C.vertex j ∈ f.val \ DeepSites D :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hInc.1).2,
        Finset.disjoint_left.mp (disjoint_shell_deep D) (hS j)⟩
    rw [hsEq, Finset.mem_singleton] at hMemS; exact C.vertex_injective hMemS
  have hSumDds : (∑ i : Fin C.length, (st i).ddsF.length) = (ddsFaces D).card := by
    simp_rw [fun i : Fin C.length => (List.toFinset_card_of_nodup (st i).ddsF_nodup).symm]
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin C.length)) : Set (Fin C.length))
        (fun i => (st i).ddsF.toFinset) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun f hfi hfj => by
        obtain ⟨k, _, hkU⟩ := hDdsUniq f (Finset.mem_inter.mp (((st i).ddsF_iff f).mp (List.mem_toFinset.mp hfi))).2
        exact hij ((hkU i (List.mem_toFinset.mp hfi)).trans (hkU j (List.mem_toFinset.mp hfj)).symm)
    have hUn : Finset.univ.biUnion (fun i : Fin C.length => (st i).ddsF.toFinset) = ddsFaces D := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨i, hf⟩ => (Finset.mem_inter.mp (((st i).ddsF_iff f).mp hf)).2,
             fun hf => let ⟨i, hi, _⟩ := hDdsUniq f hf; ⟨i, hi⟩⟩
    rw [← Finset.card_biUnion hDisj, hUn]
  exact ⟨⟨C, st, hCov.1, hCov.2, hS, hNext, hPrev, hFOutEq, hVRL, hFOutInj, hDdsUniq, hSumDds,
    (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT hConn).1⟩⟩

private lemma fOut_dir_star {D : C30} (dr : RingD D) (i : Fin dr.C.length) :
    dirE (dr.st i).fOut =
      {(dr.C.vertex i, dr.C.vertex (finRotate dr.C.length i)),
       (dr.C.vertex (finRotate dr.C.length i), (dr.st i).vR),
       ((dr.st i).vR, dr.C.vertex i)} := by
  have hfO := (dr.st i).fOut_dir; have hVal := (dr.st i).fOut_val
  rw [← dr.hNext i] at hfO hVal
  exact dir_of_two_verts' (dr.st i).fOut hfO (by rw [hVal]; simp)
    (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e.symm ▸ dr.hS i) (dr.st i).vR_mem)
    (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e.symm ▸ dr.hS _) (dr.st i).vR_mem)

private lemma ddsFace_dir_star {D : C30} (dr : RingD D) (i : Fin dr.C.length)
    (r : Nat) (hr : r < (dr.st i).ddsF.length) :
    let u := (dr.st i).ddsV[r]'(by rw [(dr.st i).hLen]; omega)
    let v := (dr.st i).ddsV[r + 1]'(by rw [(dr.st i).hLen]; omega)
    dirE ((dr.st i).ddsF[r]'hr) = {(dr.C.vertex i, v), (v, u), (u, dr.C.vertex i)} := by
  have hD := ddsF_dir_eq (dr.hS i) (dr.st i) ((dr.hPrev i) ▸ dr.hS _) r hr
  have hv := (dr.st i).ddsF_verts r hr
  have hRes := dir_of_two_verts' ((dr.st i).ddsF[r]'hr) hD.2.1 (by rw [hv]; simp)
    (fun e => Finset.disjoint_left.mp (disjoint_shell_deep D) (e.symm ▸ dr.hS i)
      ((dr.st i).ddsV_mem _ (List.getElem_mem _)))
    (dirE_props hD.2.2).2.2.symm
  dsimp only [dirE]; rw [hRes]

private lemma dss_img_eq {D : C30} (dr : RingD D) {K cSS : Nat}
    (_hK : shellCount D = K) (hCLen : dr.C.length = K - cSS)
    (hCard : (dssFaces D).card = K - cSS) :
    Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D :=
  Finset.eq_of_subset_of_card_le
    (fun _ hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (dr.st i).fOut_dss)
    (by rw [Finset.card_image_of_injective _ dr.hFOutInj, Finset.card_univ, Fintype.card_fin,
            hCLen, hCard])

private lemma deep_on_ddsV_of_f_le_3 {D : C30} {d : Nat} (hd : deepCount D = d)
    (hD45 : d = 4 ∨ d = 5) (hF3 : (dddFaces D).card ≤ 3)
    (dr : RingD D) (hDssImg : Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D)
    {z : Fin D.m} (hzD : z ∈ DeepSites D) :
    ∃ i : Fin dr.C.length, z ∈ (dr.st i).ddsV := by
  by_contra hNone; push Not at hNone
  have hDeg := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
  have hSub : neighbors D.center z ⊆ (DeepSites D).erase z := fun x hx => by
    have hadj := mem_neighbors.mp hx
    have hxI := (deep_site_degree_split D hzD).1 hx
    rcases Finset.mem_union.mp hxI with hxS | hxD
    · exfalso
      obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have htc := (touch_iff f (edgeOfAdjacent hadj)).mpr ⟨hf1, hf2⟩
      have hzF : z ∈ f.val := htc (by simp [edgeOfAdjacent])
      have hxF : x ∈ f.val := htc (by simp [edgeOfAdjacent])
      have hge1 : 1 ≤ (f.val ∩ DeepSites D).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzF, hzD⟩⟩
      have hle2 : (f.val ∩ DeepSites D).card ≤ 2 := by
        have hC := Finset.card_le_card (show f.val ∩ DeepSites D ⊆ f.val.erase x from fun y hy =>
          Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp (disjoint_shell_deep D)
            (e ▸ hxS) (Finset.mem_inter.mp hy).2, (Finset.mem_inter.mp hy).1⟩)
        rw [Finset.card_erase_of_mem hxF, f.card] at hC; omega
      interval_cases hc : (f.val ∩ DeepSites D).card
      · have hDss : f ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rw [← hDssImg] at hDss; obtain ⟨i, _, hiE⟩ := Finset.mem_image.mp hDss
        have hVal := (dr.st i).fOut_val; rw [← dr.hNext i, hiE] at hVal; rw [hVal] at hzF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
        rcases hzF with hzR | hz1 | hz2
        · exact hNone i (hzR ▸ List.mem_of_getLast? (dr.st i).ddsV_last)
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hz1 ▸ dr.hS i) hzD
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hz2 ▸ dr.hS _) hzD
      · obtain ⟨i, hiF, _⟩ := dr.hDdsUniq f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        obtain ⟨r, hr, hFr⟩ := List.getElem_of_mem hiF
        have hVal := (dr.st i).ddsF_verts r hr; rw [hFr] at hVal; rw [hVal] at hzF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
        rcases hzF with hzS | hz1 | hz2
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hzS ▸ dr.hS i) hzD
        · exact hNone i (hz1 ▸ List.getElem_mem _)
        · exact hNone i (hz2 ▸ List.getElem_mem _)
    · exact Finset.mem_erase.mpr ⟨hadj.1.symm, hxD⟩
  have hCardLe := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem hzD, DeepSites_card, hd] at hCardLe
  change 4 ≤ (neighbors D.center z).card at hDeg
  rcases hD45 with rfl | rfl
  · omega
  · have hEqN : neighbors D.center z = (DeepSites D).erase z :=
      Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_erase_of_mem hzD, DeepSites_card, hd]; omega)
    -- Double-count `(w ∈ neighbors z, f ∈ dddFaces D)` with `w ∈ f.val ∧ z ∈ f.val`.
    let P := (neighbors D.center z).sigma fun w =>
      (dddFaces D).filter fun f => z ∈ f.val ∧ w ∈ f.val
    have hLow : 2 * (neighbors D.center z).card ≤ P.card := by
      rw [Finset.card_sigma]
      calc 2 * (neighbors D.center z).card = ∑ _ ∈ neighbors D.center z, 2 := by
            simp [Finset.sum_const, Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun w hw => by
            have hadj := mem_neighbors.mp hw
            obtain ⟨f1, hf1a, hf1b⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
            have htc := (touch_iff f1 (edgeOfAdjacent hadj)).mpr ⟨hf1a, hf1b⟩
            have hz1 : z ∈ f1.val := htc (by simp [edgeOfAdjacent])
            have hw1 : w ∈ f1.val := htc (by simp [edgeOfAdjacent])
            obtain ⟨f2, hne, hz2, hw2⟩ := interior_edge_second_face_of_mem D
              (DeepSites_subset_interior D hzD) f1 hz1 hw1 hadj.1
            have hAllD (f : D.Face) (hzF : z ∈ f.val) : f ∈ dddFaces D :=
              (mem_dddFaces_iff D f).mpr fun y hy => by
                by_cases yz : y = z
                · exact yz ▸ hzD
                · have hN : y ∈ neighbors D.center z := mem_neighbors.mpr (adjacent_of_face D f yz hy hzF).symm
                  rw [hEqN] at hN; exact (Finset.mem_erase.mp hN).2
            have hSub2 : ({f1, f2} : Finset D.Face) ⊆
                (dddFaces D).filter fun f => z ∈ f.val ∧ w ∈ f.val := fun f hf => by
              simp at hf; rcases hf with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hAllD _ hz1, hz1, hw1⟩
              · exact Finset.mem_filter.mpr ⟨hAllD _ hz2, hz2, hw2⟩
            simpa [Finset.card_pair hne.symm] using Finset.card_le_card hSub2
    have hHigh : P.card ≤ 2 * (dddFaces D).card := by
      have hSwap : P.card = ∑ f ∈ dddFaces D,
          ((neighbors D.center z).filter fun w => z ∈ f.val ∧ w ∈ f.val).card := by
        calc P.card = (P.image fun p => (⟨p.2, p.1⟩ : Sigma fun _ : D.Face => Fin D.m)).card := by
              rw [Finset.card_image_of_injective _ fun p q h => by
                cases p; cases q; simp at h; exact Sigma.ext h.2 (heq_of_eq h.1)]
          _ = (((dddFaces D).sigma fun f =>
                (neighbors D.center z).filter fun w => z ∈ f.val ∧ w ∈ f.val)).card := by
              congr 1; ext ⟨f, w⟩
              simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, P, Sigma.mk.injEq]
              exact ⟨fun ⟨⟨w', f'⟩, ⟨hw', hf', hz', hw2'⟩, h1, h2⟩ => by
                       have hfE : f' = f := h1
                       have hwE : w' = w := eq_of_heq h2
                       subst hwE; subst hfE; exact ⟨hf', hw', hz', hw2'⟩,
                     fun ⟨hf, hw, hz, hw2⟩ => ⟨⟨w, f⟩, ⟨hw, hf, hz, hw2⟩, rfl, HEq.rfl⟩⟩
          _ = _ := Finset.card_sigma _ _
      rw [hSwap]
      calc _ ≤ ∑ _ ∈ dddFaces D, 2 := Finset.sum_le_sum fun f _ => by
            by_cases hzF : z ∈ f.val
            · have hS : (neighbors D.center z).filter (fun w => z ∈ f.val ∧ w ∈ f.val) ⊆
                  f.val.erase z := fun w hw => by
                obtain ⟨hwN, _, hwF⟩ := Finset.mem_filter.mp hw
                exact Finset.mem_erase.mpr ⟨(mem_neighbors.mp hwN).1.symm, hwF⟩
              have hC := Finset.card_le_card hS
              rw [Finset.card_erase_of_mem hzF, f.card] at hC; omega
            · simp [hzF]
        _ = 2 * (dddFaces D).card := by simp [Finset.sum_const, Nat.mul_comm]
    omega

private lemma mem_deep_on_step_u {D : C30} {dr : RingD D}
    {stp : List (CycleDDSStep D dr.C dr.st 0)}
    (hCov : ∀ o (_ho : o < dr.C.length) r (_hr : r < (dr.stAt o).ddsF.length),
      ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).off = o ∧ (stp[t]'ht).r = r)
    (hStepNext : ∀ t (ht : t < stp.length),
      (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(Nat.mod_lt _ (by omega))).u)
    {z : Fin D.m} {i : Fin dr.C.length} (hzV : z ∈ (dr.st i).ddsV)
    (hAnyPos : 0 < stp.length) :
    ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).u = z := by
  obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hzV
  by_cases hLen0 : (dr.st i).ddsF.length = 0
  · have hzL : z = (dr.st i).vL := by
      have h1 : (dr.st i).ddsV.length = 1 := by rw [(dr.st i).hLen, hLen0]
      have hH := (dr.st i).ddsV_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hH
      have hr0 : r = 0 := by omega
      subst hr0; exact hrE.symm.trans (Option.some.inj hH)
    have hExist : ∃ k : Nat, 0 < k ∧ 0 < (dr.stAt (i.val + (dr.C.length - k % dr.C.length))).ddsF.length := by
      have hp := stp[0]'hAnyPos
      let k0 := (i.val + dr.C.length - hp.off) % dr.C.length
      let k1 := if k0 = 0 then dr.C.length else k0
      have hMod : k1 % dr.C.length = k0 := by
        dsimp [k1]; split_ifs with hz
        · rw [Nat.mod_self, hz]
        · exact Nat.mod_eq_of_lt (Nat.mod_lt _ dr.C.length_pos)
      have hEqO : dr.fin (i.val + (dr.C.length - k1 % dr.C.length)) = dr.fin hp.off := by
        rw [hMod]; apply Fin.ext; dsimp [RingD.fin, k0]; rw [Nat.zero_add, Nat.zero_add]
        have hP := hp.hoffLt; have hI := i.isLt
        by_cases hle : hp.off ≤ i.val
        · rw [show i.val + dr.C.length - hp.off = (i.val - hp.off) + dr.C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - hp.off < dr.C.length),
              show i.val + (dr.C.length - (i.val - hp.off)) = hp.off + dr.C.length by omega,
              Nat.add_mod_right]
        · rw [Nat.mod_eq_of_lt (by omega : i.val + dr.C.length - hp.off < dr.C.length),
              show i.val + (dr.C.length - (i.val + dr.C.length - hp.off)) = hp.off by omega]
      refine ⟨k1, by have := dr.C.length_pos; dsimp [k1]; split_ifs <;> omega, ?_⟩
      rw [stD_val dr hEqO (fun _ x => x.ddsF.length)]
      have h0 : 0 < (dr.st (dr.fin hp.off)).ddsF.length := by
        have hF : dr.fin hp.off = ⟨(0 + hp.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ :=
          Fin.ext (by simp)
        rw [stD_val dr hF (fun _ x => x.ddsF.length)]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp.hrLt
      exact h0
    let k := Nat.find hExist
    have hkSpec := Nat.find_spec hExist
    have hkPos : 0 < k := hkSpec.1
    have hkLe : k ≤ dr.C.length := by
      by_contra hGt; have hp := stp[0]'hAnyPos
      let k0 := (i.val + dr.C.length - hp.off) % dr.C.length
      let k1 := if k0 = 0 then dr.C.length else k0
      have hk1Le : k1 ≤ dr.C.length := by dsimp [k1]; split_ifs <;> [exact le_rfl; exact (Nat.mod_lt _ dr.C.length_pos).le]
      have hk1Lt : k1 < k := lt_of_le_of_lt hk1Le (by omega)
      have hMod : k1 % dr.C.length = k0 := by
        dsimp [k1]; split_ifs with hz
        · rw [Nat.mod_self, hz]
        · exact Nat.mod_eq_of_lt (Nat.mod_lt _ dr.C.length_pos)
      have hEqO : dr.fin (i.val + (dr.C.length - k1 % dr.C.length)) = dr.fin hp.off := by
        rw [hMod]; apply Fin.ext; dsimp [RingD.fin, k0]; rw [Nat.zero_add, Nat.zero_add]; have hP := hp.hoffLt; have hI := i.isLt
        by_cases hle : hp.off ≤ i.val
        · rw [show i.val + dr.C.length - hp.off = (i.val - hp.off) + dr.C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - hp.off < dr.C.length),
              show i.val + (dr.C.length - (i.val - hp.off)) = hp.off + dr.C.length by omega,
              Nat.add_mod_right]
        · rw [Nat.mod_eq_of_lt (by omega : i.val + dr.C.length - hp.off < dr.C.length),
              show i.val + (dr.C.length - (i.val + dr.C.length - hp.off)) = hp.off by omega]
      exact Nat.find_min hExist hk1Lt ⟨by have := dr.C.length_pos; dsimp [k1]; split_ifs <;> omega, by
        rw [stD_val dr hEqO (fun _ x => x.ddsF.length)]
        have hF : dr.fin hp.off = ⟨(0 + hp.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ :=
          Fin.ext (by simp)
        rw [stD_val dr hF (fun _ x => x.ddsF.length)]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp.hrLt⟩
    have hKMod : k % dr.C.length = if k = dr.C.length then 0 else k := by
      split_ifs with he
      · rw [he, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    let oPrev := (i.val + (dr.C.length - k % dr.C.length)) % dr.C.length
    have hOPrevP : 0 < (dr.stAt oPrev).ddsF.length := by
      have hEq : dr.fin oPrev = dr.fin (i.val + (dr.C.length - k % dr.C.length)) := dr.fin_eq (Nat.mod_mod _ _)
      rw [stD_val dr hEq (fun _ x => x.ddsF.length)]
      exact hkSpec.2
    have hMid : ∀ j, 0 < j → j < k → (dr.stAt (oPrev + j)).ddsF.length = 0 := fun j h1 h2 => by
      by_contra hnz
      have hjLt : k - j < k := by omega
      have hEq : dr.fin (i.val + (dr.C.length - (k - j) % dr.C.length)) = dr.fin (oPrev + j) := by
        apply Fin.ext; dsimp [RingD.fin, oPrev]; rw [Nat.zero_add, Nat.zero_add]
        rw [Nat.mod_add_mod, Nat.mod_eq_of_lt (show k - j < dr.C.length by omega), hKMod]
        split_ifs with he
        · rw [he, Nat.sub_zero,
              show i.val + dr.C.length + j = (i.val + (dr.C.length - (dr.C.length - j))) + dr.C.length by omega,
              Nat.add_mod_right]
        · exact congrArg (· % dr.C.length) (by omega)
      exact Nat.find_min hExist hjLt ⟨by omega, by
        rw [stD_val dr hEq (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hnz⟩
    have hVRL := zero_chain_vRL' dr oPrev k hMid hkPos
    have hEnd : dr.fin (oPrev + k) = i := by
      apply Fin.ext; dsimp [RingD.fin, oPrev]; rw [Nat.zero_add]
      rw [Nat.mod_add_mod, hKMod]; split_ifs with he
      · rw [he, Nat.sub_zero, show i.val + dr.C.length + dr.C.length = i.val + dr.C.length + dr.C.length by rfl,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · rw [show i.val + (dr.C.length - k) + k = i.val + dr.C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hZVR : z = (dr.stAt oPrev).vR :=
      hzL.trans ((stD_val dr hEnd.symm (fun _ st => st.vL)).trans hVRL.symm)
    obtain ⟨t, ht, hO, hR⟩ := hCov oPrev (Nat.mod_lt _ dr.C.length_pos)
      ((dr.stAt oPrev).ddsF.length - 1) (by omega)
    refine ⟨(t + 1) % stp.length, Nat.mod_lt _ hAnyPos, ?_⟩
    rw [← hStepNext t ht, hZVR]
    have hLast := (dr.stAt oPrev).ddsV_last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
      (by rw [(dr.stAt oPrev).hLen]; omega)] at hLast
    have hV : (stp[t]'ht).v = (dr.stAt oPrev).ddsV[(dr.stAt oPrev).ddsF.length - 1 + 1]'(by
        rw [(dr.stAt oPrev).hLen]; omega) := by
      rcases hQ : stp[t]'ht with ⟨o1, _, r1, _⟩; rw [hQ] at hO hR; dsimp only at hO hR; subst hO; subst hR
      dsimp only [CycleDDSStep.v, RingD.stAt, RingD.fin]
    rw [hV]
    have hIdx : (dr.stAt oPrev).ddsF.length - 1 + 1 = (dr.stAt oPrev).ddsV.length - 1 := by
      rw [(dr.stAt oPrev).hLen]; omega
    exact (by congr 1 : _ = (dr.stAt oPrev).ddsV[(dr.stAt oPrev).ddsV.length - 1]'_).trans
      (Option.some.inj hLast)
  · by_cases hrl : r < (dr.st i).ddsF.length
    · have hI : dr.fin i.val = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      have hFL : (dr.stAt i.val).ddsF.length = (dr.st i).ddsF.length :=
        stD_val dr hI (fun _ x => x.ddsF.length)
      obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt r (hFL.symm ▸ hrl)
      refine ⟨t, ht, ?_⟩
      have hG : (dr.stAt i.val).ddsV[r]'(by rw [(dr.stAt i.val).hLen]; omega) =
          (dr.st i).ddsV[r]'hr := by
        have : ∀ (j : Fin dr.C.length) (hj : j = i) (hr' : r < (dr.st j).ddsV.length),
            (dr.st j).ddsV[r]'hr' = (dr.st i).ddsV[r]'hr := by rintro _ rfl _; rfl
        exact this _ hI _
      have hU : (stp[t]'ht).u = (dr.stAt i.val).ddsV[r]'(by rw [(dr.stAt i.val).hLen]; omega) := by
        rcases hQ : stp[t]'ht with ⟨o1, _, r1, _⟩; rw [hQ] at hO hR; dsimp only at hO hR; subst hO; subst hR
        dsimp only [CycleDDSStep.u, RingD.stAt, RingD.fin]
      exact hU.trans (hG.trans hrE)
    · have hrr : r = (dr.st i).ddsF.length := by have := (dr.st i).hLen; omega
      have hI : dr.fin i.val = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      have hFL : (dr.stAt i.val).ddsF.length = (dr.st i).ddsF.length :=
        stD_val dr hI (fun _ x => x.ddsF.length)
      obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt ((dr.st i).ddsF.length - 1) (by omega)
      refine ⟨(t + 1) % stp.length, Nat.mod_lt _ hAnyPos, ?_⟩
      rw [← hStepNext t ht]
      have hG : (dr.stAt i.val).ddsV[(dr.st i).ddsF.length - 1 + 1]'(by rw [(dr.stAt i.val).hLen]; omega) =
          (dr.st i).ddsV[r]'hr := by
        have : ∀ (j : Fin dr.C.length) (hj : j = i) (hr' : r < (dr.st j).ddsV.length),
            (dr.st j).ddsV[r]'hr' = (dr.st i).ddsV[r]'hr := by rintro _ rfl _; rfl
        have hEqR : (dr.st i).ddsF.length - 1 + 1 = r := by omega
        simpa [hEqR] using this _ hI (by rw [hI]; exact hr)
      have hV : (stp[t]'ht).v = (dr.stAt i.val).ddsV[(dr.st i).ddsF.length - 1 + 1]'(by
          rw [(dr.stAt i.val).hLen]; omega) := by
        rcases hQ : stp[t]'ht with ⟨o1, _, r1, _⟩; rw [hQ] at hO hR; dsimp only at hO hR; subst hO; subst hR
        dsimp only [CycleDDSStep.v, RingD.stAt, RingD.fin]
      exact hV.trans (hG.trans hrE)

/-- **General `four_cycle_ddd` helper**: 2-element `S ⊆ dddFaces D` covering a directed
4-cycle `(a,b),(b,c),(c,d),(d,a)` splits into `[(a,b,c),(a,c,d)]` or `[(b,c,d),(b,d,a)]`. -/
private lemma four_cycle_ddd_split {D : C30} {S : Finset D.Face} (hS2 : S.card = 2)
    {a b c d : Fin D.m} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : ∃ f ∈ S, (a, b) ∈ dirE f) (h2 : ∃ f ∈ S, (b, c) ∈ dirE f)
    (h3 : ∃ f ∈ S, (c, d) ∈ dirE f) (h4 : ∃ f ∈ S, (d, a) ∈ dirE f) :
    (∃ f0 ∈ S, ∃ f1 ∈ S, f0 ≠ f1 ∧
      dirE f0 = {(a, b), (b, c), (c, a)} ∧ dirE f1 = {(a, c), (c, d), (d, a)}) ∨
    (∃ f0 ∈ S, ∃ f1 ∈ S, f0 ≠ f1 ∧
      dirE f0 = {(b, c), (c, d), (d, b)} ∧ dirE f1 = {(b, d), (d, a), (a, b)}) := by
  obtain ⟨f0, hf0, hAB⟩ := h1
  have hE : (S.erase f0).card = 1 := by rw [Finset.card_erase_of_mem hf0, hS2]
  obtain ⟨f1, hf1E⟩ := Finset.card_eq_one.mp hE
  have hM : f1 ∈ S.erase f0 := by rw [hf1E]; simp
  have hf1 : f1 ∈ S := (Finset.mem_erase.mp hM).2
  have h01 : f0 ≠ f1 := (Finset.mem_erase.mp hM).1.symm
  have hInPair (f : D.Face) (hf : f ∈ S) : f = f0 ∨ f = f1 := by
    by_cases xe : f = f0
    · exact Or.inl xe
    · have := Finset.mem_erase.mpr ⟨xe, hf⟩; rw [hf1E, Finset.mem_singleton] at this; exact Or.inr this
  have hNotAll (f : D.Face) (hA : a ∈ f.val) (hB : b ∈ f.val) (hC : c ∈ f.val) (hD : d ∈ f.val) :
      False := by
    have h4C : ({a, b, c, d} : Finset (Fin D.m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    have hLe := Finset.card_le_card (show ({a, b, c, d} : Finset _) ⊆ f.val from fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    rw [h4C, f.card] at hLe; omega
  have hF0_3rd : c ∈ f0.val ∨ d ∈ f0.val := by
    by_contra hN; push Not at hN
    have hF1_of {u v : Fin D.m} (hu : u = c ∨ u = d) (hEx : ∃ f ∈ S, (u, v) ∈ dirE f) :
        u ∈ f1.val ∧ v ∈ f1.val := by
      obtain ⟨f, hf, hEf⟩ := hEx
      obtain ⟨_, _, huF, hvF, _⟩ := directed_edge_owners D.normalizedCover f hEf
      rcases hInPair f hf with hfE | hfE <;> rw [hfE] at hEf huF hvF
      · rcases hu with rfl | rfl
        · exact absurd huF hN.1
        · exact absurd huF hN.2
      · exact ⟨huF, hvF⟩
    have hb1 : b ∈ f1.val := by
      obtain ⟨f, hf, hEf⟩ := h2
      rcases hInPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exact absurd (dirE_props hEf).2.1 hN.1
      · exact (dirE_props hEf).1
    exact hNotAll f1 (hF1_of (Or.inr rfl) h4).2 hb1
      (hF1_of (Or.inl rfl) h3).1 (hF1_of (Or.inl rfl) h3).2
  rcases hF0_3rd with hc0 | hd0
  · left
    have hD0 := dir_of_two_verts' f0 hAB hc0 hac.symm hbc.symm
    have hdNot0 : d ∉ f0.val := by rw [face_val_of_dir' hD0]; simp [had.symm, hbd.symm, hcd.symm]
    have hCD1 : (c, d) ∈ dirE f1 := by
      obtain ⟨f, hf, hEf⟩ := h3
      rcases hInPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exact absurd (dirE_props hEf).2.1 hdNot0
      · exact hEf
    have ha1 : a ∈ f1.val := by
      obtain ⟨f, hf, hEf⟩ := h4
      rcases hInPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exact absurd (dirE_props hEf).1 hdNot0
      · exact (dirE_props hEf).2.1
    exact ⟨f0, hf0, f1, hf1, h01, hD0,
      by dsimp only [dirE]; rw [dir_of_two_verts' f1 hCD1 ha1 hac had]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · right
    have hD0 := dir_of_two_verts' f0 hAB hd0 had.symm hbd.symm
    have hcNot0 : c ∉ f0.val := by rw [face_val_of_dir' hD0]; simp [hac.symm, hbc.symm, hcd]
    have hBC1 : (b, c) ∈ dirE f1 := by
      obtain ⟨f, hf, hEf⟩ := h2
      rcases hInPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exact absurd (dirE_props hEf).2.1 hcNot0
      · exact hEf
    have hd1 : d ∈ f1.val := by
      obtain ⟨f, hf, hEf⟩ := h3
      rcases hInPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exact absurd (dirE_props hEf).1 hcNot0
      · exact (dirE_props hEf).2.1
    exact ⟨f1, hf1, f0, hf0, h01.symm, dir_of_two_verts' f1 hBC1 hd1 hbd.symm hcd.symm,
      by dsimp only [dirE]; rw [hD0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

private lemma ddd_tri_of_f1 {D : C30} (hF1 : (dddFaces D).card = 1)
    {a b c : Fin D.m} (hac : c ≠ a) (hbc : c ≠ b)
    (h1 : ∃ f ∈ dddFaces D, (a, b) ∈ dirE f)
    (h2 : ∃ f ∈ dddFaces D, (b, c) ∈ dirE f) :
    ∃ f0 ∈ dddFaces D, dirE f0 = {(a, b), (b, c), (c, a)} := by
  obtain ⟨f0, hf0, hAB⟩ := h1
  obtain ⟨f1, hf1, hBC⟩ := h2
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hF1
  have hEq : f1 = f0 := by
    rw [hg, Finset.mem_singleton] at hf0 hf1; exact hf1.trans hf0.symm
  rw [hEq] at hBC
  exact ⟨f0, hf0, dir_of_two_verts' f0 hAB (dirE_props hBC).2.1 hac hbc⟩

private lemma ddd_bowtie_of_f2 {D : C30} (hF2 : (dddFaces D).card = 2)
    {a b c x y : Fin D.m}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y)
    (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (h1 : ∃ f ∈ dddFaces D, (a, b) ∈ dirE f) (h2 : ∃ f ∈ dddFaces D, (b, c) ∈ dirE f)
    (h3 : ∃ f ∈ dddFaces D, (c, a) ∈ dirE f) (h4 : ∃ f ∈ dddFaces D, (a, x) ∈ dirE f)
    (h5 : ∃ f ∈ dddFaces D, (x, y) ∈ dirE f) (h6 : ∃ f ∈ dddFaces D, (y, a) ∈ dirE f) :
    ∃ f0 ∈ dddFaces D, ∃ f1 ∈ dddFaces D, f0 ≠ f1 ∧
      dirE f0 = {(a, b), (b, c), (c, a)} ∧ dirE f1 = {(a, x), (x, y), (y, a)} := by
  obtain ⟨f0, hf0, hAB⟩ := h1; obtain ⟨f1, hf1, hAX⟩ := h4
  have hNot4 (f : D.Face) (u1 u2 u3 u4 : Fin D.m)
      (n12 : u1 ≠ u2) (n13 : u1 ≠ u3) (n14 : u1 ≠ u4)
      (n23 : u2 ≠ u3) (n24 : u2 ≠ u4) (n34 : u3 ≠ u4)
      (m1 : u1 ∈ f.val) (m2 : u2 ∈ f.val) (m3 : u3 ∈ f.val) (m4 : u4 ∈ f.val) : False := by
    have h4C : ({u1, u2, u3, u4} : Finset (Fin D.m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
          Finset.card_insert_of_notMem (by simp [n23, n24]),
          Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
    have hLe := Finset.card_le_card (show ({u1, u2, u3, u4} : Finset _) ⊆ f.val from fun z hz => by
      simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
    rw [h4C, f.card] at hLe; omega
  have hNe01 : f0 ≠ f1 := fun he => by
    subst he
    have ha := (dirE_props hAB).1
    have hb := (dirE_props hAB).2.1
    have hx := (dirE_props hAX).2.1
    have hV : f0.val = {a, b, x} := (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hab, hax]), Finset.card_pair hbx, f0.card])).symm
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (show ((dddFaces D).erase f0).card = 1 by
      rw [Finset.card_erase_of_mem hf0, hF2])
    have hInG (f : D.Face) (hf : f ∈ dddFaces D) (hn : f ≠ f0) : f = g := by
      have := Finset.mem_erase.mpr ⟨hn, hf⟩; rw [hg, Finset.mem_singleton] at this; exact this
    have hMemG {u v : Fin D.m} (hU : u ∉ ({a, b, x} : Finset _))
        (hE : ∃ f ∈ dddFaces D, (u, v) ∈ dirE f) : u ∈ g.val ∧ v ∈ g.val := by
      obtain ⟨f, hf, hEf⟩ := hE
      have ⟨hu, hv, _⟩ := dirE_props hEf
      by_cases fe : f = f0
      · subst fe; rw [hV] at hu; exact absurd hu hU
      · rw [← hInG f hf fe]; exact ⟨hu, hv⟩
    have hcG := hMemG (by simp [hac.symm, hbc.symm, hcx]) h3
    have hyG := hMemG (by simp [hay.symm, hby.symm, hxy.symm]) h6
    have hbG : b ∈ g.val := by
      obtain ⟨f, hf, hEf⟩ := h2
      have ⟨hbF, hcF, _⟩ := dirE_props hEf
      by_cases fe : f = f0
      · subst fe; rw [hV] at hcF; simp [hac.symm, hbc.symm, hcx] at hcF
      · rw [← hInG f hf fe]; exact hbF
    have hxG : x ∈ g.val := by
      obtain ⟨f, hf, hEf⟩ := h5
      have ⟨hxF, hyF, _⟩ := dirE_props hEf
      by_cases fe : f = f0
      · subst fe; rw [hV] at hyF; simp [hay.symm, hby.symm, hxy.symm] at hyF
      · rw [← hInG f hf fe]; exact hxF
    exact hNot4 g b c x y hbc hbx hby hcx hcy hxy hbG hcG.1 hxG hyG.1
  have hPair (f : D.Face) (hf : f ∈ dddFaces D) : f = f0 ∨ f = f1 := by
    have hEq : dddFaces D = {f0, f1} := (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hNe01, hF2])).symm
    rw [hEq] at hf; simpa using hf
  have hBC0 : c ∈ f0.val := by
    obtain ⟨f, hf, hEf⟩ := h2
    rcases hPair f hf with hfE | hfE <;> rw [hfE] at hEf
    · exact (dirE_props hEf).2.1
    · exfalso
      have ha1 := (dirE_props hAX).1
      have hx1 := (dirE_props hAX).2.1
      have hb1 := (dirE_props hEf).1
      have hc1 := (dirE_props hEf).2.1
      exact hNot4 f1 a b c x hab hac hax hbc hbx hcx ha1 hb1 hc1 hx1
  have hXY1 : y ∈ f1.val := by
    obtain ⟨f, hf, hEf⟩ := h5
    rcases hPair f hf with hfE | hfE <;> rw [hfE] at hEf
    · exfalso
      have ha0 := (dirE_props hAB).1
      have hb0 := (dirE_props hAB).2.1
      have hx0 := (dirE_props hEf).1
      have hy0 := (dirE_props hEf).2.1
      exact hNot4 f0 a b x y hab hax hay hbx hby hxy ha0 hb0 hx0 hy0
    · exact (dirE_props hEf).2.1
  exact ⟨f0, hf0, f1, hf1, hNe01,
    dir_of_two_verts' f0 hAB hBC0 hac.symm hbc.symm,
    dir_of_two_verts' f1 hAX hXY1 hay.symm hxy.symm⟩

private lemma five_cycle_ddd_split {D : C30} (hF3 : (dddFaces D).card = 3)
    (z : Fin 5 → Fin D.m) (hzInj : Function.Injective z)
    (hSubZ : ∀ v ∈ DeepSites D, v ∈ Finset.univ.image z)
    (hNoDds : ∀ f ∈ ddsFaces D, ∀ i j : Fin 5, (z i, z j) ∈ dirE f → i = finRotate 5 j)
    (hE : ∀ i : Fin 5, ∃ f ∈ dddFaces D, (z i, z (finRotate 5 i)) ∈ dirE f) :
    ∃ (ap : Fin 5) (f0 f1 f2 : D.Face),
      f0 ∈ dddFaces D ∧ f1 ∈ dddFaces D ∧ f2 ∈ dddFaces D ∧
      f0 ≠ f1 ∧ f0 ≠ f2 ∧ f1 ≠ f2 ∧
      dirE f0 = {(z ap, z (ap + 1)), (z (ap + 1), z (ap + 2)), (z (ap + 2), z ap)} ∧
      dirE f1 = {(z ap, z (ap + 2)), (z (ap + 2), z (ap + 3)), (z (ap + 3), z ap)} ∧
      dirE f2 = {(z ap, z (ap + 3)), (z (ap + 3), z (ap + 4)), (z (ap + 4), z ap)} := by
  have hImgD : ∀ f ∈ dddFaces D, f.val ⊆ Finset.univ.image z := fun f hf v hv =>
    hSubZ v ((mem_dddFaces_iff D f).mp hf hv)
  obtain ⟨f0, hf0, h01⟩ := hE 0
  have h01' : (z 0, z 1) ∈ dirE f0 := by
    rwa [show finRotate 5 0 = 1 by decide] at h01
  have hV0 : ∃ x : Fin 5, x ≠ 0 ∧ x ≠ 1 ∧ z x ∈ f0.val := by
    have hE2 : (f0.val \ {z 0, z 1}).card = 1 := by
      have hSub : ({z 0, z 1} : Finset _) ⊆ f0.val := fun v hv => by
        simp at hv; rcases hv with rfl | rfl
        · exact (dirE_props h01').1
        · exact (dirE_props h01').2.1
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, f0.card,
          Finset.card_pair (fun h => by exact absurd (hzInj h) (by decide))]
    obtain ⟨v, hvE⟩ := Finset.card_eq_one.mp hE2
    have hvM : v ∈ f0.val \ {z 0, z 1} := by rw [hvE]; simp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hImgD f0 hf0 (Finset.mem_sdiff.mp hvM).1)
    have hN := (Finset.mem_sdiff.mp hvM).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hN
    exact ⟨x, fun h => hN.1 (congrArg z h), fun h => hN.2 (congrArg z h), (Finset.mem_sdiff.mp hvM).1⟩
  obtain ⟨x, hx0, hx1, hzx⟩ := hV0
  have hS2 : ((dddFaces D).erase f0).card = 2 := by rw [Finset.card_erase_of_mem hf0, hF3]
  have hNeZ (i j : Fin 5) (h : i ≠ j) : z i ≠ z j := fun e => h (hzInj e)
  have hOpp {i j : Fin 5} (ha : (z j, z i) ∈ dirE f0) (hNotRot : i ≠ finRotate 5 j) :
      ∃ f ∈ (dddFaces D).erase f0, (z i, z j) ∈ dirE f := by
    have ⟨_, _, hbF, haF, hne, _⟩ := directed_edge_owners D.normalizedCover f0 ha
    have haD : z i ∈ DeepSites D := (mem_dddFaces_iff D f0).mp hf0 haF
    have hbD : z j ∈ DeepSites D := (mem_dddFaces_iff D f0).mp hf0 hbF
    obtain ⟨f, hfn, ha2, hb2⟩ := interior_edge_second_face_of_mem D
      (DeepSites_subset_interior D haD) f0 haF hbF hne.symm
    have hDir := ((directed_or_swap_iff _ (positiveTriangle f)
      (positiveTriangle_valid D.normalizedCover f) (z i) (z j)).mpr
      ⟨hne.symm, (positiveTriangle_vertices f) ▸ ha2, (positiveTriangle_vertices f) ▸ hb2⟩).resolve_right
      fun hRev => hfn (directed_edge_unique D.normalizedCover _ _ _ hRev ha)
    have hfD : f ∈ dddFaces D := by
      have hge2 : 2 ≤ (f.val ∩ DeepSites D).card := by
        have hSub : ({z i, z j} : Finset _) ⊆ f.val ∩ DeepSites D := fun v hv => by
          simp at hv; rcases hv with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
        simpa [Finset.card_pair hne.symm] using Finset.card_le_card hSub
      by_cases h3 : (f.val ∩ DeepSites D).card = 3
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      · exfalso
        have hle3 : (f.val ∩ DeepSites D).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans f.card.le
        have hDds : f ∈ ddsFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        exact hNotRot (hNoDds f hDds i j hDir)
    exact ⟨f, Finset.mem_erase.mpr ⟨hfn, hfD⟩, hDir⟩
  fin_cases x
  · exact absurd rfl hx0
  · exact absurd rfl hx1
  · have hD0 := dir_of_two_verts' f0 h01' hzx (hNeZ 2 0 (by decide)) (hNeZ 2 1 (by decide))
    have hV0e := face_val_of_dir' hD0
    have hNot0 {i : Fin 5} (hi : i = 3 ∨ i = 4) : z i ∉ f0.val := by
      rw [hV0e]; rcases hi with rfl | rfl <;> simp [hNeZ]
    have hEdgeIn {i : Fin 5} (hi : i = 2 ∨ i = 3 ∨ i = 4) :
        ∃ f ∈ (dddFaces D).erase f0, (z i, z (finRotate 5 i)) ∈ dirE f := by
      obtain ⟨f, hf, hEf⟩ := hE i
      refine ⟨f, Finset.mem_erase.mpr ⟨fun he => ?_, hf⟩, hEf⟩
      rw [he] at hEf; rcases hi with rfl | rfl | rfl
      · exact hNot0 (Or.inl rfl) (dirE_props hEf).2.1
      · exact hNot0 (Or.inl rfl) (dirE_props hEf).1
      · exact hNot0 (Or.inr rfl) (dirE_props hEf).1
    rcases four_cycle_ddd_split hS2 (hNeZ 0 2 (by decide)) (hNeZ 0 3 (by decide)) (hNeZ 0 4 (by decide))
        (hNeZ 2 3 (by decide)) (hNeZ 2 4 (by decide)) (hNeZ 3 4 (by decide))
        (hOpp (i := 0) (j := 2) (by dsimp only [dirE]; rw [hD0]; simp) (by decide)) (by simpa [show finRotate 5 2 = 3 by decide] using hEdgeIn (Or.inl rfl))
        (by simpa [show finRotate 5 3 = 4 by decide] using hEdgeIn (Or.inr (Or.inl rfl)))
        (by simpa [show finRotate 5 4 = 0 by decide] using hEdgeIn (Or.inr (Or.inr rfl))) with
      ⟨f1, hf1, f2, hf2, h12, hD1, hD2⟩ | ⟨f1, hf1, f2, hf2, h12, hD1, hD2⟩
    · exact ⟨0, f0, f1, f2, hf0, (Finset.mem_erase.mp hf1).2, (Finset.mem_erase.mp hf2).2,
        (Finset.mem_erase.mp hf1).1.symm, (Finset.mem_erase.mp hf2).1.symm, h12, hD0, hD1, hD2⟩
    · exact ⟨2, f1, f2, f0, (Finset.mem_erase.mp hf1).2, (Finset.mem_erase.mp hf2).2, hf0,
        h12, (Finset.mem_erase.mp hf1).1, (Finset.mem_erase.mp hf2).1,
        by simpa using hD1, by simpa using hD2, by dsimp only [dirE]; rw [hD0]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · have hD0 := dir_of_two_verts' f0 h01' hzx (hNeZ 3 0 (by decide)) (hNeZ 3 1 (by decide))
    have hV0e := face_val_of_dir' hD0
    have hNot0 {i : Fin 5} (hi : i = 2 ∨ i = 4) : z i ∉ f0.val := by
      rw [hV0e]; rcases hi with rfl | rfl <;> simp [hNeZ]
    have hEdgeIn {i : Fin 5} (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
        ∃ f ∈ (dddFaces D).erase f0, (z i, z (finRotate 5 i)) ∈ dirE f := by
      obtain ⟨f, hf, hEf⟩ := hE i
      refine ⟨f, Finset.mem_erase.mpr ⟨fun he => ?_, hf⟩, hEf⟩
      rw [he] at hEf; rcases hi with rfl | rfl | rfl | rfl
      · exact hNot0 (Or.inl rfl) (dirE_props hEf).2.1
      · exact hNot0 (Or.inl rfl) (dirE_props hEf).1
      · exact hNot0 (Or.inr rfl) (dirE_props hEf).2.1
      · exact hNot0 (Or.inr rfl) (dirE_props hEf).1
    obtain ⟨f1, hf1, h12E⟩ := hEdgeIn (Or.inl rfl)
    obtain ⟨f2, hf2, h34E⟩ := hEdgeIn (Or.inr (Or.inr (Or.inl rfl)))
    rw [show finRotate 5 1 = 2 by decide] at h12E
    rw [show finRotate 5 3 = 4 by decide] at h34E
    have hNe12 : f1 ≠ f2 := fun he => by
      rw [he] at h12E
      have hC := Finset.card_le_card (show ({z 1, z 2, z 3, z 4} : Finset _) ⊆ f2.val from fun q hq => by
        simp at hq; rcases hq with rfl | rfl | rfl | rfl
        · exact (dirE_props h12E).1
        · exact (dirE_props h12E).2.1
        · exact (dirE_props h34E).1
        · exact (dirE_props h34E).2.1)
      have h4C : ({z 1, z 2, z 3, z 4} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hNeZ]), Finset.card_insert_of_notMem (by simp [hNeZ]),
            Finset.card_pair (hNeZ 3 4 (by decide))]
      rw [h4C, f2.card] at hC; omega
    have hPair (f : D.Face) (hf : f ∈ (dddFaces D).erase f0) : f = f1 ∨ f = f2 := by
      have hEq : (dddFaces D).erase f0 = {f1, f2} := (Finset.eq_of_subset_of_card_le (fun q hq => by
        simp at hq; rcases hq with rfl | rfl <;> assumption) (by rw [Finset.card_pair hNe12, hS2])).symm
      rw [hEq] at hf; simpa using hf
    have h3in1 : z 3 ∈ f1.val := by
      obtain ⟨f, hf, hEf⟩ := hEdgeIn (Or.inr (Or.inl rfl))
      rw [show finRotate 5 2 = 3 by decide] at hEf
      rcases hPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exact (dirE_props hEf).2.1
      · exfalso
        have h0in2 : z 0 ∈ f2.val := by
          obtain ⟨g, hg, hEg⟩ := hEdgeIn (Or.inr (Or.inr (Or.inr rfl)))
          rw [show finRotate 5 4 = 0 by decide] at hEg
          rcases hPair g hg with hgE | hgE <;> rw [hgE] at hEg
          · exfalso
            have hC2 := Finset.card_le_card (show ({z 0, z 1, z 2, z 4} : Finset _) ⊆ f1.val from fun q hq => by
              simp at hq; rcases hq with rfl | rfl | rfl | rfl
              · exact (dirE_props hEg).2.1
              · exact (dirE_props h12E).1
              · exact (dirE_props h12E).2.1
              · exact (dirE_props hEg).1)
            have h4 : ({z 0, z 1, z 2, z 4} : Finset _).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hNeZ]), Finset.card_insert_of_notMem (by simp [hNeZ]),
                  Finset.card_pair (hNeZ 2 4 (by decide))]
            rw [h4, f1.card] at hC2; omega
          · exact (dirE_props hEg).2.1
        have hC2 := Finset.card_le_card (show ({z 0, z 2, z 3, z 4} : Finset _) ⊆ f2.val from fun q hq => by
          simp at hq; rcases hq with rfl | rfl | rfl | rfl
          · exact h0in2
          · exact (dirE_props hEf).1
          · exact (dirE_props h34E).1
          · exact (dirE_props h34E).2.1)
        have h4 : ({z 0, z 2, z 3, z 4} : Finset _).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hNeZ]), Finset.card_insert_of_notMem (by simp [hNeZ]),
              Finset.card_pair (hNeZ 3 4 (by decide))]
        rw [h4, f2.card] at hC2; omega
    have h0in2 : z 0 ∈ f2.val := by
      obtain ⟨f, hf, hEf⟩ := hEdgeIn (Or.inr (Or.inr (Or.inr rfl)))
      rw [show finRotate 5 4 = 0 by decide] at hEf
      rcases hPair f hf with hfE | hfE <;> rw [hfE] at hEf
      · exfalso
        have hD1 := dir_of_two_verts' f1 h12E h3in1 (hNeZ 3 1 (by decide)) (hNeZ 3 2 (by decide))
        have hz4n : z 4 ∉ f1.val := by rw [face_val_of_dir' hD1]; simp [hNeZ]
        exact hz4n (dirE_props hEf).1
      · exact (dirE_props hEf).2.1
    exact ⟨3, f2, f0, f1, (Finset.mem_erase.mp hf2).2, hf0, (Finset.mem_erase.mp hf1).2,
      (Finset.mem_erase.mp hf2).1, hNe12.symm, (Finset.mem_erase.mp hf1).1.symm,
      by change dirE f2 = {(z 3, z 4), (z 4, z 0), (z 0, z 3)}
         dsimp only [dirE]; rw [dir_of_two_verts' f2 h34E h0in2 (hNeZ 0 3 (by decide)) (hNeZ 0 4 (by decide))],
      by change dirE f0 = {(z 3, z 0), (z 0, z 1), (z 1, z 3)}
         dsimp only [dirE]; rw [hD0]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      by change dirE f1 = {(z 3, z 1), (z 1, z 2), (z 2, z 3)}
         dsimp only [dirE]; rw [dir_of_two_verts' f1 h12E h3in1 (hNeZ 3 1 (by decide)) (hNeZ 3 2 (by decide))]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · have hD0 := dir_of_two_verts' f0 h01' hzx (hNeZ 4 0 (by decide)) (hNeZ 4 1 (by decide))
    have hV0e := face_val_of_dir' hD0
    have hNot0 {i : Fin 5} (hi : i = 2 ∨ i = 3) : z i ∉ f0.val := by
      rw [hV0e]; rcases hi with rfl | rfl <;> simp [hNeZ]
    have hEdgeIn {i : Fin 5} (hi : i = 1 ∨ i = 2 ∨ i = 3) :
        ∃ f ∈ (dddFaces D).erase f0, (z i, z (finRotate 5 i)) ∈ dirE f := by
      obtain ⟨f, hf, hEf⟩ := hE i
      refine ⟨f, Finset.mem_erase.mpr ⟨fun he => ?_, hf⟩, hEf⟩
      rw [he] at hEf; rcases hi with rfl | rfl | rfl
      · exact hNot0 (Or.inl rfl) (dirE_props hEf).2.1
      · exact hNot0 (Or.inl rfl) (dirE_props hEf).1
      · exact hNot0 (Or.inr rfl) (dirE_props hEf).1
    rcases four_cycle_ddd_split hS2 (hNeZ 1 2 (by decide)) (hNeZ 1 3 (by decide)) (hNeZ 1 4 (by decide))
        (hNeZ 2 3 (by decide)) (hNeZ 2 4 (by decide)) (hNeZ 3 4 (by decide))
        (by simpa [show finRotate 5 1 = 2 by decide] using hEdgeIn (Or.inl rfl))
        (by simpa [show finRotate 5 2 = 3 by decide] using hEdgeIn (Or.inr (Or.inl rfl)))
        (by simpa [show finRotate 5 3 = 4 by decide] using hEdgeIn (Or.inr (Or.inr rfl)))
        (hOpp (i := 4) (j := 1) (by dsimp only [dirE]; rw [hD0]; simp) (by decide)) with
      ⟨f1, hf1, f2, hf2, h12, hD1, hD2⟩ | ⟨f1, hf1, f2, hf2, h12, hD1, hD2⟩
    · exact ⟨1, f1, f2, f0, (Finset.mem_erase.mp hf1).2, (Finset.mem_erase.mp hf2).2, hf0,
        h12, (Finset.mem_erase.mp hf1).1, (Finset.mem_erase.mp hf2).1,
        by change dirE f1 = {(z 1, z 2), (z 2, z 3), (z 3, z 1)}
           exact hD1,
        by change dirE f2 = {(z 1, z 3), (z 3, z 4), (z 4, z 1)}
           exact hD2,
        by change dirE f0 = {(z 1, z 4), (z 4, z 0), (z 0, z 1)}
           dsimp only [dirE]; rw [hD0]; apply Finset.ext; intro q; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h) <;> simp [h]⟩
    · exact ⟨4, f0, f2, f1, hf0, (Finset.mem_erase.mp hf2).2, (Finset.mem_erase.mp hf1).2,
        (Finset.mem_erase.mp hf2).1.symm, (Finset.mem_erase.mp hf1).1.symm, h12.symm,
        by change dirE f0 = {(z 4, z 0), (z 0, z 1), (z 1, z 4)}
           dsimp only [dirE]; rw [hD0]; apply Finset.ext; intro q; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (h | h | h) <;> simp [h],
        by change dirE f2 = {(z 4, z 1), (z 1, z 2), (z 2, z 4)}
           rw [hD2]; exact Finset.ext fun q => by
             simp only [Finset.mem_insert, Finset.mem_singleton]
             constructor <;> rintro (rfl | rfl | rfl) <;> simp,
        by change dirE f1 = {(z 4, z 2), (z 2, z 3), (z 3, z 4)}
           rw [hD1]; exact Finset.ext fun q => by
             simp only [Finset.mem_insert, Finset.mem_singleton]
             constructor <;> rintro (rfl | rfl | rfl) <;> simp⟩

/-! ### Section 4b: `buildCoreFromComp` Spec, Gap List, `walkCore_from_ring` -/

private lemma foldl_set_range_spec {Kp : Nat} (hKpP : 0 < Kp) (pos gt v : Nat)
    (hDisj : ∀ r1 < gt, ∀ r2 < gt, (pos + r1) % Kp = (pos + r2) % Kp → r1 = r2)
    (dss : Array Nat) (hSz : dss.size = Kp) :
    let dss' := (List.range gt).foldl (fun a r => a.set! ((pos + r) % Kp) v) dss
    dss'.size = Kp ∧
    (∀ u < Kp, (∃ r < gt, (pos + r) % Kp = u) → dss'.getD u 0 = v) ∧
    (∀ u < Kp, (∀ r < gt, (pos + r) % Kp ≠ u) → dss'.getD u 0 = dss.getD u 0) := by
  have hAux : ∀ k, k ≤ gt →
      let d := (List.range k).foldl (fun a r => a.set! ((pos + r) % Kp) v) dss
      d.size = Kp ∧
      (∀ u < Kp, (∃ r < k, (pos + r) % Kp = u) → d.getD u 0 = v) ∧
      (∀ u < Kp, (∀ r < k, (pos + r) % Kp ≠ u) → d.getD u 0 = dss.getD u 0) := by
    intro k; induction k with
    | zero => intro _; exact ⟨hSz, fun _ _ ⟨_, hr, _⟩ => absurd hr (by omega), fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨hS, hHit, hMiss⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set d := (List.range m).foldl (fun a r => a.set! ((pos + r) % Kp) v) dss
      have hIdxLt : (pos + m) % Kp < Kp := Nat.mod_lt _ hKpP
      refine ⟨by simpa [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using hS,
        fun u hu ⟨r, hr, hE⟩ => ?_, fun u hu hAll => ?_⟩
      · by_cases hrm : r = m
        · subst hrm
          rw [show (d.set! ((pos + r) % Kp) v).getD u 0 =
                (d.setIfInBounds ((pos + r) % Kp) v)[u]'(by simp [hS, hu]) by
                simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, hS, hu, ↓reduceDIte]; rfl,
              hE, Array.getElem_setIfInBounds_self]
        · have hne : (pos + m) % Kp ≠ u := fun h => hrm (hDisj r (by omega) m (by omega) (hE.trans h.symm))
          rw [show (d.set! ((pos + m) % Kp) v).getD u 0 =
                (d.setIfInBounds ((pos + m) % Kp) v)[u]'(by simp [hS, hu]) by
                simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, hS, hu, ↓reduceDIte]; rfl,
              Array.getElem_setIfInBounds_ne (by simp [hS, hu]) hne]
          exact (show d[u]'(by simp [hS, hu]) = d.getD u 0 by simp only [Array.getD, hS, hu, ↓reduceDIte]; rfl).trans
            (hHit u hu ⟨r, by omega, hE⟩)
      · have hne : (pos + m) % Kp ≠ u := hAll m (Nat.lt_succ_self m)
        rw [show (d.set! ((pos + m) % Kp) v).getD u 0 =
              (d.setIfInBounds ((pos + m) % Kp) v)[u]'(by simp [hS, hu]) by
              simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, hS, hu, ↓reduceDIte]; rfl,
            Array.getElem_setIfInBounds_ne (by simp [hS, hu]) hne]
        exact (show d[u]'(by simp [hS, hu]) = d.getD u 0 by simp only [Array.getD, hS, hu, ↓reduceDIte]; rfl).trans
          (hMiss u hu (fun r hr => hAll r (by omega)))
  exact hAux gt le_rfl

private lemma foldl_buildCore_spec {Kp : Nat} (hKpP : 0 < Kp) (W g : List Nat)
    (hLen : g.length = W.length) (hSum : g.sum = Kp) :
    let res := buildCoreFromComp Kp W g
    let s := W.length
    res.1.size = Kp ∧ res.2.size = Kp ∧
    (∀ u < Kp, res.2.getD u [] =
      ((List.range s).filter fun t => (g.take t).sum % Kp == u).reverse.map fun t =>
        (W.getD ((t + 1) % s) 0, W.getD t 0)) ∧
    (∀ u < Kp, ∀ t < s, ∀ r < g.getD t 0, ((g.take t).sum + r) % Kp = u →
      res.1.getD u 0 = W.getD ((t + 1) % s) 0) := by
  set s := W.length
  let stepFn := fun (st : Array Nat × Array (List (Nat × Nat)) × Nat) (t : Nat) =>
    let u := W.getD t 0; let v := W.getD ((t + 1) % s) 0; let pos := st.2.2 % Kp
    let sdd' := st.2.1.set! pos ((v, u) :: st.2.1.getD pos [])
    let gt := g.getD t 0
    let dss' := (List.range gt).foldl (fun a r => a.set! ((pos + r) % Kp) v) st.1
    (dss', sdd', st.2.2 + gt)
  have hTakeSucc (m : Nat) (hm : m < s) : (g.take (m + 1)).sum = (g.take m).sum + g.getD m 0 := by
    have hm' : m < g.length := hLen ▸ hm
    rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some, List.sum_append,
        List.sum_singleton, getD0 hm']
  have hTakeLe (m : Nat) : (g.take m).sum ≤ g.sum := by
    have hS := congrArg List.sum (List.take_append_drop m g)
    rw [List.sum_append] at hS; omega
  have hAux : ∀ m, m ≤ s →
      let st := (List.range m).foldl stepFn (Array.replicate Kp 0, Array.replicate Kp [], 0)
      st.1.size = Kp ∧ st.2.1.size = Kp ∧ st.2.2 = (g.take m).sum ∧
      (∀ u < Kp, st.2.1.getD u [] =
        ((List.range m).filter fun t => (g.take t).sum % Kp == u).reverse.map fun t =>
          (W.getD ((t + 1) % s) 0, W.getD t 0)) ∧
      (∀ u < Kp, ∀ t < m, ∀ r < g.getD t 0, ((g.take t).sum + r) % Kp = u →
        st.1.getD u 0 = W.getD ((t + 1) % s) 0) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨by simp, by simp, by simp, fun u hu => by simp [Array.getD, hu],
        fun _ _ _ ht => absurd ht (by omega)⟩
    | succ m ih =>
      intro hm; obtain ⟨hS1, hS2, hCur, hSdd, hDss⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range m).foldl stepFn (Array.replicate Kp 0, Array.replicate Kp [], 0)
      have hNextSum : (g.take (m + 1)).sum = (g.take m).sum + g.getD m 0 := hTakeSucc m (by omega)
      have hSumLe : (g.take m).sum + g.getD m 0 ≤ Kp := by rw [← hNextSum, ← hSum]; exact hTakeLe (m + 1)
      have hD := foldl_set_range_spec hKpP (st.2.2 % Kp) (g.getD m 0) (W.getD ((m + 1) % s) 0)
        (fun r1 hr1 r2 hr2 hE => by
          rw [hCur, Nat.mod_add_mod, Nat.mod_add_mod,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hE
          exact Nat.add_left_cancel hE) st.1 hS1
      refine ⟨hD.1, by simpa [stepFn, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using hS2,
        by dsimp [stepFn]; rw [hCur, hNextSum], fun u hu => ?_, fun u hu t ht r hr hE => ?_⟩
      · dsimp only [stepFn]; rw [hCur]
        have hRangeS : List.range (m + 1) = List.range m ++ [m] := List.range_succ
        have hPosLt : (g.take m).sum % Kp < Kp := Nat.mod_lt _ hKpP
        have hFiltS : ((List.range (m + 1)).filter fun t => decide ((g.take t).sum % Kp = u)) =
            ((List.range m).filter fun t => decide ((g.take t).sum % Kp = u)) ++
            ([m].filter fun t => decide ((g.take t).sum % Kp = u)) := by
          rw [hRangeS, List.filter_append]
        have hFiltEq : ∀ xs : List Nat,
            (xs.filter fun t => (g.take t).sum % Kp == u) = (xs.filter fun t => decide ((g.take t).sum % Kp = u)) :=
          fun xs => List.filter_congr fun t _ => by
            by_cases h : (g.take t).sum % Kp = u <;> simp [h]
        have hRangeS' : List.range (m + 1) = List.range m ++ [m] := List.range_succ
        have hFiltApp : ((List.range m ++ [m]).filter fun t => (g.take t).sum % Kp == u) =
            ((List.range m).filter fun t => (g.take t).sum % Kp == u) ++
            ([m].filter fun t => (g.take t).sum % Kp == u) := List.filter_append ..
        rw [hFiltApp, hFiltEq (List.range m), hFiltEq [m]]
        rw [show (st.2.1.set! ((g.take m).sum % Kp) ((W.getD ((m + 1) % s) 0, W.getD m 0) :: st.2.1.getD ((g.take m).sum % Kp) [])).getD u [] =
              (st.2.1.setIfInBounds ((g.take m).sum % Kp) ((W.getD ((m + 1) % s) 0, W.getD m 0) :: st.2.1.getD ((g.take m).sum % Kp) []))[u]'(by simp [hS2, hu]) by
              simp only [Array.set!_eq_setIfInBounds, Array.getD, Array.size_setIfInBounds, hS2, hu, ↓reduceDIte]; rfl]
        by_cases he : (g.take m).sum % Kp = u
        · rw [he, Array.getElem_setIfInBounds_self,
              show ([m].filter fun t => decide ((g.take t).sum % Kp = u)) = [m] by simp [he],
              List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
          congr 1
          have hS := hSdd u hu
          rw [hFiltEq (List.range m)] at hS
          exact hS
        · rw [Array.getElem_setIfInBounds_ne (by simp [hS2, hu]) he,
              show ([m].filter fun t => decide ((g.take t).sum % Kp = u)) = [] by simp [he],
              List.append_nil]
          have hS := hSdd u hu
          rw [hFiltEq (List.range m)] at hS
          have hGU : st.2.1.getD u [] = st.2.1[u]'(by omega) := by
            rw [Array.getD, dite_eq_left (show u < st.2.1.size by omega)]; rfl
          exact hGU.symm.trans hS
      · dsimp only [stepFn]
        by_cases htm : t = m
        · subst htm
          exact hD.2.1 u hu ⟨r, hr, by rw [hCur, Nat.mod_add_mod]; exact hE⟩
        · have hMiss : ∀ r' < g.getD m 0, (st.2.2 % Kp + r') % Kp ≠ u := fun r' hr' hEq => by
            rw [hCur, Nat.mod_add_mod] at hEq
            have hTLe : (g.take t).sum + r < (g.take m).sum := by
              have h1 : (g.take (t + 1)).sum ≤ (g.take m).sum := by
                have hDrop : g.take m = g.take (t + 1) ++ (g.drop (t + 1)).take (m - (t + 1)) := by
                  rw [← List.take_append_drop (t + 1) (g.take m), List.take_take,
                      Nat.min_eq_left (by omega : t + 1 ≤ m), List.drop_take]
                rw [hDrop, List.sum_append]; omega
              rw [hTakeSucc t (by omega)] at h1; omega
            rw [Nat.mod_eq_of_lt (by omega)] at hE
            rw [Nat.mod_eq_of_lt (by omega)] at hEq; omega
          exact (hD.2.2 u hu hMiss).trans (hDss u hu t (by omega) r hr hE)
  obtain ⟨h1, h2, _, h4, h5⟩ := hAux s le_rfl
  exact ⟨h1, h2, h4, h5⟩

private lemma dssV_vL_eq_vR' {D : C30} {C : SimpleCycle (deepRingEdges D)}
    {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    (i : Fin C.length) (h0 : (st i).ddsF.length = 0) : (st i).vL = (st i).vR :=
  ddsV_vL_eq_vR_of_zero (st i) h0

private lemma walkCtx_stepMatch_all {D : C30} {dr : RingD D} {d s : Nat} (hsP : 0 < s)
    (stp : List (CycleDDSStep D dr.C dr.st 0)) (hStpLen : stp.length = s)
    (hStepNext : ∀ t (ht : t < stp.length),
      (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(Nat.mod_lt _ (by omega))).u)
    (eD : List (Fin D.m)) (heD_nd : eD.Nodup) (heD_len : eD.length = d)
    (heD_mem : ∀ z, z ∈ eD ↔ z ∈ DeepSites D)
    (dflt : Fin D.m)
    (W0 : List Nat) (hW0Len : W0.length = s)
    (hW0At : ∀ t (ht : t < s), W0.getD t 0 = eD.idxOf (stp[t]'(by omega)).u)
    (hU_mem : ∀ t (ht : t < stp.length), (stp[t]'ht).u ∈ DeepSites D)
    (sh : Nat) (mp T : List Nat) (hSh : sh < s) (hNd : mp.Nodup) (hLn : mp.length = d)
    (hLt : ∀ x ∈ mp, x < d) (hRel : (W0.drop sh ++ W0.take sh).map mp.idxOf = T) :
    let zOf v := eD.getD (mp.getD v 0) dflt
    let step k := stp[(sh + k) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)
    T.length = s ∧ (∀ k < s, T.getD k 0 < d) ∧
    (∀ k < s, (step k).u = zOf (T.getD k 0)) ∧
    (∀ k < s, (step k).v = zOf (T.getD ((k + 1) % s) 0)) ∧
    (∀ v < d, zOf v ∈ DeepSites D) ∧
    Function.Injective (fun v : Fin d => zOf v.val) ∧
    (∀ z ∈ DeepSites D, ∃ v < d, zOf v = z) := by
  intro zOf step
  have hMpSurj : ∀ x < d, x ∈ mp := fun x hx => by
    have hInj : Function.Injective (fun j : Fin mp.length =>
        (⟨mp[j], hLt _ (List.getElem_mem j.isLt)⟩ : Fin d)) :=
      fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hNd).mp (congrArg Fin.val h))
    obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj, by simp [hLn]⟩).2 ⟨x, hx⟩
    have hEj : mp[j] = x := congrArg Fin.val hj
    exact hEj ▸ List.getElem_mem j.isLt
  have hZMem (v : Nat) (hv : v < d) : zOf v ∈ DeepSites D := by
    have h1 : mp.getD v 0 < eD.length := by
      rw [heD_len, getD0 (hLn ▸ hv)]; exact hLt _ (List.getElem_mem _)
    exact (heD_mem _).mp (by dsimp [zOf]; rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1)
  have hZInj : Function.Injective (fun v : Fin d => zOf v.val) := fun i j hEq => by
    have h1 : mp.getD i.val 0 < eD.length := by rw [heD_len, getD0 (hLn ▸ i.isLt)]; exact hLt _ (List.getElem_mem _)
    have h2 : mp.getD j.val 0 < eD.length := by rw [heD_len, getD0 (hLn ▸ j.isLt)]; exact hLt _ (List.getElem_mem _)
    dsimp [zOf] at hEq
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hEq
    have hE := (List.Nodup.getElem_inj_iff heD_nd).mp hEq
    rw [getD0 (hLn ▸ i.isLt), getD0 (hLn ▸ j.isLt)] at hE
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNd).mp hE)
  have hZSurj (z : Fin D.m) (hz : z ∈ DeepSites D) : ∃ v < d, zOf v = z := by
    have h1 : eD.idxOf z < eD.length := List.idxOf_lt_length_of_mem ((heD_mem z).mpr hz)
    have h2 : mp.idxOf (eD.idxOf z) < mp.length :=
      List.idxOf_lt_length_of_mem (hMpSurj _ (heD_len ▸ h1))
    refine ⟨mp.idxOf (eD.idxOf z), hLn ▸ h2, ?_⟩
    dsimp [zOf]; rw [getD0 h2, List.getElem_idxOf h2, List.getD_eq_getElem _ _ h1, List.getElem_idxOf h1]
  have hRotLen : (W0.drop sh ++ W0.take sh).length = s := by simp [hW0Len]; omega
  have hRotAt (k : Nat) (hk : k < s) :
      (W0.drop sh ++ W0.take sh).getD k 0 = W0.getD ((sh + k) % s) 0 := by
    rw [getD0 (by rw [hRotLen]; exact hk)]
    by_cases h1 : k < (W0.drop sh).length
    · have h1' : k < s - sh := by rw [List.length_drop, hW0Len] at h1; omega
      rw [List.getElem_append_left h1, List.getElem_drop, getD0 (by rw [hW0Len]; exact Nat.mod_lt _ hsP)]
      congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
    · have h1' : s - sh ≤ k := by rw [List.length_drop, hW0Len] at h1; omega
      rw [List.getElem_append_right (by rw [List.length_drop, hW0Len]; omega), List.getElem_take,
          getD0 (by rw [hW0Len]; exact Nat.mod_lt _ hsP)]
      congr 1; simp only [List.length_drop, hW0Len]
      rw [show sh + k = (k - (s - sh)) + s by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hTL : T.length = s := by rw [← hRel, List.length_map, hRotLen]
  have hTAt (k : Nat) (hk : k < s) :
      T.getD k 0 = mp.idxOf (W0.getD ((sh + k) % s) 0) := by
    rw [getD0 (hTL ▸ hk)]
    have hG : T[k]'(hTL ▸ hk) = ((W0.drop sh ++ W0.take sh).map mp.idxOf)[k]'(by rw [List.length_map, hRotLen]; exact hk) := by
      have : ∀ (l1 l2 : List Nat) (_ : l1 = l2) (a : Nat) (ha1 : a < l1.length) (ha2 : a < l2.length),
          l1[a]'ha1 = l2[a]'ha2 := by rintro _ _ rfl _ _ _; rfl
      exact this _ _ hRel.symm k _ _
    rw [hG, List.getElem_map, ← getD0 (hRotLen ▸ hk), hRotAt k hk]
  have hTLt (k : Nat) (hk : k < s) : T.getD k 0 < d := by
    rw [hTAt k hk, hW0At _ (Nat.mod_lt _ hsP)]
    exact hLn ▸ List.idxOf_lt_length_of_mem (hMpSurj _ (heD_len ▸
      List.idxOf_lt_length_of_mem ((heD_mem _).mpr (hU_mem _ _))))
  have hUAt (k : Nat) (hk : k < s) : (step k).u = zOf (T.getD k 0) := by
    rw [hTAt k hk, hW0At _ (Nat.mod_lt _ hsP)]
    have h1 : eD.idxOf (step k).u < eD.length :=
      List.idxOf_lt_length_of_mem ((heD_mem _).mpr (hU_mem _ _))
    have h2 : mp.idxOf (eD.idxOf (step k).u) < mp.length :=
      List.idxOf_lt_length_of_mem (hMpSurj _ (heD_len ▸ h1))
    dsimp [zOf]; rw [getD0 h2, List.getElem_idxOf h2, List.getD_eq_getElem _ _ h1, List.getElem_idxOf h1]
  have hVAt (k : Nat) (hk : k < s) : (step k).v = zOf (T.getD ((k + 1) % s) 0) := by
    have hN := hStepNext ((sh + k) % s) (by rw [hStpLen]; exact Nat.mod_lt _ hsP)
    have hM : ((sh + k) % s + 1) % stp.length = (sh + (k + 1) % s) % s := by
      rw [hStpLen, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    exact hN.trans ((congrArg CycleDDSStep.u (by dsimp [step]; congr 1)).trans (hUAt _ (Nat.mod_lt _ hsP)))
  exact ⟨hTL, hTLt, hUAt, hVAt, hZMem, hZInj, hZSurj⟩

private lemma cyclic_gap_shape {s Kp : Nat} (hsP : 0 < s) (hKP : 0 < Kp) (sh : Nat) (hSh : sh < s)
    (offFn : Nat → Nat) (hOffLt : ∀ k < s, offFn k < Kp)
    (hMono : ∀ a b, a < b → b < s → offFn a ≤ offFn b)
    (h0LtLast : offFn 0 < offFn (s - 1)) :
    let p0 := offFn sh
    let sOff k := (offFn ((sh + k) % s) + Kp - p0) % Kp
    let g := (List.range s).map fun k =>
      if sOff ((k + 1) % s) == sOff k then 0
      else if sOff k < sOff ((k + 1) % s) then sOff ((k + 1) % s) - sOff k
      else Kp - sOff k
    ∃ tL < s,
      sOff 0 = 0 ∧ (∀ k < s, sOff k < Kp) ∧
      (∀ k < tL, sOff k ≤ sOff (k + 1)) ∧
      0 < sOff tL ∧ (∀ k, tL < k → k < s → sOff k = 0) ∧
      g.length = s ∧ g.sum = Kp ∧
      (∀ k < s, (g.take k).sum % Kp = sOff k) ∧
      (∀ k < s, 0 < g.getD k 0 ↔ (k = tL ∨ sOff k < sOff ((k + 1) % s))) ∧
      (∀ k < s, ∀ j, 0 < j → j < g.getD k 0 → ∀ m < s, sOff m ≠ (sOff k + j) % Kp) := by
  intro p0 sOff g
  have hSOffLt (k : Nat) : sOff k < Kp := Nat.mod_lt _ hKP
  have hp0Lt : p0 < Kp := hOffLt sh hSh
  have hSOff0 : sOff 0 = 0 := by
    dsimp [sOff]; rw [Nat.mod_eq_of_lt hSh, show p0 + Kp - p0 = Kp by omega, Nat.mod_self]
  have hVal (k : Nat) (hk : k < s) :
      sOff k = if p0 ≤ offFn ((sh + k) % s) then offFn ((sh + k) % s) - p0
               else offFn ((sh + k) % s) + Kp - p0 := by
    dsimp [sOff]; split_ifs with h
    · have hLt : offFn ((sh + k) % s) < Kp := hOffLt _ (Nat.mod_lt _ hsP)
      rw [show offFn ((sh + k) % s) + Kp - p0 = (offFn ((sh + k) % s) - p0) + Kp by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hLt : offFn ((sh + k) % s) < Kp := hOffLt _ (Nat.mod_lt _ hsP)
      exact Nat.mod_eq_of_lt (by omega)
  have hNon0Ex : ∃ k, k < s ∧ 0 < sOff k := by
    by_cases h1 : offFn sh < offFn (s - 1)
    · refine ⟨s - 1 - sh, by omega, ?_⟩
      have hM : (sh + (s - 1 - sh)) % s = s - 1 := by
        rw [show sh + (s - 1 - sh) = s - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hVal _ (by omega), hM, ite_eq_left h1.le]; omega
    · have hShPos : 0 < sh := by
        by_contra hz; have h0 : sh = 0 := by omega
        subst h0; exact h1 h0LtLast
      refine ⟨s - sh, by omega, ?_⟩
      have hM : (sh + (s - sh)) % s = 0 := by
        rw [show sh + (s - sh) = s by omega, Nat.mod_self]
      have h0L : offFn 0 < p0 := by
        have hGe : offFn sh ≤ offFn (s - 1) := by
          by_cases ce : sh = s - 1; · rw [ce]
          · exact hMono sh (s - 1) (by omega) (by omega)
        omega
      rw [hVal (s - sh) (by omega), hM, ite_eq_right (by omega)]; omega
  have hEx : ∃ k, k < s ∧ 0 < sOff k ∧ (∀ j, k < j → j < s → sOff j = 0) := by
    let P : Finset (Fin s) := Finset.univ.filter fun k => 0 < sOff k.val
    have hNE : P.Nonempty := let ⟨k, hk, h⟩ := hNon0Ex; ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    let tL := P.max' hNE
    exact ⟨tL.val, tL.isLt, (Finset.mem_filter.mp (Finset.max'_mem P hNE)).2, fun j h1 h2 => by
      by_contra hnz
      exact Nat.not_le_of_gt h1 (Fin.le_def.mp (Finset.le_max' P ⟨j, h2⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz⟩)))⟩
  obtain ⟨tL, htL, hPosL, hZeroAfter⟩ := hEx
  have hM : ∀ k < tL, sOff k ≤ sOff (k + 1) := by
    intro k hk; by_contra hGt; push Not at hGt
    have hK1 : k + 1 < s := by omega
    have hS1 := hVal k (by omega); have hS2 := hVal (k + 1) hK1
    by_cases w1 : sh + k < s
    · by_cases w2 : sh + (k + 1) < s
      · rw [Nat.mod_eq_of_lt w1] at hS1; rw [Nat.mod_eq_of_lt w2] at hS2
        have hm2 := hMono (sh + k) (sh + (k + 1)) (by omega) w2
        have hGe1 : p0 ≤ offFn (sh + k) := by
          by_cases hz : k = 0; · subst hz; exact le_rfl
          · exact hMono sh (sh + k) (by omega) w1
        have hGe2 : p0 ≤ offFn (sh + (k + 1)) := hGe1.trans hm2
        rw [hS1, hS2, ite_eq_left hGe1, ite_eq_left hGe2] at hGt; omega
      · have hM2 : (sh + (k + 1)) % s = 0 := by rw [show sh + (k + 1) = s by omega, Nat.mod_self]
        rw [Nat.mod_eq_of_lt w1] at hS1; rw [hM2] at hS2
        have hGe : p0 ≤ offFn (sh + k) := by
          by_cases hz : k = 0; · subst hz; exact le_rfl
          · exact hMono sh (sh + k) (by omega) w1
        have h0L : offFn 0 ≤ p0 := by
          by_cases hs0 : sh = 0; · subst hs0; exact le_rfl
          · exact hMono 0 sh (by omega) hSh
        by_cases h0E : offFn 0 = p0
        · have hT : (sh + tL) % s = tL - (k + 1) := by
            rw [show sh + tL = (tL - (k + 1)) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hLeT : offFn (tL - (k + 1)) ≤ p0 := by
            by_cases ce : tL - (k + 1) = sh; · rw [ce]
            · exact hMono (tL - (k + 1)) sh (by omega) hSh
          have hGeT : p0 ≤ offFn (tL - (k + 1)) := by
            by_cases ce : tL - (k + 1) = 0; · rw [ce, h0E]
            · exact h0E ▸ hMono 0 (tL - (k + 1)) (by omega) (by omega)
          have hSOffT := hVal tL htL; rw [hT, ite_eq_left hGeT] at hSOffT; omega
        · rw [hS1, hS2, ite_eq_left hGe, ite_eq_right (by omega)] at hGt
          have := hOffLt (sh + k) w1; omega
    · have hM1 : (sh + k) % s = sh + k - s := by
        have hEq : sh + k = (sh + k - s) + s := by omega
        calc (sh + k) % s = ((sh + k - s) + s) % s := congrArg (· % s) hEq
          _ = (sh + k - s) % s := Nat.add_mod_right _ _
          _ = sh + k - s := Nat.mod_eq_of_lt (by omega)
      have hM2 : (sh + (k + 1)) % s = sh + k - s + 1 := by
        have hEq : sh + (k + 1) = (sh + k - s + 1) + s := by omega
        calc (sh + (k + 1)) % s = ((sh + k - s + 1) + s) % s := congrArg (· % s) hEq
          _ = (sh + k - s + 1) % s := Nat.add_mod_right _ _
          _ = sh + k - s + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hM1] at hS1; rw [hM2] at hS2
      have h12 := hMono (sh + k - s) (sh + k - s + 1) (by omega) (by omega)
      have h1s := hMono (sh + k - s) sh (by omega) hSh
      have h2s := hMono (sh + k - s + 1) sh (by omega) hSh
      split_ifs at hS1 hS2
      · omega
      · omega
      · have hT : (sh + tL) % s = sh + tL - s := by
          have hEq : sh + tL = (sh + tL - s) + s := by omega
          calc (sh + tL) % s = ((sh + tL - s) + s) % s := congrArg (· % s) hEq
            _ = (sh + tL - s) % s := Nat.add_mod_right _ _
            _ = sh + tL - s := Nat.mod_eq_of_lt (by omega)
        have hGeT : p0 ≤ offFn (sh + tL - s) := by
          by_cases ce : sh + k - s + 1 = sh + tL - s; · rwa [← ce]
          · exact le_trans (by assumption) (hMono (sh + k - s + 1) (sh + tL - s) (by omega) (by omega))
        have hLeT := hMono (sh + tL - s) sh (by omega) hSh
        have hSOffT := hVal tL htL; rw [hT, ite_eq_left hGeT] at hSOffT; omega
      · omega
  have hGAt (k : Nat) (hk : k < s) :
      g.getD k 0 = if k < tL then sOff (k + 1) - sOff k
                   else if k = tL then Kp - sOff tL else 0 := by
    rw [getD0 (by simp [g, hk])]; simp only [g, List.getElem_map, List.getElem_range]
    by_cases c1 : k < tL
    · rw [ite_eq_left c1, Nat.mod_eq_of_lt (by omega : k + 1 < s)]
      have hm := hM k c1
      by_cases ce : sOff (k + 1) = sOff k
      · simp [ce]
      · simp [ce, show sOff k < sOff (k + 1) by omega]
    · by_cases c2 : k = tL
      · rw [c2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        have hN0 : sOff ((tL + 1) % s) = 0 := by
          by_cases h1 : tL + 1 < s
          · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter (tL + 1) (by omega) h1
          · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
        rw [hN0]; simp [show ¬(0 = sOff tL) by omega, show ¬(sOff tL < 0) by omega]
      · rw [ite_eq_right c1, ite_eq_right c2]
        have hK0 : sOff k = 0 := hZeroAfter k (by omega) hk
        have hN0 : sOff ((k + 1) % s) = 0 := by
          by_cases h1 : k + 1 < s
          · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter (k + 1) (by omega) h1
          · rw [show k + 1 = s by omega, Nat.mod_self]; exact hSOff0
        simp [hK0, hN0]
  have hTake (k : Nat) (hk : k ≤ s) :
      (g.take k).sum = if k ≤ tL then sOff k else Kp := by
    induction k with
    | zero => simp [hSOff0]
    | succ m ih =>
      have hm : m < s := by omega
      have hStep : (g.take (m + 1)).sum = (g.take m).sum + g.getD m 0 := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [g, hm]),
            Option.toList_some, List.sum_append, List.sum_singleton, getD0 (by simp [g, hm])]
      rw [hStep, ih (by omega), hGAt m hm]
      by_cases c1 : m < tL
      · rw [ite_eq_left (by omega), ite_eq_left c1, ite_eq_left (by omega)]; have := hM m c1; omega
      · by_cases c2 : m = tL
        · rw [c2, ite_eq_left le_rfl, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_right (by omega)]
          have := hSOffLt tL; omega
        · rw [ite_eq_right (by omega), ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega)]; omega
  have hMon : ∀ a b, a ≤ b → b ≤ tL → sOff a ≤ sOff b := by
    intro a b hab hbt; induction b with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ r ihr =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ihr (by omega) (by omega)).trans (hM r (by omega))
  have hSum : g.sum = Kp := by
    have h := hTake s le_rfl; rw [List.take_of_length_le (by simp [g]), ite_eq_right (by omega)] at h; exact h
  refine ⟨tL, htL, hSOff0, fun k _ => hSOffLt k, hM, hPosL, hZeroAfter, by simp [g], hSum, fun k hk => ?_,
    fun k hk => ?_, fun k hk j hj1 hj2 m hm hEq => ?_⟩
  · rw [hTake k hk.le]; split_ifs with c
    · exact Nat.mod_eq_of_lt (hSOffLt k)
    · rw [Nat.mod_self, hZeroAfter k (by omega) hk]
  · rw [hGAt k hk]
    by_cases c1 : k < tL
    · rw [ite_eq_left c1, Nat.mod_eq_of_lt (by omega : k + 1 < s)]
      have := hM k c1; exact ⟨fun h => Or.inr (by omega), fun h => by rcases h with rfl | h <;> omega⟩
    · by_cases c2 : k = tL
      · rw [c2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        have := hSOffLt tL; exact ⟨fun _ => Or.inl rfl, fun _ => by omega⟩
      · rw [ite_eq_right c1, ite_eq_right c2]
        have hN0 : sOff ((k + 1) % s) = 0 := by
          by_cases h1 : k + 1 < s
          · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter (k + 1) (by omega) h1
          · rw [show k + 1 = s by omega, Nat.mod_self]; exact hSOff0
        rw [hN0, hZeroAfter k (by omega) hk]; omega
  · rw [hGAt k hk] at hj2
    by_cases c1 : k < tL
    · rw [ite_eq_left c1] at hj2
      have hLtKp : sOff k + j < Kp := lt_of_lt_of_le (by omega : sOff k + j < sOff (k + 1)) (hSOffLt (k + 1)).le
      rw [Nat.mod_eq_of_lt hLtKp] at hEq
      by_cases cm : m ≤ tL
      · by_cases hmk : m ≤ k
        · have := hMon m k hmk (by omega); omega
        · have := hMon (k + 1) m (by omega) cm; omega
      · rw [hZeroAfter m (by omega) hm] at hEq; omega
    · by_cases c2 : k = tL
      · rw [c2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl] at hj2
        rw [c2] at hEq
        rw [Nat.mod_eq_of_lt (by omega : sOff tL + j < Kp)] at hEq
        by_cases cm : m ≤ tL
        · have := hMon m tL cm le_rfl; omega
        · rw [hZeroAfter m (by omega) hm] at hEq; omega
      · rw [ite_eq_right c1, ite_eq_right c2] at hj2; omega

private lemma second_face_deep' {D : C30} (fc : D.Face) {u v : Fin D.m}
    (huD : u ∈ DeepSites D) (hvD : v ∈ DeepSites D) (huv : u ≠ v) (huf : u ∈ fc.val) (hvf : v ∈ fc.val) :
    ∃ fc2 : D.Face, fc2 ≠ fc ∧ u ∈ fc2.val ∧ v ∈ fc2.val ∧ (fc2 ∈ ddsFaces D ∨ fc2 ∈ dddFaces D) := by
  obtain ⟨fc2, hne, hu2, hv2⟩ := interior_edge_second_face_of_mem D
    (DeepSites_subset_interior D huD) fc huf hvf huv
  have hG2 : 2 ≤ (fc2.val ∩ DeepSites D).card :=
    (Finset.card_pair huv) ▸ Finset.card_le_card (fun x hx => by
      simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩)
  have hL3 : (fc2.val ∩ DeepSites D).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans fc2.card.le
  exact ⟨fc2, hne, hu2, hv2, (show (fc2.val ∩ DeepSites D).card = 2 ∨ (fc2.val ∩ DeepSites D).card = 3 by omega).imp
    (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

private lemma dds_step_of_face' {D : C30} {dr : RingD D}
    {stp : List (CycleDDSStep D dr.C dr.st 0)}
    (hFaceSurj : ∀ fc ∈ ddsFaces D, ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).face = fc)
    {fc : D.Face} {a b : Fin D.m} (hfc : fc ∈ ddsFaces D)
    (haD : a ∈ DeepSites D) (hbD : b ∈ DeepSites D) (hab : a ≠ b)
    (haf : a ∈ fc.val) (hbf : b ∈ fc.val) :
    ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).face = fc ∧
      ((b, a) ∈ dirE fc → (stp[t]'ht).u = a ∧ (stp[t]'ht).v = b) := by
  obtain ⟨t, ht, hFt⟩ := hFaceSurj fc hfc
  refine ⟨t, ht, hFt, fun hDir => ?_⟩
  let p := stp[t]'ht
  let idx : Fin dr.C.length := ⟨(0 + p.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩
  have hShMem : dr.C.vertex idx ∈ fc.val := by
    rw [← hFt]; change dr.C.vertex idx ∈ ((dr.st idx).ddsF[p.r]'p.hrLt).val
    rw [(dr.st idx).ddsF_verts p.r p.hrLt]; exact Finset.mem_insert_self _ _
  have hC2 : (fc.val \ {dr.C.vertex idx}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hShMem), fc.card, Finset.card_singleton]
  have hSub {x y : Fin D.m} (hx : x ∈ DeepSites D) (hy : y ∈ DeepSites D) (hxy : x ≠ y)
      (hxf : x ∈ fc.val) (hyf : y ∈ fc.val) : ({x, y} : Finset _) = fc.val \ {dr.C.vertex idx} :=
    Finset.eq_of_subset_of_card_le (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hxf, by simp only [Finset.mem_singleton]; exact fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (dr.hS idx) (h ▸ hx)⟩
      · exact Finset.mem_sdiff.mpr ⟨hyf, by simp only [Finset.mem_singleton]; exact fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (dr.hS idx) (h ▸ hy)⟩)
      (by rw [hC2, Finset.card_pair hxy])
  have hpDir : (p.v, p.u) ∈ dirE fc := by
    rw [← hFt]; exact (ddsF_dir_eq (dr.hS idx) (dr.st idx) ((dr.hPrev idx) ▸ dr.hS _) p.r p.hrLt).2.2
  have hpU : p.u ∈ DeepSites D := (dr.st idx).ddsV_mem _ (List.getElem_mem (cycleDDSStep_idx_lt p).1)
  have hpV : p.v ∈ DeepSites D := (dr.st idx).ddsV_mem _ (List.getElem_mem (cycleDDSStep_idx_lt p).2)
  have hpNe : p.u ≠ p.v := fun h => (dirE_props hpDir).2.2 h.symm
  have hpF : p.u ∈ fc.val ∧ p.v ∈ fc.val := by
    rw [← hFt]; change p.u ∈ ((dr.st idx).ddsF[p.r]'p.hrLt).val ∧ p.v ∈ ((dr.st idx).ddsF[p.r]'p.hrLt).val
    rw [(dr.st idx).ddsF_verts p.r p.hrLt]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hS := (hSub hpU hpV hpNe hpF.1 hpF.2).trans (hSub haD hbD hab haf hbf).symm
  have h1 : p.u ∈ ({a, b} : Finset _) := by rw [← hS]; simp
  have h2 : p.v ∈ ({a, b} : Finset _) := by rw [← hS]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hpNe (h1.trans h2.symm)).elim
  · exact ⟨h1, h2⟩
  · rw [h1, h2] at hpDir; exact (positive_no_reverse D.normalizedCover fc hDir hpDir).elim
  · exact (hpNe (h1.trans h2.symm)).elim

private lemma compPos_eq_take_sum (g : List Nat) (K t : Nat) :
    compPos g K t = (g.take t).sum % K := rfl

private lemma d45_ddd_lt {d f : Nat} (hD45 : d = 4 ∨ d = 5)
    (hFLe : f ≤ if d == 4 then 2 else 3)
    {T : List Nat} {ddd : List (Nat × Nat × Nat)} {dInt : List Nat} {es : List (Nat × Nat)}
    (hSpec : (T, ddd, dInt, es) ∈ (if d == 4 then d4CoreSpecs f else d5CoreSpecs f))
    {a b c : Nat} (hm : (a, b, c) ∈ ddd) : a < d ∧ b < d ∧ c < d := by
  have hChk : ((if d == 4 then d4CoreSpecs f else d5CoreSpecs f).all fun x =>
      x.2.1.all fun t => decide (t.1 < d ∧ t.2.1 < d ∧ t.2.2 < d)) = true := by
    rcases hD45 with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hFLe ⊢
      interval_cases f <;> decide
    · simp only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hFLe ⊢
      interval_cases f <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hChk _ hSpec) _ hm)

set_option maxHeartbeats 1600000 in
/-- Core extraction from any valid `RingD` (unified for `cSS = 0` and `cSS = 1`, `d ∈ {4, 5}`). -/
private lemma walkCore_from_ring {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hm30 : D.m = 30) {K d cSS Kp dMin dMax : Nat}
    (hK : shellCount D = K) (hd : deepCount D = d) (hD45 : d = 4 ∨ d = 5)
    (hKp : Kp + cSS = K) (hCSS : cSS = 0 ∨ cSS = 1)
    (dr : RingD D) (hCLen : dr.C.length = Kp)
    (hDssImg : Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D)
    (hFLe : (dddFaces D).card ≤ if d = 4 then 2 else 3)
    (hNC : ∀ {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
      (h4 : t4 < (flattenCycleSteps D dr.C dr.st 0).length),
      ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u =
        ((flattenCycleSteps D dr.C dr.st 0)[t3]'(by omega)).u →
      ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u =
        ((flattenCycleSteps D dr.C dr.st 0)[t4]'(by omega)).u →
      ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u ≠
        ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u → False)
    (hDeg : ∀ z ∈ DeepSites D, dMin ≤ siteDegree D z ∧ siteDegree D z ≤ dMax)
    (noAdj44 no477 : Bool)
    (hNoAdj : noAdj44 = true → ∀ d1 ∈ DeepSites D, ∀ d2 ∈ DeepSites D,
      VoronoiAdjacent D.center d1 d2 → siteDegree D d1 = 4 → siteDegree D d2 = 4 → False)
    (hNo477 : no477 = true → ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
      z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
      siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7))
    (hRingMap : ∀ p0 : Nat, p0 < Kp →
      ∃ (shW : Nat) (i2f : List Nat) (ears : List (Nat × Nat)) (ei : Nat),
        i2f.length = Kp ∧ (∀ u < Kp, i2f.getD u 0 < K) ∧
        (if cSS = 0 then ears = [] ∧ Kp = K ∧ i2f = List.range K ∧ ei = 0
         else ∃ fm, ears = [(ei, fm)] ∧ Kp + 1 = K ∧ ei < Kp ∧
           fm = (i2f.getD ei 0 + 1) % K ∧ i2f = (List.range K).filter (· != fm)) ∧
        (∀ u : Fin Kp,
          cRing D hT ha0 hK shW ⟨i2f.getD u.val 0 % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ =
          dr.C.vertex (dr.fin (p0 + u.val))) ∧
        (∀ e : Fin ears.length, ∃ fE : D.Face,
          let (rep, fm) := ears[e]
          let sAt idx := cRing D hT ha0 hK shW ⟨idx % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
          dirE fE = {(sAt (i2f.getD rep 0), sAt fm),
                     (sAt fm, sAt (i2f.getD ((rep + 1) % Kp) 0)),
                     (sAt (i2f.getD ((rep + 1) % Kp) 0), sAt (i2f.getD rep 0))})) :
    ∃ (W : List Nat) (ddd : List (Nat × Nat × Nat)) (dInt : List Nat) (es : List (Nat × Nat))
      (g : List Nat) (ch : List Nat) (ei shW : Nat)
      (wc : WalkCore D hT ha0 K d cSS hK hd shW),
      (W, ddd, dInt, es) ∈ (if d == 4 then d4CoreSpecs (dddFaces D).card else d5CoreSpecs (dddFaces D).card) ∧
      g ∈ compositions W.length Kp ∧
      evalWalkComp d W dInt es Kp dMin dMax noAdj44 no477 g = some ch ∧
      wc.Kp = Kp ∧ wc.dss = (buildCoreFromComp Kp W g).1 ∧
      wc.sdd = (buildCoreFromComp Kp W g).2 ∧ wc.ddd = ddd ∧
      ei ∈ (if cSS == 0 then [0] else List.range Kp) ∧
      (cSS = 1 → ∃ rep fm, wc.ears = [(rep, fm)] ∧ rep = ei) := by
  classical
  set f := (dddFaces D).card; set s := (ddsFaces D).card
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hKP : 0 < Kp := hCLen ▸ dr.C.length_pos
  have hsEq : s = 2 * d - 2 - f := by have := dr.hEulerD; rw [hd] at this; omega
  have hsGeD : d ≤ s := by rcases hD45 with rfl | rfl <;> simp_all <;> omega
  have hsP : 0 < s := by omega
  have hdP : 0 < d := by omega
  have hFLe3 : f ≤ 3 := by rcases hD45 with rfl | rfl; exact hFLe.trans (by decide); exact by simpa using hFLe
  let stp : List (CycleDDSStep D dr.C dr.st 0) := flattenCycleSteps D dr.C dr.st 0
  have hStpLen : stp.length = s := by
    rw [show stp = (List.finRange dr.C.length).flatMap fun off =>
      (List.finRange (dr.stAt off.val).ddsF.length).map fun r =>
        (⟨off.val, off.isLt, r.val, by simp [r.isLt]⟩ : CycleDDSStep D dr.C dr.st 0) from rfl, List.length_flatMap]
    simp only [List.length_map, List.length_finRange]; rw [← Fin.sum_univ_def]
    exact (Finset.sum_congr rfl fun i _ => stD_val dr (dr.fin_lt i.isLt) (fun _ x => x.ddsF.length)).trans dr.hSumDds
  have ⟨hMono, hCov0⟩ := flatMap_finRange_lex' (fun off : Fin dr.C.length => (dr.stAt off.val).ddsF.length)
    (fun off r => (⟨off.val, off.isLt, r.val, by simp [r.isLt]⟩ : CycleDDSStep D dr.C dr.st 0))
    (fun p => (p.off, p.r)) (fun _ _ => rfl)
  have hCov (o) (ho : o < dr.C.length) (r) (hr : r < (dr.stAt o).ddsF.length) :
      ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).off = o ∧ (stp[t]'ht).r = r :=
    let ⟨t, ht, hE⟩ := hCov0 ⟨o, ho⟩ ⟨r, hr⟩
    ⟨t, ht, congrArg CycleDDSStep.off hE, congrArg CycleDDSStep.r hE⟩
  have hFin0 (o : Nat) : dr.fin o = ⟨(0 + o) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ :=
    Fin.ext (by simp)
  have hStepDir (t) (ht : t < stp.length) : ((stp[t]'ht).v, (stp[t]'ht).u) ∈ dirE (stp[t]'ht).face := by
    let p := stp[t]'ht; let idx : Fin dr.C.length := ⟨(0 + p.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩
    exact (ddsF_dir_eq (dr.hS idx) (dr.st idx) ((dr.hPrev idx) ▸ dr.hS _) p.r p.hrLt).2.2
  have hStepNe (t) (ht : t < stp.length) : (stp[t]'ht).u ≠ (stp[t]'ht).v := fun he =>
    (dirE_props (hStepDir t ht)).2.2 he.symm
  have hU_mem (t) (ht : t < stp.length) : (stp[t]'ht).u ∈ DeepSites D :=
    (dr.st ⟨(0 + (stp[t]'ht).off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩).ddsV_mem _
      (List.getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).1)
  have hV_mem (t) (ht : t < stp.length) : (stp[t]'ht).v ∈ DeepSites D :=
    (dr.st ⟨(0 + (stp[t]'ht).off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩).ddsV_mem _
      (List.getElem_mem (cycleDDSStep_idx_lt (stp[t]'ht)).2)
  have hStepFH (t) (ht : t < stp.length) : (stp[t]'ht).u ∈ (stp[t]'ht).face.val ∧ (stp[t]'ht).v ∈ (stp[t]'ht).face.val := by
    let p := stp[t]'ht; let idx : Fin dr.C.length := ⟨(0 + p.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩
    have hv := (dr.st idx).ddsF_verts p.r p.hrLt
    dsimp only [CycleDDSStep.face, CycleDDSStep.u, CycleDDSStep.v]; rw [hv]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hFaceInj (t1 t2) (h1 : t1 < stp.length) (h2 : t2 < stp.length)
      (hF : (stp[t1]'h1).face = (stp[t2]'h2).face) : t1 = t2 := by
    let p1 := stp[t1]'h1; let p2 := stp[t2]'h2
    have hM1 : p1.face ∈ (dr.st (dr.fin p1.off)).ddsF := by
      have : p1.face ∈ (dr.st ⟨(0 + p1.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩).ddsF :=
        List.getElem_mem p1.hrLt
      rwa [← hFin0 p1.off] at this
    have hM2 : p2.face ∈ (dr.st (dr.fin p2.off)).ddsF := by
      have : p2.face ∈ (dr.st ⟨(0 + p2.off) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩).ddsF :=
        List.getElem_mem p2.hrLt
      rwa [← hFin0 p2.off] at this
    obtain ⟨_, _, hU⟩ := dr.hDdsUniq _ (Finset.mem_inter.mp (((dr.st _).ddsF_iff _).mp hM1)).2
    have hO : p1.off = p2.off := by
      rw [← hF] at hM2
      have hv := congrArg Fin.val ((hU _ hM1).trans (hU _ hM2).symm)
      simpa [RingD.fin, Nat.mod_eq_of_lt p1.hoffLt, Nat.mod_eq_of_lt p2.hoffLt] using hv
    have hr1 : p1.r < (dr.stAt p1.off).ddsF.length := by
      have hFL := stD_val dr (hFin0 p1.off) (fun _ x => x.ddsF.length); exact hFL.symm ▸ p1.hrLt
    have hr2 : p2.r < (dr.stAt p1.off).ddsF.length := by
      have hFL := stD_val dr ((hFin0 p2.off).symm.trans (congrArg dr.fin hO.symm)) (fun _ x => x.ddsF.length)
      exact hFL ▸ p2.hrLt
    have hR := (List.Nodup.getElem_inj_iff (dr.stAt p1.off).ddsF_nodup).mp
      ((step_face_eq' p1 rfl rfl hr1).symm.trans (hF.trans (step_face_eq' p2 hO.symm rfl hr2)))
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> rcases hMono _ _ _ _ h with hl | ⟨_, hr⟩
    · change p1.off < p2.off at hl; omega
    · change p1.r < p2.r at hr; omega
    · change p2.off < p1.off at hl; omega
    · change p2.r < p1.r at hr; omega
  have hFaceSurj (fc : D.Face) (hfc : fc ∈ ddsFaces D) : ∃ t, ∃ (ht : t < stp.length), (stp[t]'ht).face = fc := by
    obtain ⟨i, hi, _⟩ := dr.hDdsUniq fc hfc; obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hi
    have hI := dr.fin_lt i.isLt; have hFL := stD_val dr hI (fun _ x => x.ddsF.length)
    obtain ⟨t, ht, hO, hR⟩ := hCov i.val i.isLt r (by rw [hFL]; exact hr)
    have hG : (dr.stAt i.val).ddsF[r]'(by rw [hFL]; exact hr) = (dr.st i).ddsF[r]'hr := by
      have : ∀ (j : Fin dr.C.length) (hj : j = i) (hr' : r < (dr.st j).ddsF.length),
          (dr.st j).ddsF[r]'hr' = (dr.st i).ddsF[r]'hr := by rintro _ rfl _; rfl
      exact this _ hI _
    exact ⟨t, ht, (step_face_eq' (stp[t]'ht) hO hR (by rw [hFL]; exact hr)).trans (hG.trans hrE)⟩
  have hLexLt {t1 t2} (h1 : t1 < stp.length) (h2 : t2 < stp.length)
      (hL : (stp[t1]'h1).off < (stp[t2]'h2).off ∨
            ((stp[t1]'h1).off = (stp[t2]'h2).off ∧ (stp[t1]'h1).r < (stp[t2]'h2).r)) : t1 < t2 := by
    by_contra hGe; rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
    · rcases hL with h | ⟨_, h⟩ <;> omega
    · rcases hMono t2 t1 h2 h1 hGt with h | ⟨hE, h⟩ <;> rcases hL with h' | ⟨hE', h'⟩
      · exact absurd (lt_trans h h') (Nat.lt_irrefl _)
      · change (stp[t2]'h2).off < (stp[t1]'h1).off at h; omega
      · change (stp[t2]'h2).off = (stp[t1]'h1).off at hE; omega
      · exact absurd (lt_trans h h') (Nat.lt_irrefl _)
  have hStepEnds (i : Fin dr.C.length) (r : Nat) (hr : r < (dr.st i).ddsF.length) :
      (r = 0 → (dr.st i).ddsV[r]'(by rw [(dr.st i).hLen]; omega) = (dr.st i).vL) ∧
      (r + 1 = (dr.st i).ddsF.length → (dr.st i).ddsV[r + 1]'(by rw [(dr.st i).hLen]; omega) = (dr.st i).vR) :=
    ⟨fun h0 => by
        subst h0; have h := (dr.st i).ddsV_head
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(dr.st i).hLen]; omega)] at h
        exact Option.some.inj h,
     fun hE => by
        have h := (dr.st i).ddsV_last
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(dr.st i).hLen]; omega)] at h
        simp only [show (dr.st i).ddsV.length - 1 = r + 1 by rw [(dr.st i).hLen]; omega] at h
        exact Option.some.inj h⟩
  have hStepU (p : CycleDDSStep D dr.C dr.st 0) {o r} (ho : p.off = o) (hr : p.r = r)
      (hr' : r < (dr.stAt o).ddsF.length) : p.u = (dr.stAt o).ddsV[r]'(by rw [(dr.stAt o).hLen]; omega) := by
    cases p; dsimp [CycleDDSStep.u] at ho hr ⊢; subst ho; subst hr; rfl
  have hStepV (p : CycleDDSStep D dr.C dr.st 0) {o r} (ho : p.off = o) (hr : p.r = r)
      (hr' : r < (dr.stAt o).ddsF.length) : p.v = (dr.stAt o).ddsV[r + 1]'(by rw [(dr.stAt o).hLen]; omega) := by
    cases p; dsimp [CycleDDSStep.v] at ho hr ⊢; subst ho; subst hr; rfl
  have hStepVL (p : CycleDDSStep D dr.C dr.st 0) {o} (ho : p.off = o) (h0 : p.r = 0) :
      p.u = (dr.stAt o).vL := by
    cases p with | mk o' ho' r hr => dsimp at ho h0; subst ho; exact (hStepEnds _ r hr).1 h0
  have hStepVR (p : CycleDDSStep D dr.C dr.st 0) {o} (ho : p.off = o)
      (hE : p.r + 1 = (dr.stAt o).ddsF.length) : p.v = (dr.stAt o).vR := by
    cases p with | mk o' ho' r hr => dsimp at ho hE; subst ho; exact (hStepEnds _ r hr).2 hE
  have hStepNext (t) (ht : t < stp.length) :
      (stp[t]'ht).v = (stp[(t + 1) % stp.length]'(Nat.mod_lt _ (by omega))).u := by
    have htN := Nat.mod_lt (t + 1) (by omega : 0 < stp.length)
    have hpL := (stp[t]'ht).hoffLt; have hqL := (stp[(t + 1) % stp.length]'htN).hoffLt
    have hrP := (stp[t]'ht).hrLt; have hrQ := (stp[(t + 1) % stp.length]'htN).hrLt
    by_cases hSame : (stp[t]'ht).r + 1 < (dr.stAt (stp[t]'ht).off).ddsF.length
    · obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[t]'ht).off hpL ((stp[t]'ht).r + 1) hSame
      have htt' := hLexLt ht ht' (Or.inr ⟨hO'.symm, by rw [hR']; exact Nat.lt_succ_self _⟩)
      have hEqT : (t + 1) % stp.length = t' := by
        rw [Nat.mod_eq_of_lt (by omega)]; by_contra hne; have hS1 : t + 1 < stp.length := by omega
        rcases hMono (t + 1) t' hS1 ht' (by omega) with h1 | ⟨h1, h2⟩ <;>
          rcases hMono t (t + 1) ht hS1 (by omega) with h3 | ⟨h3, h4⟩
        · change (stp[t + 1]'hS1).off < (stp[t']'ht').off at h1
          change (stp[t]'ht).off < (stp[t + 1]'hS1).off at h3
          omega
        · change (stp[t + 1]'hS1).off < (stp[t']'ht').off at h1
          change (stp[t]'ht).off = (stp[t + 1]'hS1).off at h3
          omega
        · change (stp[t + 1]'hS1).off = (stp[t']'ht').off at h1
          change (stp[t]'ht).off < (stp[t + 1]'hS1).off at h3
          omega
        · change (stp[t + 1]'hS1).off = (stp[t']'ht').off at h1
          change (stp[t + 1]'hS1).r < (stp[t']'ht').r at h2
          change (stp[t]'ht).off = (stp[t + 1]'hS1).off at h3
          change (stp[t]'ht).r < (stp[t + 1]'hS1).r at h4
          omega
      exact (hStepV (stp[t]'ht) rfl rfl hrP).trans
        (hStepU (stp[(t + 1) % stp.length]'htN) (by simpa [hEqT] using hO') (by simpa [hEqT] using hR') hSame).symm
    · have hpEnd : (stp[t]'ht).r + 1 = (dr.stAt (stp[t]'ht).off).ddsF.length := by
        change (stp[t]'ht).r < (dr.stAt (stp[t]'ht).off).ddsF.length at hrP; omega
      have hqR0 : (stp[(t + 1) % stp.length]'htN).r = 0 := by
        by_contra hNe0
        obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[(t + 1) % stp.length]'htN).off hqL
          ((stp[(t + 1) % stp.length]'htN).r - 1) (by
            change (stp[(t + 1) % stp.length]'htN).r < (dr.stAt _).ddsF.length at hrQ; omega)
        have ht'q := hLexLt ht' htN (Or.inr ⟨hO', by omega⟩)
        by_cases hWrap : t + 1 < stp.length
        · have hN_eq : (t + 1) % stp.length = t + 1 := Nat.mod_eq_of_lt hWrap
          rcases eq_or_lt_of_le (show t' ≤ t by omega) with hEq' | hLt
          · have hStEq : stp[t]'ht = stp[t']'ht' := by congr 1; exact hEq'.symm
            have hO'' := (congrArg CycleDDSStep.off hStEq).trans hO'
            have hL := stD_val dr (congrArg dr.fin hO'') (fun _ x => x.ddsF.length)
            have hR'' : (stp[t]'ht).r = (stp[(t + 1) % stp.length]'htN).r - 1 := (congrArg CycleDDSStep.r hStEq).trans hR'
            have hQ : (stp[(t + 1) % stp.length]'htN).r < (dr.stAt (stp[(t + 1) % stp.length]'htN).off).ddsF.length := hrQ
            have hLeq : (dr.stAt (stp[t]'ht).off).ddsF.length = (dr.stAt (stp[(t + 1) % stp.length]'htN).off).ddsF.length := hL
            rw [hR'', hLeq] at hpEnd; omega
          · rcases hMono t' t ht' ht hLt with h1 | ⟨h1, h1r⟩ <;>
              rcases hMono t ((t + 1) % stp.length) ht htN (by omega) with h2 | ⟨h2, h2r⟩
            · change (stp[t']'ht').off < (stp[t]'ht).off at h1
              change (stp[t]'ht).off < (stp[(t + 1) % stp.length]'htN).off at h2
              omega
            · change (stp[t']'ht').off < (stp[t]'ht).off at h1
              change (stp[t]'ht).off = (stp[(t + 1) % stp.length]'htN).off at h2
              omega
            · change (stp[t']'ht').off = (stp[t]'ht).off at h1
              change (stp[t]'ht).off < (stp[(t + 1) % stp.length]'htN).off at h2
              omega
            · change (stp[t']'ht').r < (stp[t]'ht).r at h1r
              change (stp[t]'ht).r < (stp[(t + 1) % stp.length]'htN).r at h2r
              omega
        · rw [show (t + 1) % stp.length = 0 by rw [show t + 1 = stp.length by omega, Nat.mod_self]] at ht'q; omega
      let pO := (stp[t]'ht).off; let qO := (stp[(t + 1) % stp.length]'htN).off
      let k := if pO < qO then qO - pO else qO + dr.C.length - pO
      have hEnd : (pO + k) % dr.C.length = qO % dr.C.length := by
        dsimp [k]; split_ifs
        · rw [show pO + (qO - pO) = qO by omega]
        · rw [show pO + (qO + dr.C.length - pO) = qO + dr.C.length by omega, Nat.add_mod_right]
      have hCh := zero_chain_vRL' dr pO k (fun j h1 h2 => by
        by_contra hNZ; let o := (pO + j) % dr.C.length
        obtain ⟨t', ht', hO', _⟩ := hCov o (Nat.mod_lt _ dr.C.length_pos) 0
          (by rw [stD_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hNZ)
        have hOM : o = if pO + j < dr.C.length then pO + j else pO + j - dr.C.length := by
          dsimp [o]; split_ifs with c; exact Nat.mod_eq_of_lt c
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by dsimp [k] at h2; split_ifs at h2 <;> omega))
        by_cases hWrap : t + 1 < stp.length
        · have hN_eq : (t + 1) % stp.length = t + 1 := Nat.mod_eq_of_lt hWrap
          have hpq : pO < qO := (hMono t ((t + 1) % stp.length) ht htN (by omega)).elim id fun ⟨hEqO, hRLt⟩ => by
            exfalso
            change (stp[t]'ht).r < (stp[(t + 1) % stp.length]'htN).r at hRLt
            omega
          have hSumL : pO + j < dr.C.length := by dsimp [k] at h2; rw [ite_eq_left hpq] at h2; omega
          have := hLexLt ht ht' (Or.inl (by change pO < (stp[t']'ht').off; rw [hO', hOM, ite_eq_left hSumL]; omega))
          have := hLexLt ht' htN (Or.inl (by change (stp[t']'ht').off < qO; rw [hO', hOM, ite_eq_left hSumL]; dsimp [k] at h2; rw [ite_eq_left hpq] at h2; omega))
          omega
        · have hN0 : (t + 1) % stp.length = 0 := by rw [show t + 1 = stp.length by omega, Nat.mod_self]
          have hqp : qO ≤ pO := by
            by_cases h0t : 0 = t
            · exact le_of_eq (by dsimp [qO, pO]; simp [hN0, h0t])
            · have hQ0 : (stp[0]'(by omega)).off = qO := by dsimp [qO]; simp [hN0]
              rcases hMono 0 t (hStpLen.symm ▸ hsP) ht (Nat.pos_of_ne_zero (Ne.symm h0t)) with h | ⟨h, _⟩
              · change (stp[0]'(by omega)).off < pO at h; rw [hQ0] at h; exact le_of_lt h
              · change (stp[0]'(by omega)).off = pO at h; rw [hQ0] at h; exact le_of_eq h
          by_cases c : pO + j < dr.C.length
          · have := hLexLt ht ht' (Or.inl (by change pO < (stp[t']'ht').off; rw [hOM, ite_eq_left c] at hO'; omega)); omega
          · have hKj : j < qO + dr.C.length - pO := by dsimp [k] at h2; rw [ite_eq_right (by omega)] at h2; exact h2
            have := hLexLt ht' (by omega : 0 < stp.length) (Or.inl (by
              change (stp[t']'ht').off < (stp[0]'(by omega)).off
              rw [hO', hOM, ite_eq_right c, show (stp[0]'(by omega)).off = qO by dsimp [qO]; simp [hN0]]; omega)); omega)
        (by dsimp [k]; split_ifs <;> omega)
      exact (hStepVR (stp[t]'ht) rfl hpEnd).trans
        (hCh.trans ((stD_val dr (dr.fin_eq hEnd) (fun _ x => x.vL)).trans
          (hStepVL (stp[(t + 1) % stp.length]'htN) rfl hqR0).symm))
  let eD := (DeepSites D).toList; have heD_nd : eD.Nodup := Finset.nodup_toList _
  have heD_len : eD.length = d := by rw [Finset.length_toList, DeepSites_card, hd]
  have heD_mem (z) : z ∈ eD ↔ z ∈ DeepSites D := Finset.mem_toList
  have hIdxLt (z) (hz : z ∈ DeepSites D) : eD.idxOf z < d := heD_len ▸ List.idxOf_lt_length_of_mem ((heD_mem z).mpr hz)
  have hIdxInj {a b} (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) (he : eD.idxOf a = eD.idxOf b) : a = b :=
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((heD_mem a).mpr ha))).symm.trans
      ((by congr 1 : eD[eD.idxOf a]'_ = eD[eD.idxOf b]'_).trans
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((heD_mem b).mpr hb))))
  let dflt : Fin D.m := Classical.choice (let ⟨z, _⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by rw [DeepSites_card, hd]; omega); ⟨z⟩)
  let W0 := (List.range s).map fun t => eD.idxOf (stp[t % stp.length]'(Nat.mod_lt _ (by omega))).u
  have hW0Len : W0.length = s := by simp [W0]
  have hW0At (t) (ht : t < s) : W0.getD t 0 = eD.idxOf (stp[t]'(by omega)).u := by
    simp [W0, List.getD, ht, Nat.mod_eq_of_lt (by omega : t < stp.length)]
  have hW0Lt : ∀ x ∈ W0, x < d := fun _ hx => let ⟨_, _, h⟩ := List.mem_map.mp hx; h ▸ hIdxLt _ (hU_mem _ _)
  have hW0Surj (v) (hv : v < d) : v ∈ W0 := by
    have hvL : v < eD.length := by rw [heD_len]; exact hv
    let z := eD[v]'hvL; have hzD := (heD_mem z).mp (List.getElem_mem hvL)
    obtain ⟨i, hzV⟩ := deep_on_ddsV_of_f_le_3 hd hD45 hFLe3 dr hDssImg hzD
    obtain ⟨t, ht, htU⟩ := mem_deep_on_step_u hCov hStepNext hzV (by omega)
    have hUMod : (stp[t % stp.length]'(Nat.mod_lt t (hStpLen.symm ▸ hsP))).u = z :=
      (congrArg CycleDDSStep.u (by congr 1; exact Nat.mod_eq_of_lt ht)).trans htU
    exact List.mem_map.mpr ⟨t, List.mem_range.mpr (hStpLen.symm ▸ ht), by
      rw [hUMod]; exact List.Nodup.idxOf_getElem heD_nd v hvL⟩
  have hW0Ne (t) (ht : t < s) : W0.getD t 0 ≠ W0.getD ((t + 1) % s) 0 := fun heq => by
    rw [hW0At t ht, hW0At ((t + 1) % s) (Nat.mod_lt _ hsP)] at heq
    have hN := hStepNext t (ht.trans_eq hStpLen.symm); simp only [hStpLen] at hN
    exact hStepNe t (ht.trans_eq hStpLen.symm)
      ((hIdxInj (hU_mem t _) (hU_mem _ _) heq).trans hN.symm)
  have hW0DirNd : (walkDirEdges W0).Nodup := List.nodup_iff_injective_getElem.mpr fun ⟨t1, h1⟩ ⟨t2, h2⟩ heq => by
    simp only [walkDirEdges, List.length_map, List.length_range, hW0Len] at h1 h2
    simp only [walkDirEdges, List.getElem_map, List.getElem_range, hW0Len, Prod.mk.injEq] at heq
    rw [hW0At t1 h1, hW0At t2 h2, hW0At ((t1 + 1) % s) (Nat.mod_lt _ hsP),
        hW0At ((t2 + 1) % s) (Nat.mod_lt _ hsP)] at heq
    have hN1 := hStepNext t1 (by omega); have hN2 := hStepNext t2 (by omega)
    simp only [hStpLen] at hN1 hN2
    exact Fin.ext (hFaceInj t1 t2 (by omega) (by omega)
      (directed_edge_unique D.normalizedCover _ _ _ (hStepDir t1 (by omega)) (by
        rw [hN1.trans ((hIdxInj (hU_mem _ _) (hU_mem _ _) heq.2).trans hN2.symm),
            hIdxInj (hU_mem _ _) (hU_mem _ _) heq.1]; exact hStepDir t2 (by omega))))
  have hW0NoCross : hasCrossingList W0 = false := by
    by_contra hne; have hCr := Bool.eq_true_of_not_eq_false hne; unfold hasCrossingList at hCr
    simp only [hW0Len, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hCr
    obtain ⟨t1, ht1, t2, ht2, ⟨h12, hne21⟩, t3, ht3, ⟨h23, h31⟩, t4, ht4, h34, h42⟩ := hCr
    rw [hW0At t1 ht1, hW0At t2 ht2] at hne21; rw [hW0At t3 ht3, hW0At t1 ht1] at h31
    rw [hW0At t4 ht4, hW0At t2 ht2] at h42
    exact hNC (decide_eq_true_eq.mp h12) (decide_eq_true_eq.mp h23) (decide_eq_true_eq.mp h34)
      (by rw [hStpLen]; exact ht4)
      (hIdxInj (hU_mem t1 _) (hU_mem t3 _) h31.symm)
      (hIdxInj (hU_mem t2 _) (hU_mem t4 _) h42.symm)
      (fun h => hne21 (congrArg eD.idxOf h))
  have hDirRevNot (t : Nat) (ht : t < stp.length) :
      (eD.idxOf (stp[t]'ht).v, eD.idxOf (stp[t]'ht).u) ∉ walkDirEdges W0 ↔
      ∃ fc2 ∈ dddFaces D, (stp[t]'ht).u ∈ fc2.val ∧ (stp[t]'ht).v ∈ fc2.val := by
    obtain ⟨fc2, hne, hu2, hv2, hCls⟩ := second_face_deep' (stp[t]'ht).face
      (hU_mem t ht) (hV_mem t ht) (hStepNe t ht) (hStepFH t ht).1 (hStepFH t ht).2
    have hDir2 := ((directed_or_swap_iff _ (positiveTriangle fc2)
      (positiveTriangle_valid D.normalizedCover fc2) _ _).mpr
      ⟨hStepNe t ht, (positiveTriangle_vertices fc2) ▸ hu2, (positiveTriangle_vertices fc2) ▸ hv2⟩).resolve_right
      fun hR => hne (directed_edge_unique D.normalizedCover _ _ _ hR (hStepDir t ht))
    refine ⟨fun hNot => hCls.elim (fun hDds => by
        obtain ⟨t2, ht2, _, hUV⟩ := dds_step_of_face' hFaceSurj hDds
          (hV_mem t ht) (hU_mem t ht) (hStepNe t ht).symm hv2 hu2
        have ⟨hU2, hV2⟩ := hUV hDir2; exfalso; apply hNot
        exact List.mem_map.mpr ⟨t2, List.mem_range.mpr (by rw [hW0Len, ← hStpLen]; exact ht2), by
          rw [hW0Len, hW0At t2 (by rw [← hStpLen]; exact ht2), hW0At ((t2 + 1) % s) (Nat.mod_lt _ hsP)]
          have hN2 := hStepNext t2 ht2; simp only [hStpLen] at hN2
          exact Prod.ext (by rw [hU2]) (by rw [← hN2, hV2])⟩)
      (fun hDdd => ⟨fc2, hDdd, hu2, hv2⟩),
      fun ⟨fc3, hfc3, hu3, hv3⟩ hMem => by
        obtain ⟨t2, ht2R, hEq⟩ := List.mem_map.mp hMem
        have ht2L : t2 < s := by simpa [hW0Len] using List.mem_range.mp ht2R
        rw [hW0Len, hW0At t2 ht2L, hW0At ((t2 + 1) % s) (Nat.mod_lt _ hsP)] at hEq
        have ht2S : t2 < stp.length := ht2L.trans_eq hStpLen.symm
        have hN2 := hStepNext t2 ht2S; simp only [hStpLen] at hN2
        have hU2 := hIdxInj (hU_mem _ _) (hV_mem _ _) (congrArg Prod.fst hEq)
        have hV2 := hN2.trans (hIdxInj (hU_mem _ _) (hU_mem _ _) (congrArg Prod.snd hEq))
        have hE1 : (stp[t2]'ht2S).u ∈ (stp[t]'ht).face.val ∧ (stp[t2]'ht2S).v ∈ (stp[t]'ht).face.val :=
          ⟨hU2 ▸ (hStepFH t ht).2, hV2 ▸ (hStepFH t ht).1⟩
        have hE2 : (stp[t2]'ht2S).u ∈ fc3.val ∧ (stp[t2]'ht2S).v ∈ fc3.val := ⟨hU2 ▸ hv3, hV2 ▸ hu3⟩
        let e := edgeOfAdjacent (adjacent_of_face D (stp[t]'ht).face (hStepNe t ht) (hStepFH t ht).1 (hStepFH t ht).2)
        have hNoEq (g1 g2 : D.Face) (h1 : g1 ∈ dddFaces D) (h2 : g2 ∈ ddsFaces D) (he : g1 = g2) : False := by
          have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; rw [he] at c1; omega
        have h1D : (stp[t]'ht).face ∈ ddsFaces D :=
          (Finset.mem_inter.mp (((dr.st _).ddsF_iff _).mp (List.getElem_mem (stp[t]'ht).hrLt))).2
        have h2D : (stp[t2]'ht2S).face ∈ ddsFaces D :=
          (Finset.mem_inter.mp (((dr.st _).ddsF_iff _).mp (List.getElem_mem (stp[t2]'ht2S).hrLt))).2
        have hNe12 : (stp[t]'ht).face ≠ (stp[t2]'ht2S).face := fun he => by
          have hD2 := hStepDir t2 ht2S; rw [← he, hU2, hV2] at hD2
          exact positive_no_reverse D.normalizedCover _ (hStepDir t ht) hD2
        have hC := (Finset.card_le_card (show ({(stp[t]'ht).face, (stp[t2]'ht2S).face, fc3} : Finset D.Face) ⊆
            Finset.univ.filter fun g => touch g e from fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl | rfl <;>
                simp [touch, e, edgeOfAdjacent, Finset.insert_subset_iff, (hStepFH t ht).1, (hStepFH t ht).2,
                  hU2 ▸ (hStepFH t2 ht2S).1, hV2 ▸ (hStepFH t2 ht2S).2, hu3, hv3]⟩)).trans
          (touching_faces_card_le_two D.normalizedCover e)
        have hNe13 : (stp[t]'ht).face ≠ fc3 := fun e => hNoEq _ _ hfc3 h1D e.symm
        have hNe23 : (stp[t2]'ht2S).face ≠ fc3 := fun e => hNoEq _ _ hfc3 h2D e.symm
        rw [Finset.card_insert_of_notMem (by simp [hNe12, hNe13]),
            Finset.card_insert_of_notMem (by simp [hNe23]), Finset.card_singleton] at hC
        omega⟩
  have hW0Ow : validOnewayForF f W0 = true := by
    unfold validOnewayForF onewayCount; dsimp only
    by_cases hf0 : f = 0
    · rw [hf0]; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ⟨u, v⟩ hp hC
      obtain ⟨t, htR, hEq⟩ := List.mem_map.mp hp; have htL : t < s := hW0Len ▸ List.mem_range.mp htR
      rw [hW0Len, hW0At t htL, hW0At ((t + 1) % s) (Nat.mod_lt _ hsP), Prod.mk.injEq] at hEq
      have hNt := hStepNext t (htL.trans_eq hStpLen.symm); simp only [hStpLen] at hNt
      obtain ⟨fc2, hfc2, _⟩ := (hDirRevNot t (htL.trans_eq hStpLen.symm)).mp fun h => by
        change (!(walkDirEdges W0).contains (v, u)) = true at hC
        have hMR : (v, u) ∈ walkDirEdges W0 := by rw [← hEq.2, ← hEq.1, ← hNt]; exact h
        rw [List.contains_iff_mem.mpr hMR] at hC; cases hC
      exact Finset.card_ne_zero.mpr ⟨fc2, hfc2⟩ hf0
    · simp only [beq_false_of_ne hf0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      let allDE : Finset (D.Face × Finset (Fin D.m)) := (dddFaces D).biUnion fun fc => (fc.val.powersetCard 2).image (fc, ·)
      let shared := allDE.filter fun p => ∃ fc2 ∈ dddFaces D, fc2 ≠ p.1 ∧ p.2 ⊆ fc2.val
      have hAllCard : allDE.card = 3 * f := by
        rw [Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hE⟩ := Finset.mem_image.mp h2
          exact hab (congrArg Prod.fst hE).symm)]
        simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_powersetCard]
        rw [Finset.sum_congr rfl fun fc _ => by rw [fc.card], Finset.sum_const, smul_eq_mul,
            show Nat.choose 3 2 = 3 by decide, mul_comm]
      have hShLe : shared.card ≤ f * (f - 1) := by
        have hCard : shared.card ≤ (dddFaces D).offDiag.card := Finset.card_le_card_of_injOn
          (fun p => if h : ∃ fc2 ∈ dddFaces D, fc2 ≠ p.1 ∧ p.2 ⊆ fc2.val then (p.1, h.choose) else (p.1, p.1))
          (fun p hp => by
            have hP := Finset.mem_filter.mp hp; dsimp only; rw [dite_eq_left hP.2]
            obtain ⟨_, hfc1, hpI⟩ := Finset.mem_biUnion.mp hP.1; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpI
            exact Finset.mem_offDiag.mpr ⟨hfc1, hP.2.choose_spec.1, hP.2.choose_spec.2.1.symm⟩)
          (fun p1 hp1 p2 hp2 hEq => by
            have hP1 := Finset.mem_filter.mp hp1; have hP2 := Finset.mem_filter.mp hp2
            dsimp only at hEq; rw [dite_eq_left hP1.2, dite_eq_left hP2.2] at hEq
            have hF1 := (Prod.mk.inj hEq).1; have hF2 := (Prod.mk.inj hEq).2
            obtain ⟨fc1, _, hp1I⟩ := Finset.mem_biUnion.mp hP1.1; obtain ⟨e1, he1, he1E⟩ := Finset.mem_image.mp hp1I
            obtain ⟨fc2, _, hp2I⟩ := Finset.mem_biUnion.mp hP2.1; obtain ⟨e2, he2, he2E⟩ := Finset.mem_image.mp hp2I
            have hFC1 : p1.1 = fc1 := (congrArg Prod.fst he1E).symm; have hFC2 : p2.1 = fc2 := (congrArg Prod.fst he2E).symm
            have hS1 : p1.2 = e1 := (congrArg Prod.snd he1E).symm; have hS2 : p2.2 = e2 := (congrArg Prod.snd he2E).symm
            refine Prod.ext hF1 (by
              rw [hS1, hS2]; by_contra hne
              have hSub : e1 ∪ e2 ⊆ p1.1.val ∩ hP1.2.choose.val := Finset.union_subset
                (Finset.subset_inter (hFC1.symm ▸ (Finset.mem_powersetCard.mp he1).1) (hS1 ▸ hP1.2.choose_spec.2.2))
                (Finset.subset_inter (hF1 ▸ hFC2.symm ▸ (Finset.mem_powersetCard.mp he2).1) (hF2 ▸ hS2 ▸ hP2.2.choose_spec.2.2))
              obtain ⟨x, hx, hnx⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
                fun he => hne (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans (by rw [← he]))
                  (by rw [(Finset.mem_powersetCard.mp he1).2, (Finset.mem_powersetCard.mp he2).2])).symm⟩)
              have h3 : 3 ≤ (p1.1.val ∩ hP1.2.choose.val).card :=
                (Nat.succ_le_of_lt ((Finset.mem_powersetCard.mp he1).2 ▸ Finset.card_lt_card
                  (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun he => hnx (he ▸ hx)⟩))).trans
                  (Finset.card_le_card hSub)
              exact hP1.2.choose_spec.2.1 (Subtype.ext
                ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hP1.2.choose.card]; omega)).symm.trans
                 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [p1.1.card]; omega))))))
        rwa [Finset.offDiag_card, show f * f - f = f * (f - 1) by
          cases f with | zero => simp | succ n => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.succ_sub_one]] at hCard
      have hPairDir (p : D.Face × Finset (Fin D.m)) (hp : p ∈ allDE) :
          ∃ a b, a ≠ b ∧ p.2 = {a, b} ∧ (a, b) ∈ dirE p.1 ∧ a ∈ p.1.val ∧ b ∈ p.1.val := by
        obtain ⟨fc, _, hpI⟩ := Finset.mem_biUnion.mp hp; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpI
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
        have hu := (Finset.mem_powersetCard.mp he).1 (Finset.mem_insert_self u {v})
        have hv := (Finset.mem_powersetCard.mp he).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rcases (directed_or_swap_iff _ (positiveTriangle fc) (positiveTriangle_valid D.normalizedCover fc) u v).mpr
            ⟨huv, (positiveTriangle_vertices fc) ▸ hu, (positiveTriangle_vertices fc) ▸ hv⟩ with h1 | h2
        · exact ⟨u, v, huv, rfl, h1, hu, hv⟩
        · exact ⟨v, u, huv.symm, Finset.pair_comm u v, h2, hv, hu⟩
      let ow := (walkDirEdges W0).filter fun p => !(walkDirEdges W0).contains (p.2, p.1)
      have hOwGe : (allDE \ shared).card ≤ ow.toFinset.card := Finset.card_le_card_of_injOn
        (fun p => if h : ∃ a b, a ≠ b ∧ p.2 = {a, b} ∧ (a, b) ∈ dirE p.1 ∧ a ∈ p.1.val ∧ b ∈ p.1.val
          then (eD.idxOf h.choose, eD.idxOf h.choose_spec.choose) else (0, 0))
        (fun p hp => by
          obtain ⟨hpA, hpN⟩ := Finset.mem_sdiff.mp hp; have hEx := hPairDir p hpA
          dsimp only; rw [dite_eq_left hEx]
          have ⟨hab, hSet, hDir, haF, hbF⟩ := hEx.choose_spec.choose_spec
          have hfc : p.1 ∈ dddFaces D := by
            obtain ⟨_, h, hpI⟩ := Finset.mem_biUnion.mp hpA; obtain ⟨_, _, hE⟩ := Finset.mem_image.mp hpI
            rw [← congrArg Prod.fst hE]; exact h
          obtain ⟨fc2, hne2, ha2, hb2, hCls2⟩ := second_face_deep' p.1
            ((mem_dddFaces_iff D p.1).mp hfc haF) ((mem_dddFaces_iff D p.1).mp hfc hbF) hab haF hbF
          have hDds2 := hCls2.resolve_right fun hDdd2 => hpN (Finset.mem_filter.mpr ⟨hpA, fc2, hDdd2, hne2, by
            rw [hSet]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩)
          have hDir2 := ((directed_or_swap_iff _ (positiveTriangle fc2) (positiveTriangle_valid D.normalizedCover fc2) _ _).mpr
            ⟨hab.symm, (positiveTriangle_vertices fc2) ▸ hb2, (positiveTriangle_vertices fc2) ▸ ha2⟩).resolve_right
            fun hR => hne2 (directed_edge_unique D.normalizedCover _ _ _ hR hDir)
          obtain ⟨t, ht, _, hUV⟩ := dds_step_of_face' hFaceSurj hDds2
            ((mem_dddFaces_iff D p.1).mp hfc haF) ((mem_dddFaces_iff D p.1).mp hfc hbF) hab ha2 hb2
          have ⟨hU, hV⟩ := hUV hDir2; have htL : t < s := ht.trans_eq hStpLen
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, List.mem_range.mpr (by rw [hW0Len]; exact htL), by
            rw [hW0Len, hW0At t htL, hW0At ((t + 1) % s) (Nat.mod_lt _ hsP)]
            have hNt := hStepNext t ht; simp only [hStpLen] at hNt; rw [← hNt, hU, hV]⟩,
            by simp only [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
               exact (hDirRevNot t ht).mpr ⟨p.1, hfc, by rwa [hU], by rwa [hV]⟩ (by simpa [hU, hV] using hm)⟩))
        (fun p1 hp1 p2 hp2 hEq => by
          have h1 := hPairDir p1 (Finset.mem_sdiff.mp hp1).1; have h2 := hPairDir p2 (Finset.mem_sdiff.mp hp2).1
          dsimp only at hEq; rw [dite_eq_left h1, dite_eq_left h2] at hEq
          have hD1 (p : D.Face × Finset (Fin D.m)) (hp : p ∈ allDE \ shared) {x} (hx : x ∈ p.1.val) : x ∈ DeepSites D := by
            obtain ⟨fc, h, hpI⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hp).1
            obtain ⟨_, _, hE⟩ := Finset.mem_image.mp hpI
            rw [(congrArg Prod.fst hE).symm] at hx; exact (mem_dddFaces_iff D fc).mp h hx
          have haE := hIdxInj (hD1 p1 hp1 h1.choose_spec.choose_spec.2.2.2.1)
            (hD1 p2 hp2 h2.choose_spec.choose_spec.2.2.2.1) (congrArg Prod.fst hEq)
          have hbE := hIdxInj (hD1 p1 hp1 h1.choose_spec.choose_spec.2.2.2.2)
            (hD1 p2 hp2 h2.choose_spec.choose_spec.2.2.2.2) (congrArg Prod.snd hEq)
          have ⟨_, hS1, hDir1, _, _⟩ := h1.choose_spec.choose_spec
          have ⟨_, hS2, hDir2, _, _⟩ := h2.choose_spec.choose_spec
          have hPE : (h1.choose, h1.choose_spec.choose) = (h2.choose, h2.choose_spec.choose) := Prod.ext haE hbE
          exact Prod.ext (directed_edge_unique D.normalizedCover p1.1 p2.1 _ hDir1 (hPE.symm ▸ hDir2))
            (by rw [hS1, hS2]; exact congrArg (fun q => ({q.1, q.2} : Finset _)) hPE))
      have hOwLe : (allDE \ shared).card ≤ ow.length := hOwGe.trans ow.toFinset_card_le
      have h1' : (allDE \ shared).card + shared.card = 3 * f :=
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : shared ⊆ allDE)).trans hAllCard
      have hfCases : f = 1 ∨ f = 2 ∨ f = 3 := by omega
      change 3 ≤ ow.length; rcases hfCases with h | h | h <;> (rw [h] at h1' hShLe; omega)
  have hCheck : (searchNCWalks d s).all (fun U =>
      !validOnewayForF f U || isRotRelabelOfSome U (if d == 4 then d4WalkTemplates f else d5WalkTemplates f)) = true := by
    rcases hD45 with rfl | rfl
    · have : f = 0 ∨ f = 1 ∨ f = 2 := by have := hFLe; simp at this; omega
      rcases this with hf | hf | hf <;> simp only [hf, hsEq]
      · exact d4_ncwalks_f0_ok
      · exact d4_ncwalks_f1_ok
      · exact d4_ncwalks_f2_ok
    · have : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by have := hFLe; simp at this; omega
      rcases this with hf | hf | hf | hf <;> simp only [hf, hsEq]
      · exact d5_ncwalks_f0_ok
      · exact d5_ncwalks_f1_ok
      · exact d5_ncwalks_f2_ok
      · exact d5_ncwalks_f3_ok
  obtain ⟨sh0, mp0, T, hSh0Lt, hTMem, hMp0Nd, hMp0Len, hMp0Lt, hRel0⟩ :=
    walk_matches_template hdP hsP hCheck hW0Len hW0Lt hW0Surj hW0Ne hW0DirNd hW0NoCross hW0Ow
  have hFinish (sh : Nat) (hSh : sh < s) (mp : List Nat) (hMpNd : mp.Nodup) (hMpLen : mp.length = d)
      (hMpLt : ∀ x ∈ mp, x < d) (hRel : (W0.drop sh ++ W0.take sh).map mp.idxOf = T)
      (ddd : List (Nat × Nat × Nat)) (dInt : List Nat) (es : List (Nat × Nat))
      (hSpec : (T, ddd, dInt, es) ∈ (if d == 4 then d4CoreSpecs f else d5CoreSpecs f))
      (hDddNd : ddd.Nodup)
      (hDddDisj : ∀ i j : Fin ddd.length, i ≠ j → ¬ (cycTriEq ddd[i] ddd[j] = true))
      (hDddReal : ∃ fc : Fin ddd.length → D.Face,
          Function.Injective fc ∧
          (∀ j : Fin ddd.length, dirE (fc j) =
            {(eD.getD (mp.getD (ddd[j.val]'j.isLt).1 0) dflt, eD.getD (mp.getD (ddd[j.val]'j.isLt).2.1 0) dflt),
             (eD.getD (mp.getD (ddd[j.val]'j.isLt).2.1 0) dflt, eD.getD (mp.getD (ddd[j.val]'j.isLt).2.2 0) dflt),
             (eD.getD (mp.getD (ddd[j.val]'j.isLt).2.2 0) dflt, eD.getD (mp.getD (ddd[j.val]'j.isLt).1 0) dflt)}) ∧
          (∀ v < d, dInt.getD v 0 = T.count v + deepDddCount D (eD.getD (mp.getD v 0) dflt))) :
      ∃ (W' : List Nat) (ddd' : List (Nat × Nat × Nat)) (dInt' : List Nat) (es' : List (Nat × Nat))
        (g ch : List Nat) (ei shW : Nat) (wc : WalkCore D hT ha0 K d cSS hK hd shW),
        (W', ddd', dInt', es') ∈ (if d == 4 then d4CoreSpecs f else d5CoreSpecs f) ∧
        g ∈ compositions W'.length Kp ∧
        evalWalkComp d W' dInt' es' Kp dMin dMax noAdj44 no477 g = some ch ∧
        wc.Kp = Kp ∧ wc.dss = (buildCoreFromComp Kp W' g).1 ∧
        wc.sdd = (buildCoreFromComp Kp W' g).2 ∧ wc.ddd = ddd' ∧
        ei ∈ (if cSS == 0 then [0] else List.range Kp) ∧
        (cSS = 1 → ∃ rep fm, wc.ears = [(rep, fm)] ∧ rep = ei) := by
    let zOf v := eD.getD (mp.getD v 0) dflt
    let stAt k := stp[(sh + k) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)
    obtain ⟨hTL, hTLt, hUAt, hVAt, hZMem, hZInj, hZSurj⟩ :=
      walkCtx_stepMatch_all hsP stp hStpLen hStepNext eD heD_nd heD_len heD_mem dflt W0 hW0Len hW0At hU_mem sh mp T hSh hMpNd hMpLen hMpLt hRel
    obtain ⟨fcDdd, hFcInj, hFcDir, hDIntEq⟩ := hDddReal
    let offFn k := (stp[k % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)).off
    have hOffLt (k : Nat) (_ : k < s) : offFn k < Kp := hCLen ▸ (stp[k % s]'_).hoffLt
    have hOffMono : ∀ a b, a < b → b < s → offFn a ≤ offFn b := fun a b hab hb => by
      dsimp [offFn]; simp only [Nat.mod_eq_of_lt (by omega : a < s), Nat.mod_eq_of_lt hb]
      rcases hMono a b (hStpLen.symm ▸ (lt_trans hab hb)) (hStpLen.symm ▸ hb) hab with h | ⟨e, _⟩
      · exact le_of_lt h
      · exact le_of_eq e
    have h0LtLast : offFn 0 < offFn (s - 1) := by
      have hLe : offFn 0 ≤ offFn (s - 1) := hOffMono 0 (s - 1) (by omega) (by omega)
      by_contra hGe; have hAll : ∀ (k : Nat) (hk : k < s), (stp[k]'(hStpLen.symm ▸ hk)).off = offFn 0 := fun k hk => by
        have h1 : offFn 0 ≤ offFn k := by
          by_cases hz : k = 0
          · rw [hz]
          · exact hOffMono 0 k (by omega) hk
        have h2 : offFn k ≤ offFn (s - 1) := by
          by_cases he : k = s - 1
          · rw [he]
          · exact hOffMono k (s - 1) (by omega) (by omega)
        have : offFn k = offFn 0 := by omega
        simpa [offFn, Nat.mod_eq_of_lt hk] using this
      have hInjR : Function.Injective (fun t : Fin s => (⟨(stp[t.val]'(hStpLen.symm ▸ t.isLt)).r,
          Nat.lt_of_lt_of_eq (stp[t.val]'(hStpLen.symm ▸ t.isLt)).hrLt
            (stD_val dr (congrArg dr.fin (hAll t.val t.isLt)) (fun _ x => x.ddsF.length))⟩ :
          Fin (dr.stAt (offFn 0)).ddsF.length)) := fun t1 t2 hE => Fin.ext (by
        have hoE := (hAll t1.val t1.isLt).trans (hAll t2.val t2.isLt).symm
        have hrE : (stp[t1.val]'(hStpLen.symm ▸ t1.isLt)).r = (stp[t2.val]'(hStpLen.symm ▸ t2.isLt)).r := congrArg Fin.val hE
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · rcases hMono t1.val t2.val (hStpLen.symm ▸ t1.isLt) (hStpLen.symm ▸ t2.isLt) h with hl | ⟨_, hr⟩
          · change (stp[t1.val]'(hStpLen.symm ▸ t1.isLt)).off < (stp[t2.val]'(hStpLen.symm ▸ t2.isLt)).off at hl; omega
          · change (stp[t1.val]'(hStpLen.symm ▸ t1.isLt)).r < (stp[t2.val]'(hStpLen.symm ▸ t2.isLt)).r at hr; omega
        · rcases hMono t2.val t1.val (hStpLen.symm ▸ t2.isLt) (hStpLen.symm ▸ t1.isLt) h with hl | ⟨_, hr⟩
          · change (stp[t2.val]'(hStpLen.symm ▸ t2.isLt)).off < (stp[t1.val]'(hStpLen.symm ▸ t1.isLt)).off at hl; omega
          · change (stp[t2.val]'(hStpLen.symm ▸ t2.isLt)).r < (stp[t1.val]'(hStpLen.symm ▸ t1.isLt)).r at hr; omega)
      have hLeF : s ≤ (dr.stAt (offFn 0)).ddsF.length := by
        simpa using Fintype.card_le_of_injective _ hInjR
      have hLeV : (dr.stAt (offFn 0)).ddsV.length ≤ d := by
        rw [← List.toFinset_card_of_nodup (ddsV_nodup (dr.hS _) _), ← hd, ← DeepSites_card]
        exact Finset.card_le_card fun z hz => (dr.stAt (offFn 0)).ddsV_mem z (List.mem_toFinset.mp hz)
      have := (dr.stAt (offFn 0)).hLen; omega
    obtain ⟨tL, htL, hSOff0, hSOffLt, hSOffM, hPosL, hZeroAfter, hGLen0, hGSum, hTakeMod, hGPos, hNoHit⟩ :=
      cyclic_gap_shape hsP hKP sh hSh offFn hOffLt hOffMono h0LtLast
    let p0 := offFn sh
    let sOff k := (offFn ((sh + k) % s) + Kp - p0) % Kp
    let g := (List.range s).map fun k =>
      if sOff ((k + 1) % s) == sOff k then 0
      else if sOff k < sOff ((k + 1) % s) then sOff ((k + 1) % s) - sOff k
      else Kp - sOff k
    have hp0Lt : p0 < Kp := hOffLt sh hSh
    have hGLen : g.length = T.length := hGLen0.trans hTL.symm
    have hOffEq (k : Nat) : (p0 + sOff k) % Kp = (stAt k).off := by
      dsimp [sOff, stAt, offFn]; simp only [Nat.mod_mod, Nat.add_mod_mod]
      have hLt : (stp[(sh + k) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)).off < Kp :=
        hCLen ▸ (stp[(sh + k) % s]'_).hoffLt
      rw [show p0 + ((stp[(sh + k) % s]'_).off + Kp - p0) = (stp[(sh + k) % s]'_).off + Kp by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
    have hGPosR (k : Nat) (hk : k < s) :
        0 < g.getD k 0 ↔ (stAt k).r + 1 = (dr.stAt (stAt k).off).ddsF.length := by
      have hNE : 0 < g.getD k 0 ↔ sOff k ≠ sOff ((k + 1) % s) := by
        rw [hGPos k hk]
        constructor
        · rintro (hkE | h)
          · have hN0 : sOff ((tL + 1) % s) = 0 := by
              by_cases c : tL + 1 < s
              · rw [Nat.mod_eq_of_lt c]; exact hZeroAfter _ (by omega) c
              · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
            rw [hkE, hN0]; exact ne_of_gt hPosL
          · exact ne_of_lt h
        · intro hne; by_cases c : k < tL
          · exact Or.inr (lt_of_le_of_ne (by simpa only [Nat.mod_eq_of_lt (by omega : k + 1 < s)] using hSOffM k c) hne)
          · by_cases ce : k = tL
            · exact Or.inl ce
            · exfalso; have h1 := hZeroAfter k (by omega) hk
              have h2 : sOff ((k + 1) % s) = 0 := by
                by_cases c2 : k + 1 < s
                · rw [Nat.mod_eq_of_lt c2]; exact hZeroAfter _ (by omega) c2
                · rw [show k + 1 = s by omega, Nat.mod_self]; exact hSOff0
              exact hne (h1.trans h2.symm)
      rw [hNE]
      have hSt1 : stAt k = stp[(sh + k) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP) := rfl
      have hSt2 : stAt ((k + 1) % s) = stp[((sh + k) % s + 1) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP) := by
        dsimp [stAt]; congr 1; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
      have hOffNe : sOff k ≠ sOff ((k + 1) % s) ↔ (stAt k).off ≠ (stAt ((k + 1) % s)).off :=
        ⟨fun h e => h (by rw [show sOff k = ((stAt k).off + Kp - p0) % Kp by simp [sOff, stAt, offFn],
                              show sOff ((k + 1) % s) = ((stAt ((k + 1) % s)).off + Kp - p0) % Kp by simp [sOff, stAt, offFn], e]),
         fun h e => h (by rw [← hOffEq k, ← hOffEq ((k + 1) % s), e])⟩
      rw [hOffNe]
      constructor
      · intro hOffN; by_contra hNotEnd
        have hrL : (stAt k).r + 1 < (dr.stAt (stAt k).off).ddsF.length := by
          have := (stAt k).hrLt; change (stAt k).r < (dr.stAt (stAt k).off).ddsF.length at this; omega
        obtain ⟨t', ht', hO', hR'⟩ := hCov (stAt k).off (stAt k).hoffLt ((stAt k).r + 1) hrL
        have hTlt : (sh + k) % s < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
        have hLT := hLexLt hTlt ht' (Or.inr ⟨hO'.symm, by rw [hR']; exact Nat.lt_succ_self _⟩)
        have hW : (sh + k) % s + 1 < s := by have := ht'.trans_eq hStpLen; omega
        have hEqT : t' = ((sh + k) % s + 1) % s := by
          rw [Nat.mod_eq_of_lt hW]; by_contra hn
          have hS1 : (sh + k) % s + 1 < stp.length := hW.trans_eq hStpLen.symm
          rcases hMono _ _ hTlt hS1 (by omega) with a1 | ⟨a1, a2⟩ <;>
            rcases hMono _ _ hS1 ht' (by omega) with b1 | ⟨b1, b2⟩
          · change (stp[(sh + k) % s]'hTlt).off < (stp[(sh + k) % s + 1]'hS1).off at a1
            change (stp[(sh + k) % s + 1]'hS1).off < (stp[t']'ht').off at b1
            rw [hO'] at b1; exact absurd (lt_trans a1 b1) (Nat.lt_irrefl _)
          · change (stp[(sh + k) % s]'hTlt).off < (stp[(sh + k) % s + 1]'hS1).off at a1
            change (stp[(sh + k) % s + 1]'hS1).off = (stp[t']'ht').off at b1
            rw [hO'] at b1; exact absurd (b1 ▸ a1) (Nat.lt_irrefl _)
          · change (stp[(sh + k) % s]'hTlt).off = (stp[(sh + k) % s + 1]'hS1).off at a1
            change (stp[(sh + k) % s + 1]'hS1).off < (stp[t']'ht').off at b1
            rw [hO'] at b1; exact absurd (a1 ▸ b1) (Nat.lt_irrefl _)
          · change (stp[(sh + k) % s]'hTlt).r < (stp[(sh + k) % s + 1]'hS1).r at a2
            change (stp[(sh + k) % s + 1]'hS1).r < (stp[t']'ht').r at b2
            have hR1 : (stp[t']'ht').r = (stp[(sh + k) % s]'hTlt).r + 1 := hR'
            exact absurd (lt_trans a2 b2) (by omega)
        exact hOffN (by rw [hSt2]; exact hO'.symm.trans (congrArg CycleDDSStep.off (by congr 1)))
      · intro hEnd hSame
        let tR := (sh + k) % s; let tN := (tR + 1) % s
        have htR : tR < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
        have htN : tN < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
        have hE1 : (stp[tR]'htR).off = (stp[tN]'htN).off := by
          simpa [hSt1, hSt2, tR, tN] using hSame
        by_cases hW : tR + 1 < s
        · have htNv : tN = tR + 1 := Nat.mod_eq_of_lt hW
          have hRL := ((hMono tR tN htR htN (by omega)).resolve_left (by change ¬(stp[tR]'htR).off < (stp[tN]'htN).off; omega)).2
          have hQ := (stp[tN]'htN).hrLt
          have hFL : (dr.stAt (stp[tR]'htR).off).ddsF.length = (dr.stAt (stp[tN]'htN).off).ddsF.length :=
            stD_val dr (congrArg dr.fin hE1) (fun _ x => x.ddsF.length)
          change (stp[tR]'htR).r + 1 = (dr.stAt (stp[tR]'htR).off).ddsF.length at hEnd
          change (stp[tN]'htN).r < (dr.stAt (stp[tN]'htN).off).ddsF.length at hQ
          change (stp[tR]'htR).r < (stp[tN]'htN).r at hRL
          omega
        · have hR0 : tR = s - 1 := by have := Nat.mod_lt (sh + k) hsP; omega
          have hN0 : tN = 0 := by dsimp [tN]; rw [hR0, show s - 1 + 1 = s by omega, Nat.mod_self]
          have h0E : offFn 0 = offFn (s - 1) := by
            simpa [offFn, hR0, hN0, Nat.mod_eq_of_lt (show s - 1 < s by omega)] using hE1.symm
          omega
    have hGapZero (k : Nat) (hk : k < s) (j : Nat) (hj1 : 0 < j) (hj2 : j < g.getD k 0) :
        (dr.stAt ((stAt k).off + j)).ddsF.length = 0 := by
      by_contra hNZ
      obtain ⟨t', ht', hO', _⟩ := hCov (((stAt k).off + j) % dr.C.length) (Nat.mod_lt _ dr.C.length_pos) 0
        (by rw [stD_val dr (dr.fin_eq (Nat.mod_mod _ _)) (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hNZ)
      let m := (t' + s - sh) % s
      have hmLt : m < s := Nat.mod_lt _ hsP
      have hMod : (sh + m) % s = t' := by
        dsimp [m]; rw [Nat.add_mod_mod, show sh + (t' + s - sh) = t' + s by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (ht'.trans_eq hStpLen)]
      have hHit : sOff m = (sOff k + j) % Kp := by
        dsimp [sOff, offFn]; simp only [Nat.mod_mod]
        have hOm : (stp[t']'ht').off = ((stAt k).off + j) % Kp := by rw [hO', hCLen]
        have hS1 : (stp[(sh + m) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)).off = ((stAt k).off + j) % Kp := by
          simpa only [hMod] using hOm
        rw [hS1, Nat.mod_add_mod, ← hOffEq k, Nat.mod_add_mod]
        exact mod_add_cancel' (Nat.mod_lt _ hKP) (Nat.mod_lt _ hKP) (by
          have h1 : (p0 + sOff k + j) % Kp < Kp := Nat.mod_lt _ hKP
          have h2 : (p0 + sOff k) % Kp < Kp := Nat.mod_lt _ hKP
          rw [Nat.add_mod_mod, show p0 + ((p0 + sOff k + j) % Kp + Kp - p0) =
                (p0 + sOff k + j) % Kp + Kp by omega,
              Nat.add_mod_right, Nat.mod_mod,
              Nat.add_mod_mod, show p0 + ((p0 + sOff k) % Kp + Kp - p0 + j) =
                ((p0 + sOff k) % Kp + j) + Kp by omega,
              Nat.add_mod_right, Nat.mod_add_mod])
      exact hNoHit k hk j hj1 hj2 m hmLt hHit
    have hR0 (k : Nat) (hk : k < s) (hNe : sOff ((k + s - 1) % s) ≠ sOff k) : (stAt k).r = 0 := by
      let t := (sh + k) % s; let tP := (sh + (k + s - 1) % s) % s
      have htS : t < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
      have htPS : tP < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
      have htP_eq : tP = (t + s - 1) % s := by
        dsimp [tP, t]; rw [Nat.add_mod_mod, show (sh + k) % s + s - 1 = (sh + k) % s + (s - 1) by omega,
          Nat.mod_add_mod, show sh + (k + s - 1) = sh + k + (s - 1) by omega]
      have hOffNe : (stp[tP]'htPS).off ≠ (stp[t]'htS).off := fun hE => hNe (by
        dsimp [sOff, offFn]; simp only [Nat.mod_mod]
        have h1 : (stp[(sh + (k + s - 1) % s) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)).off = (stp[tP]'htPS).off := rfl
        have h2 : (stp[(sh + k) % s]'(by rw [hStpLen]; exact Nat.mod_lt _ hsP)).off = (stp[t]'htS).off := rfl
        rw [h1, h2, hE])
      by_contra hRne
      obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[t]'htS).off (stp[t]'htS).hoffLt ((stp[t]'htS).r - 1)
        (Nat.lt_of_lt_of_le (by change (stp[t]'htS).r ≠ 0 at hRne; omega) (stp[t]'htS).hrLt.le)
      have ht't := hLexLt ht' htS (Or.inr ⟨hO', by change (stp[t]'htS).r ≠ 0 at hRne; omega⟩)
      by_cases ht0 : t = 0; · omega
      · have htPv : tP = t - 1 := by
          rw [htP_eq, show t + s - 1 = (t - 1) + s by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := Nat.mod_lt (sh + k) hsP; omega)]
        rcases eq_or_lt_of_le (show t' ≤ tP by omega) with rfl | hLt; · exact hOffNe hO'
        rcases hMono t' tP ht' htPS hLt with h1 | ⟨h1, _⟩ <;>
          rcases hMono tP t htPS htS (by omega) with h2 | ⟨h2, _⟩
        · change (stp[t']'ht').off < (stp[tP]'htPS).off at h1
          change (stp[tP]'htPS).off < (stp[t]'htS).off at h2; omega
        · change (stp[t']'ht').off < (stp[tP]'htPS).off at h1
          change (stp[tP]'htPS).off = (stp[t]'htS).off at h2; omega
        · change (stp[t']'ht').off = (stp[tP]'htPS).off at h1
          change (stp[tP]'htPS).off < (stp[t]'htS).off at h2; omega
        · change (stp[t']'ht').off = (stp[tP]'htPS).off at h1
          change (stp[tP]'htPS).off = (stp[t]'htS).off at h2; omega
    have hRSucc (k : Nat) (hk : k < s) (hEq : sOff k = sOff ((k + 1) % s)) :
        (stAt ((k + 1) % s)).r = (stAt k).r + 1 := by
      let t := (sh + k) % s; let tN := (sh + (k + 1) % s) % s
      have htS : t < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
      have htNS : tN < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
      have hOE : (stp[t]'htS).off = (stp[tN]'htNS).off := by
        simpa [stAt, t, tN] using (by rw [← hOffEq k, ← hOffEq ((k + 1) % s), hEq] : (stAt k).off = (stAt ((k + 1) % s)).off)
      have htN_eq : tN = (t + 1) % s := by dsimp [tN, t]; rw [Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_assoc]
      have htW : t + 1 < s := by
        by_contra hGe; have htE : t = s - 1 := by have := Nat.mod_lt (sh + k) hsP; omega
        have htN0 : tN = 0 := by rw [htN_eq, htE, show s - 1 + 1 = s by omega, Nat.mod_self]
        have : offFn 0 = offFn (s - 1) := by
          simpa [offFn, htE, htN0, Nat.mod_eq_of_lt (show s - 1 < s by omega)] using hOE.symm
        omega
      have htNv : tN = t + 1 := by rw [htN_eq, Nat.mod_eq_of_lt htW]
      have hRlt := ((hMono t tN htS htNS (by omega)).resolve_left (by
        change ¬(stp[t]'htS).off < (stp[tN]'htNS).off; rw [hOE]; exact Nat.lt_irrefl _)).2
      by_contra hNe
      have hrL : (stp[t]'htS).r + 1 < (dr.stAt (stp[t]'htS).off).ddsF.length := by
        have hQ := (stp[tN]'htNS).hrLt
        have hFL := stD_val dr (congrArg dr.fin hOE) (fun _ x => x.ddsF.length)
        change (stp[tN]'htNS).r < (dr.stAt (stp[tN]'htNS).off).ddsF.length at hQ
        rw [← hFL] at hQ
        change (stp[tN]'htNS).r ≠ (stp[t]'htS).r + 1 at hNe
        change (stp[t]'htS).r < (stp[tN]'htNS).r at hRlt
        exact lt_of_lt_of_le (lt_of_le_of_ne (Nat.succ_le_of_lt hRlt) (Ne.symm hNe)) hQ.le
      obtain ⟨t', ht', hO', hR'⟩ := hCov (stp[t]'htS).off (stp[t]'htS).hoffLt ((stp[t]'htS).r + 1) hrL
      have hLt1 := hLexLt htS ht' (Or.inr ⟨hO'.symm, by omega⟩)
      have hLt2 := hLexLt ht' htNS (Or.inr ⟨hO'.trans hOE, by
        rw [hR']; change (stp[tN]'htNS).r ≠ (stp[t]'htS).r + 1 at hNe
        change (stp[t]'htS).r < (stp[tN]'htNS).r at hRlt; omega⟩)
      omega
    have hRunNoDup (k : Nat) (hk : k < s) (m : Nat) (hm : m ≤ (stAt k).r) (j : Nat) (hj : j < s)
        (hJO : sOff j = sOff k) (hJR : (stAt j).r = m) : T.getD j 0 ≠ T.getD ((k + 1) % s) 0 := fun hEq => by
      have hZ := (hUAt j hj).trans ((congrArg zOf hEq).trans (hVAt k hk).symm)
      have hOE : (stAt j).off = (stAt k).off := by rw [← hOffEq j, ← hOffEq k, hJO]
      have hrK : (stAt k).r < (dr.stAt (stAt k).off).ddsF.length := (stAt k).hrLt
      have hIdxE := (List.Nodup.getElem_inj_iff (ddsV_nodup (dr.hS _) (dr.stAt (stAt k).off))).mp
        ((hStepU (stAt j) hOE hJR (by omega)).symm.trans (hZ.trans (hStepV (stAt k) rfl rfl hrK)))
      omega
    -- Verify `compRunNodup`, `siteDegree` equality, `noAdj44`, `no477`, hence `evalWalkComp = some ch`.
    have hFindEx : ((List.range s).find? fun t => 0 < g.getD ((t + s - 1) % s) 0).isSome = true := by
      rw [List.find?_isSome]; refine ⟨(tL + 1) % s, List.mem_range.mpr (Nat.mod_lt _ hsP), decide_eq_true ?_⟩
      have hPS : ((tL + 1) % s + s - 1) % s = tL := by
        rw [show (tL + 1) % s + s - 1 = (tL + 1) % s + (s - 1) by omega, Nat.mod_add_mod,
            show tL + 1 + (s - 1) = tL + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt htL]
      rw [hPS]; exact (hGPos tL htL).mpr (Or.inl rfl)
    obtain ⟨t0, ht0Eq⟩ := Option.isSome_iff_exists.mp hFindEx
    have ht0Lt := List.mem_range.mp (List.mem_of_find?_eq_some ht0Eq)
    have hR0_t0 : (stAt t0).r = 0 := hR0 t0 ht0Lt (by
      have hG : 0 < g.getD ((t0 + s - 1) % s) 0 := by
        have h := (List.find?_eq_some_iff_append.mp ht0Eq).1
        exact of_decide_eq_true h
      have hNE := (hGPosR ((t0 + s - 1) % s) (Nat.mod_lt _ hsP)).mp hG
      intro hE; have h1 : (stAt ((t0 + s - 1) % s)).off = (stAt t0).off := by
        rw [← hOffEq _, ← hOffEq t0, hE]
      have hPR := (hGPosR ((t0 + s - 1) % s) (Nat.mod_lt _ hsP)).mpr hNE
      -- Direct: `sOff ((t0 + s - 1) % s) = sOff t0` contradicts `0 < g[(t0 + s - 1) % s]`.
      have hP := (hGPos ((t0 + s - 1) % s) (Nat.mod_lt _ hsP)).mp hG
      have hS1 : ((t0 + s - 1) % s + 1) % s = t0 := by
        rw [Nat.mod_add_mod, show t0 + s - 1 + 1 = t0 + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht0Lt]
      rw [hS1] at hP
      have hE' : (offFn ((sh + (t0 + s - 1) % s) % s) + Kp - offFn sh) % Kp =
          (offFn ((sh + t0) % s) + Kp - offFn sh) % Kp := hE
      rcases hP with hTL | hLt
      · rw [hTL] at hE; have hN0 : sOff t0 = 0 := by
          rw [← hS1, hTL]
          by_cases c : tL + 1 < s; · rw [Nat.mod_eq_of_lt c]; exact hZeroAfter _ (by omega) c
          · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
        exact absurd (hE.trans hN0) (ne_of_gt hPosL)
      · exact absurd hE' (ne_of_lt hLt))
    have hRunTrue : compRunNodup T g t0 = true := by
      unfold compRunNodup; simp only [hTL]
      let sFn (st : Bool × List Nat) (off : Nat) : Bool × List Nat :=
        let t := (t0 + off) % s; let v := T.getD ((t + 1) % s) 0
        (st.1 && !st.2.contains v, if 0 < g.getD t 0 && off + 1 < s then [v] else v :: st.2)
      have hInv : ∀ k ≤ s, let st := (List.range k).foldl sFn (true, [T.getD t0 0])
          st.1 = true ∧ (k < s → ∀ x ∈ st.2, ∃ m ≤ (stAt ((t0 + k) % s)).r,
            ∃ j < s, sOff j = sOff ((t0 + k) % s) ∧ (stAt j).r = m ∧ x = T.getD j 0) := fun k => by
        induction k with
        | zero => intro _; exact ⟨rfl, fun _ x hx => by
            simp at hx; exact ⟨0, Nat.zero_le _, t0, ht0Lt, by simp [Nat.mod_eq_of_lt ht0Lt], hR0_t0, by simp [hx]⟩⟩
        | succ m ih =>
          intro hm; obtain ⟨hOk, hRun⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set st := (List.range m).foldl sFn (true, [T.getD t0 0]); set t := (t0 + m) % s
          have htLt := Nat.mod_lt (t0 + m) hsP
          have hSE : (t + 1) % s = (t0 + (m + 1)) % s := by dsimp [t]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hNotIn : st.2.contains (T.getD ((t + 1) % s) 0) = false := Bool.eq_false_iff.mpr fun hC =>
            let ⟨mr, hmr, j, hjL, hjO, hjR, hjX⟩ := hRun (by omega) _ (List.contains_iff_mem.mp hC)
            hRunNoDup t htLt mr hmr j hjL hjO hjR hjX.symm
          refine ⟨by dsimp [sFn]; rw [hOk, hNotIn]; rfl, fun hmL x hx => ?_⟩
          have hStEq : (sFn st m).2 = if 0 < g.getD t 0 && m + 1 < s
              then [T.getD ((t0 + (m + 1)) % s) 0] else T.getD ((t0 + (m + 1)) % s) 0 :: st.2 := by
            change (if 0 < g.getD ((t0 + m) % s) 0 && m + 1 < s then [T.getD (((t0 + m) % s + 1) % s) 0]
              else T.getD (((t0 + m) % s + 1) % s) 0 :: st.2) = _
            rw [show (t0 + m) % s = t from rfl, hSE]
          by_cases hgP : 0 < g.getD t 0
          · rw [hStEq, ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true hgP, decide_eq_true hmL⟩)] at hx
            have hRN0 := hR0 ((t + 1) % s) (Nat.mod_lt _ hsP) (by
              have hP := (hGPos t htLt).mp hgP
              have hS1 : ((t + 1) % s + s - 1) % s = t := by
                rw [show (t + 1) % s + s - 1 = (t + 1) % s + (s - 1) by omega, Nat.mod_add_mod,
                    show t + 1 + (s - 1) = t + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt htLt]
              rw [hS1]; rcases hP with hTL | hLt
              · rw [hTL]; have hN0 : sOff ((tL + 1) % s) = 0 := by
                  by_cases c : tL + 1 < s
                  · rw [Nat.mod_eq_of_lt c]; exact hZeroAfter _ (by omega) c
                  · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
                rw [hN0]; exact ne_of_gt hPosL
              · exact ne_of_lt hLt)
            rw [hSE] at hRN0; exact ⟨0, by rw [hRN0], _, Nat.mod_lt _ hsP, rfl, hRN0, List.mem_singleton.mp hx⟩
          · rw [hStEq, ite_eq_right (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hgP h.1)] at hx
            have hOE : sOff t = sOff ((t + 1) % s) := by
              by_contra hne; apply hgP; rw [hGPos t htLt]
              by_cases c : t < tL
              · exact Or.inr (lt_of_le_of_ne (by simpa [Nat.mod_eq_of_lt (by omega : t + 1 < s)] using hSOffM t c)
                  (by simpa [Nat.mod_eq_of_lt (by omega : t + 1 < s)] using hne))
              · by_cases ce : t = tL; · exact Or.inl ce
                · exfalso; have h1 := hZeroAfter t (by omega) htLt
                  have h2 : sOff ((t + 1) % s) = 0 := by
                    by_cases c2 : t + 1 < s; · rw [Nat.mod_eq_of_lt c2]; exact hZeroAfter _ (by omega) c2
                    · rw [show t + 1 = s by omega, Nat.mod_self]; exact hSOff0
                  exact hne (h1.trans h2.symm)
            have hRN := hRSucc t htLt hOE; rw [hSE] at hOE hRN
            rcases List.mem_cons.mp hx with rfl | hxO
            · exact ⟨(stAt t).r + 1, by rw [hRN], _, Nat.mod_lt _ hsP, rfl, hRN, rfl⟩
            · obtain ⟨mr, hmr, j, hjL, hjO, hjR, hjX⟩ := hRun (by omega) x hxO
              exact ⟨mr, by rw [hRN]; omega, j, hjL, hjO.trans hOE, hjR, hjX⟩
      exact (hInv s le_rfl).1
    have hSeesEq (v : Nat) (hv : v < d) :
        ((List.range Kp).filter (compShellSees T g Kp v)).length = shellNeighborDegree D (zOf v) := by
      have hImg := deep_shell_neighbors_eq_ddsV_image D hT hm30 dr.C dr.hImgDS dr.st dr.hNext dr.hPrev (hZMem v hv)
      unfold shellNeighborDegree; rw [hImg, Finset.card_image_of_injective _ dr.C.vertex_injective]
      have hIff (i : Nat) (hi : i < Kp) : compShellSees T g Kp v i = true ↔ zOf v ∈ (dr.stAt (p0 + i)).ddsV := by
        let idxI := dr.fin (p0 + i)
        constructor
        · intro hSe; unfold compShellSees at hSe
          simp only [hTL, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hSe
          obtain ⟨t, ht, hCase⟩ := hSe
          rw [compPos_eq_take_sum, hTakeMod t ht] at hCase
          rcases hCase with ⟨hPi, hUV⟩ | ⟨hVv, step, hSt, hStP, hStI⟩
          · refine (stD_val dr (show dr.fin (p0 + i) = dr.fin (stAt t).off from Fin.ext (by
                dsimp only [RingD.fin]; rw [Nat.zero_add, Nat.zero_add, hCLen, ← hOffEq t]; dsimp only [sOff] at hPi ⊢; rw [hPi, Nat.mod_mod])) (fun _ x => zOf v ∈ x.ddsV)) ▸ ?_
            rcases hUV with h1 | h2
            · rw [show zOf v = (stAt t).u from ((hUAt t ht).trans (congrArg zOf h1)).symm]
              exact List.getElem_mem (cycleDDSStep_idx_lt (stAt t)).1
            · rw [show zOf v = (stAt t).v from ((hVAt t ht).trans (congrArg zOf h2)).symm]
              exact List.getElem_mem (cycleDDSStep_idx_lt (stAt t)).2
          · have hREnd := (hGPosR t ht).mp (by omega)
            have hEnd : ((stAt t).off + step) % dr.C.length = idxI.val := by
              dsimp only [idxI, RingD.fin]; rw [Nat.zero_add, hCLen, ← hOffEq t, Nat.mod_add_mod,
                Nat.add_assoc, ← Nat.add_mod_mod p0 (sOff t + step), hStI]
            have hFinEnd : dr.fin ((stAt t).off + step) = idxI :=
              Fin.ext (by dsimp only [RingD.fin]; rw [Nat.zero_add, hEnd])
            have hCh := (zero_chain_vRL' dr (stAt t).off step
              (fun j hj1 hj2 => hGapZero t ht j hj1 (by omega)) (of_decide_eq_true hStP)).trans
              (stD_val dr hFinEnd (fun _ x => x.vL))
            have hVeq : zOf v = (dr.st idxI).vL := by
              rw [show zOf v = (stAt t).v from ((hVAt t ht).trans (congrArg zOf hVv)).symm,
                  hStepVR (stAt t) rfl hREnd, hCh]
            rw [hVeq]; have hh := (dr.st idxI).ddsV_head; have hpV : 0 < (dr.st idxI).ddsV.length := by rw [(dr.st idxI).hLen]; exact Nat.zero_lt_succ _
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpV] at hh
            rw [← Option.some.inj hh]; exact List.getElem_mem hpV
        · intro hzIn; unfold compShellSees
          simp only [hTL, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          by_cases h0 : (dr.st idxI).ddsF.length = 0
          · have hzL : zOf v = (dr.st idxI).vL := by
              obtain ⟨r, hr, hRE⟩ := List.getElem_of_mem hzIn
              have hr0 : r = 0 := by have hL := (dr.st idxI).hLen; rw [h0] at hL; rw [hL] at hr; omega
              have hr' : 0 < (dr.st idxI).ddsV.length := hr0 ▸ hr
              have hh := (dr.st idxI).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hr'] at hh
              exact hRE.symm.trans ((by congr 1 : (dr.st idxI).ddsV[r]'hr = (dr.st idxI).ddsV[0]'hr').trans (Option.some.inj hh))
            have hEx : ∃ k : Nat, 0 < k ∧ 0 < (dr.stAt (idxI.val + (dr.C.length - k % dr.C.length))).ddsF.length := by
              have hp := stp[0]'(hStpLen.symm ▸ hsP)
              let k0 := (idxI.val + dr.C.length - hp.off) % dr.C.length
              refine ⟨if k0 = 0 then dr.C.length else k0, by
                split_ifs with hz
                · exact dr.C.length_pos
                · exact Nat.pos_of_ne_zero hz, ?_⟩
              have hM : (if k0 = 0 then dr.C.length else k0) % dr.C.length = k0 := by
                split_ifs with hz; · simp [hz]
                · exact Nat.mod_eq_of_lt (Nat.mod_lt _ dr.C.length_pos)
              rw [hM]
              have hE : dr.fin (idxI.val + (dr.C.length - k0)) = dr.fin hp.off := by
                apply Fin.ext; dsimp [RingD.fin, k0]; rw [Nat.zero_add, Nat.zero_add]
                have := hp.hoffLt; have := idxI.isLt
                by_cases hle : hp.off ≤ idxI.val
                · have hk : (idxI.val + dr.C.length - hp.off) % dr.C.length = idxI.val - hp.off := by
                    rw [show idxI.val + dr.C.length - hp.off = (idxI.val - hp.off) + dr.C.length by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hk, show idxI.val + (dr.C.length - (idxI.val - hp.off)) = hp.off + dr.C.length by omega, Nat.add_mod_right]
                · have hk : (idxI.val + dr.C.length - hp.off) % dr.C.length = idxI.val + dr.C.length - hp.off :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [hk, show idxI.val + (dr.C.length - (idxI.val + dr.C.length - hp.off)) = hp.off by omega]
              rw [stD_val dr hE (fun _ x => x.ddsF.length)]
              exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp.hrLt
            let kM := Nat.find hEx; have ⟨hkP, hkNZ⟩ := Nat.find_spec hEx
            have hkLe : kM ≤ dr.C.length := by
              by_contra hGt; have hp := stp[0]'(hStpLen.symm ▸ hsP)
              let k0 := (idxI.val + dr.C.length - hp.off) % dr.C.length
              let k1 := if k0 = 0 then dr.C.length else k0
              have hk1Le : k1 ≤ dr.C.length := by dsimp [k1]; split_ifs <;> [exact le_rfl; exact (Nat.mod_lt _ dr.C.length_pos).le]
              exact Nat.find_min hEx (lt_of_le_of_lt hk1Le (by omega)) ⟨by dsimp [k1]; split_ifs <;> omega, by
                have hM : k1 % dr.C.length = k0 := by
                  dsimp [k1]; split_ifs with hz; · simp [hz]
                  · exact Nat.mod_eq_of_lt (Nat.mod_lt _ dr.C.length_pos)
                rw [hM]; have hE : dr.fin (idxI.val + (dr.C.length - k0)) = dr.fin hp.off := by
                  apply Fin.ext; dsimp [RingD.fin, k0]; rw [Nat.zero_add, Nat.zero_add]
                  have := hp.hoffLt; have := idxI.isLt
                  by_cases hle : hp.off ≤ idxI.val
                  · have hk : (idxI.val + dr.C.length - hp.off) % dr.C.length = idxI.val - hp.off := by
                      rw [show idxI.val + dr.C.length - hp.off = (idxI.val - hp.off) + dr.C.length by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hk, show idxI.val + (dr.C.length - (idxI.val - hp.off)) = hp.off + dr.C.length by omega, Nat.add_mod_right]
                  · have hk : (idxI.val + dr.C.length - hp.off) % dr.C.length = idxI.val + dr.C.length - hp.off :=
                      Nat.mod_eq_of_lt (by omega)
                    rw [hk, show idxI.val + (dr.C.length - (idxI.val + dr.C.length - hp.off)) = hp.off by omega]
                rw [stD_val dr hE (fun _ x => x.ddsF.length)]
                exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp.hrLt⟩
            have hKMod : kM % dr.C.length = if kM = dr.C.length then 0 else kM := by
              split_ifs with he; · rw [he, Nat.mod_self]
              · exact Nat.mod_eq_of_lt (by omega)
            let a := (idxI.val + (dr.C.length - kM % dr.C.length)) % dr.C.length
            have hPosA : 0 < (dr.stAt a).ddsF.length := by
              have hE : dr.fin a = dr.fin (idxI.val + (dr.C.length - kM % dr.C.length)) := dr.fin_eq (Nat.mod_mod _ _)
              rw [stD_val dr hE (fun _ x => x.ddsF.length)]; exact hkNZ
            have hMin (j) (h1 : 0 < j) (h2 : j < kM) : (dr.stAt (a + j)).ddsF.length = 0 := by
              by_contra hnz
              have hE : dr.fin (idxI.val + (dr.C.length - (kM - j) % dr.C.length)) = dr.fin (a + j) := by
                apply Fin.ext; dsimp [RingD.fin, a]; rw [Nat.zero_add, Nat.zero_add]
                rw [Nat.mod_add_mod, Nat.mod_eq_of_lt (show kM - j < dr.C.length by omega), hKMod]
                split_ifs with he
                · rw [he, Nat.sub_zero, Nat.add_mod_right, Nat.mod_add_mod,
                      show (0 + (p0 + i)) + (dr.C.length - (dr.C.length - j)) = (0 + (p0 + i)) + j by omega]
                  dsimp only [idxI, RingD.fin]; rw [Nat.mod_add_mod]
                · rw [← Nat.mod_add_mod (0 + (p0 + i)) dr.C.length (dr.C.length - (kM - j)),
                      show (0 + (p0 + i)) % dr.C.length = idxI.val from rfl,
                      Nat.mod_add_mod (idxI.val + (dr.C.length - kM)) dr.C.length j]
                  exact congrArg (· % dr.C.length) (by
                    have h1 : kM ≤ dr.C.length := hkLe
                    have h2 : j < kM := h2
                    omega)
              exact Nat.find_min hEx (by omega : kM - j < kM) ⟨by omega, by rw [stD_val dr hE (fun _ x => x.ddsF.length)]; exact Nat.pos_of_ne_zero hnz⟩
            have hEndA : dr.fin (a + kM) = idxI := by
              apply Fin.ext; dsimp [RingD.fin, a]; rw [Nat.zero_add, Nat.mod_add_mod, hKMod]
              split_ifs with he
              · rw [he, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt idxI.isLt]
              · rw [show idxI.val + (dr.C.length - kM) + kM = idxI.val + dr.C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt idxI.isLt]
            have hVL := (zero_chain_vRL' dr a kM hMin hkP).trans (stD_val dr hEndA (fun _ x => x.vL))
            obtain ⟨tRaw, htRaw, hA_off, hR_t⟩ := hCov a (Nat.mod_lt _ dr.C.length_pos) ((dr.stAt a).ddsF.length - 1) (by omega)
            let t := (tRaw + s - sh) % s; have htLt : t < s := Nat.mod_lt _ hsP
            have hModT : (sh + t) % s = tRaw := by
              dsimp [t]; rw [Nat.add_mod_mod, show sh + (tRaw + s - sh) = tRaw + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (htRaw.trans_eq hStpLen)]
            have hStOff : (stAt t).off = a := by simpa [stAt, hModT] using hA_off
            have hStR : (stAt t).r = (dr.stAt a).ddsF.length - 1 := by simpa [stAt, hModT] using hR_t
            have hVt : (stAt t).v = zOf v := by
              rw [hzL, ← hVL]; exact hStepVR (stAt t) hStOff (by rw [hStR]; omega)
            have hKM_lt : kM < g.getD t 0 := by
              by_contra hGe; push Not at hGe
              have hGpos := (hGPosR t htLt).mpr (by rw [hStOff, hStR]; omega)
              have hGPos' := (hGPos t htLt).mp hGpos
              have hHitVal : (sOff t + g.getD t 0) % Kp = sOff ((t + 1) % s) := by
                have hGV : g.getD t 0 = if t < tL then sOff (t + 1) - sOff t else if t = tL then Kp - sOff tL else 0 := by
                  rw [getD0 (by rw [hGLen, hTL]; exact htLt)]; simp only [g, List.getElem_map, List.getElem_range]
                  by_cases c1 : t < tL
                  · rw [ite_eq_left c1, Nat.mod_eq_of_lt (by omega : t + 1 < s)]; have hM : sOff t ≤ sOff (t + 1) := by simpa only [Nat.mod_eq_of_lt (by omega : t + 1 < s)] using hSOffM t c1
                    by_cases ce : sOff (t + 1) = sOff t
                    · rw [ite_eq_left (beq_iff_eq.mpr ce)]; omega
                    · have hLtS : sOff t < sOff (t + 1) := lt_of_le_of_ne hM (Ne.symm ce)
                      rw [ite_eq_right (by rw [beq_iff_eq]; exact ce), ite_eq_left hLtS]
                  · by_cases c2 : t = tL
                    · rw [c2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
                      have hN0 : sOff ((tL + 1) % s) = 0 := by
                        by_cases h1 : tL + 1 < s
                        · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter _ (by omega) h1
                        · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
                      rw [hN0]; simp [show ¬(0 = sOff tL) by exact ne_of_lt hPosL, show ¬(sOff tL < 0) by exact Nat.not_lt_zero _]
                    · exfalso; rcases hGPos' with htE | hlt
                      · exact c2 htE
                      · have hZ0 : (offFn ((sh + t) % s) + Kp - offFn sh) % Kp = 0 := hZeroAfter t (by omega) htLt
                        have hN0 : (offFn ((sh + (t + 1) % s) % s) + Kp - offFn sh) % Kp = 0 := by
                          by_cases h1 : t + 1 < s
                          · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter _ (by omega) h1
                          · rw [show t + 1 = s by omega, Nat.mod_self]; exact hSOff0
                        change (offFn ((sh + t) % s) + Kp - offFn sh) % Kp < (offFn ((sh + (t + 1) % s) % s) + Kp - offFn sh) % Kp at hlt
                        rw [hZ0, hN0] at hlt; exact Nat.lt_irrefl 0 hlt
                rcases hGPos' with htE | hLt
                · rw [htE] at hGV
                  rw [htE, hGV, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
                      Nat.add_sub_of_le (le_of_lt (hSOffLt tL htL)), Nat.mod_self]
                  by_cases h1 : tL + 1 < s
                  · rw [Nat.mod_eq_of_lt h1]; exact (hZeroAfter _ (by omega) h1).symm
                  · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0.symm
                · have hTlt : t < tL := by
                    by_contra hGeT; by_cases ce : t = tL
                    · rw [ce] at hLt
                      have hN0 : (offFn ((sh + (tL + 1) % s) % s) + Kp - offFn sh) % Kp = 0 := by
                        by_cases h1 : tL + 1 < s
                        · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter _ (by omega) h1
                        · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
                      change _ < (offFn ((sh + (tL + 1) % s) % s) + Kp - offFn sh) % Kp at hLt
                      rw [hN0] at hLt; exact Nat.not_lt_zero _ hLt
                    · have hZ0 : (offFn ((sh + t) % s) + Kp - offFn sh) % Kp = 0 := hZeroAfter t (by omega) htLt
                      have hN0 : (offFn ((sh + (t + 1) % s) % s) + Kp - offFn sh) % Kp = 0 := by
                        by_cases h1 : t + 1 < s
                        · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter _ (by omega) h1
                        · rw [show t + 1 = s by omega, Nat.mod_self]; exact hSOff0
                      change (offFn ((sh + t) % s) + Kp - offFn sh) % Kp < (offFn ((sh + (t + 1) % s) % s) + Kp - offFn sh) % Kp at hLt
                      rw [hZ0, hN0] at hLt; exact Nat.lt_irrefl 0 hLt
                  have hM : sOff t ≤ sOff (t + 1) := by simpa only [Nat.mod_eq_of_lt (by omega : t + 1 < s)] using hSOffM t hTlt
                  rw [hGV, ite_eq_left hTlt, show sOff t + (sOff (t + 1) - sOff t) = sOff (t + 1) by omega,
                      Nat.mod_eq_of_lt (hSOffLt (t + 1) (by omega)), Nat.mod_eq_of_lt (by omega : t + 1 < s)]
              have hPosN : 0 < (dr.stAt (a + g.getD t 0)).ddsF.length := by
                have hE : dr.fin (stAt ((t + 1) % s)).off = dr.fin (a + g.getD t 0) :=
                  Fin.ext (by
                    dsimp only [RingD.fin]; rw [Nat.zero_add, Nat.zero_add]
                    have h1 : (stAt ((t + 1) % s)).off % dr.C.length = (stAt ((t + 1) % s)).off % Kp := congrArg _ hCLen
                    have h2 : (a + g.getD t 0) % dr.C.length = (a + g.getD t 0) % Kp := congrArg _ hCLen
                    rw [h1, h2, ← hOffEq ((t + 1) % s), ← hHitVal, Nat.add_mod_mod,
                        ← Nat.add_assoc, ← Nat.mod_add_mod (p0 + sOff t), hOffEq t, hStOff, Nat.mod_mod])
                rw [stD_val dr hE.symm (fun _ x => x.ddsF.length)]
                exact Nat.lt_of_le_of_lt (Nat.zero_le _) (stAt ((t + 1) % s)).hrLt
              rcases eq_or_lt_of_le hGe with he | hlt
              · rw [he, stD_val dr hEndA (fun _ x => x.ddsF.length)] at hPosN; omega
              · rw [hMin (g.getD t 0) hGpos hlt] at hPosN; omega
            refine ⟨t, htLt, Or.inr ⟨congrArg Fin.val (hZInj (a₁ := ⟨T.getD ((t + 1) % s) 0, hTLt _ (Nat.mod_lt _ hsP)⟩) (a₂ := ⟨v, hv⟩) ((hVAt t htLt).symm.trans hVt)), kM, hKM_lt, decide_eq_true hkP, ?_⟩⟩
            rw [compPos_eq_take_sum, hTakeMod t htLt]
            exact mod_add_cancel' (Nat.mod_lt _ hKP) hi (by
              have hEndV : (a + kM) % Kp = (p0 + i) % Kp := by
                have := congrArg Fin.val hEndA
                dsimp only [RingD.fin, idxI] at this; rwa [Nat.zero_add, Nat.zero_add, hCLen] at this
              have h1 : (p0 + ((offFn ((sh + t) % s) + Kp - offFn sh) % Kp + kM) % Kp) % Kp =
                  ((p0 + sOff t) % Kp + kM) % Kp := by
                rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
              rw [h1, hOffEq t, hStOff, hEndV])
          · obtain ⟨r, hr, hrE⟩ := List.getElem_of_mem hzIn
            have hI := dr.fin_lt idxI.isLt
            have hFL := stD_val dr hI (fun _ x => x.ddsF.length)
            have hG {rr : Nat} (h1 : rr < (dr.stAt idxI.val).ddsV.length) (h2 : rr < (dr.st idxI).ddsV.length) :
                (dr.stAt idxI.val).ddsV[rr]'h1 = (dr.st idxI).ddsV[rr]'h2 := by
              have : ∀ (j : Fin dr.C.length) (hj : j = idxI) (ha : rr < (dr.st j).ddsV.length),
                  (dr.st j).ddsV[rr]'ha = (dr.st idxI).ddsV[rr]'h2 := by rintro _ rfl _; rfl
              exact this _ hI _
            by_cases hlt : r < (dr.st idxI).ddsF.length
            · obtain ⟨tRaw, htRaw, hOt, hRt⟩ := hCov idxI.val idxI.isLt r (hFL.symm ▸ hlt)
              let t := (tRaw + s - sh) % s; have htLt : t < s := Nat.mod_lt _ hsP
              have hModT : (sh + t) % s = tRaw := by
                dsimp [t]; rw [Nat.add_mod_mod, show sh + (tRaw + s - sh) = tRaw + s by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (htRaw.trans_eq hStpLen)]
              refine ⟨t, htLt, Or.inl ⟨by rw [compPos_eq_take_sum, hTakeMod t htLt]
                                          exact mod_add_cancel' (hSOffLt t htLt) hi (by
                                            rw [hOffEq t, show (stAt t).off = idxI.val by simpa [stAt, hModT] using hOt]
                                            dsimp only [idxI, RingD.fin]; rw [Nat.zero_add, hCLen]),
                Or.inl (congrArg Fin.val (hZInj (a₁ := ⟨T.getD t 0, hTLt t htLt⟩) (a₂ := ⟨v, hv⟩) ((hUAt t htLt).symm.trans
                  ((hStepU (stAt t) (by simpa [stAt, hModT] using hOt) (by simpa [stAt, hModT] using hRt) (hFL.symm ▸ hlt)).trans
                    ((hG _ hr).trans hrE)))))⟩⟩
            · have hr' : r < (dr.st idxI).ddsV.length := hr
              have hL := (dr.st idxI).hLen; rw [hL] at hr
              have hrM : r - 1 < (dr.st idxI).ddsF.length := by omega
              obtain ⟨tRaw, htRaw, hOt, hRt⟩ := hCov idxI.val idxI.isLt (r - 1) (hFL.symm ▸ hrM)
              let t := (tRaw + s - sh) % s; have htLt : t < s := Nat.mod_lt _ hsP
              have hModT : (sh + t) % s = tRaw := by
                dsimp [t]; rw [Nat.add_mod_mod, show sh + (tRaw + s - sh) = tRaw + s by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (htRaw.trans_eq hStpLen)]
              have hAdd : r - 1 + 1 = r := by omega
              have hG2 : (dr.stAt idxI.val).ddsV[r - 1 + 1]'(by rw [hAdd, stD_val dr hI (fun _ x => x.ddsV.length)]; exact hr') =
                  (dr.st idxI).ddsV[r]'hr' :=
                (by congr 1 : _ = (dr.stAt idxI.val).ddsV[r]'(by rw [stD_val dr hI (fun _ x => x.ddsV.length)]; exact hr')).trans (hG _ hr')
              refine ⟨t, htLt, Or.inl ⟨by rw [compPos_eq_take_sum, hTakeMod t htLt]
                                          exact mod_add_cancel' (hSOffLt t htLt) hi (by
                                            rw [hOffEq t, show (stAt t).off = idxI.val by simpa [stAt, hModT] using hOt]
                                            dsimp only [idxI, RingD.fin]; rw [Nat.zero_add, hCLen]),
                Or.inr (congrArg Fin.val (hZInj (a₁ := ⟨T.getD ((t + 1) % s) 0, hTLt _ (Nat.mod_lt _ hsP)⟩) (a₂ := ⟨v, hv⟩) ((hVAt t htLt).symm.trans
                  ((hStepV (stAt t) (by simpa [stAt, hModT] using hOt) (by simpa [stAt, hModT] using hRt) (hFL.symm ▸ hrM)).trans
                    (hG2.trans hrE)))))⟩⟩
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact Finset.card_bij (fun i _ => dr.fin (p0 + i))
        (fun i hi => let ⟨hr, hf⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
                     Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hIff i (List.mem_range.mp hr)).mp hf⟩)
        (fun _ h1 _ h2 hE => mod_add_cancel' (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h1)).1)
          (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h2)).1) (by simpa [hCLen] using congrArg Fin.val hE))
        (fun idx hidx => let i := (idx.val + Kp - p0) % Kp; have hiL := Nat.mod_lt (idx.val + Kp - p0) hKP
          have hEqIdx : dr.fin (p0 + i) = idx := Fin.ext (by
            dsimp [RingD.fin, i]; refine (congrArg (fun n => (0 + (p0 + (idx.val + Kp - p0) % Kp)) % n) hCLen).trans ?_
            rw [Nat.zero_add, Nat.add_mod_mod, show p0 + (idx.val + Kp - p0) = idx.val + Kp by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (hCLen ▸ idx.isLt)])
          ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hiL,
            (hIff i hiL).mpr ((stD_val dr hEqIdx (fun _ x => zOf v ∈ x.ddsV)) ▸ (Finset.mem_filter.mp hidx).2)⟩), hEqIdx⟩)
    have hBrEq (v : Nat) (hv : v < d) : deepBranchCount D (zOf v) = T.count v := by
      have hCnt : T.count v = ((List.range s).filter fun k => T.getD k 0 == v).length := by
        rw [List.count_eq_length_filter]
        have hEqL : T = (List.range s).map (fun k => T.getD k 0) :=
          List.ext_getElem (by simp [hTL]) (fun k h1 h2 => by
            simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h1, Option.getD_some])
        conv_lhs => rw [hEqL, List.filter_map, List.length_map]
        congr 1
      have hDdsCnt : deepDdsCount D (zOf v) = 2 * ((List.range s).filter fun k => T.getD k 0 == v).length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        let S := Finset.univ.filter fun fc : D.Face => zOf v ∈ fc.val ∧ fc ∈ ddsFaces D
        have hSC : deepDdsCount D (zOf v) = S.card := by
          unfold deepDdsCount incidentFaces; congr 1
          ext fc; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, S]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.2, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨(Finset.mem_filter.mp h2).1, h1⟩, h2⟩⟩
        rw [hSC]
        let A := S.filter fun fc => ∃ k < s, (stAt k).face = fc ∧ (stAt k).u = zOf v
        let B := S.filter fun fc => ∃ k < s, (stAt k).face = fc ∧ (stAt k).v = zOf v
        have hDisj : Disjoint A B := Finset.disjoint_left.mpr fun fc hA hB => by
          obtain ⟨k1, hk1, hF1, hU1⟩ := (Finset.mem_filter.mp hA).2
          obtain ⟨k2, hk2, hF2, hV2⟩ := (Finset.mem_filter.mp hB).2
          have hEqT := hFaceInj ((sh + k1) % s) ((sh + k2) % s) (by rw [hStpLen]; exact Nat.mod_lt _ hsP)
            (by rw [hStpLen]; exact Nat.mod_lt _ hsP) (hF1.trans hF2.symm)
          have hStEq : stAt k1 = stAt k2 := by dsimp [stAt]; congr 1
          exact hStepNe ((sh + k1) % s) (by rw [hStpLen]; exact Nat.mod_lt _ hsP)
            (hU1.trans (hV2.symm.trans (congrArg CycleDDSStep.v hStEq.symm)))
        have hUn : A ∪ B = S := Finset.ext fun fc => ⟨fun h => (Finset.mem_union.mp h).elim
            (fun ha => (Finset.mem_filter.mp ha).1) (fun hb => (Finset.mem_filter.mp hb).1), fun hS => by
          obtain ⟨_, hzf, hfc⟩ := Finset.mem_filter.mp hS
          obtain ⟨tRaw, htRaw, hFt⟩ := hFaceSurj fc hfc
          let k := (tRaw + s - sh) % s; have hkL : k < s := Nat.mod_lt _ hsP
          have hModT : (sh + k) % s = tRaw := by
            dsimp [k]; rw [Nat.add_mod_mod, show sh + (tRaw + s - sh) = tRaw + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (htRaw.trans_eq hStpLen)]
          have hFk : (stAt k).face = fc := by simpa [stAt, hModT] using hFt
          let idx := dr.fin (stAt k).off
          have hVal := (dr.st idx).ddsF_verts (stAt k).r (stAt k).hrLt
          change ((stAt k).face).val = {dr.C.vertex idx, (stAt k).u, (stAt k).v} at hVal
          rw [hFk] at hVal; rw [hVal] at hzf; simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
          rcases hzf with hSh' | hU | hV
          · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (by
              dsimp only; rw [show eD.getD (mp.getD v 0) dflt = dr.C.vertex idx from hSh']; exact dr.hS idx) (hZMem v hv)).elim
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, k, hkL, hFk, hU.symm⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, k, hkL, hFk, hV.symm⟩)⟩
        have hAC : A.card = ((List.range s).filter fun k => T.getD k 0 == v).toFinset.card :=
          Finset.card_bij (fun fc hfc => (Classical.choose (Finset.mem_filter.mp hfc).2))
            (fun fc hfc => by
              have hSp := Classical.choose_spec (Finset.mem_filter.mp hfc).2
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hSp.1,
                beq_iff_eq.mpr (congrArg Fin.val (hZInj (a₁ := ⟨T.getD _ 0, hTLt _ hSp.1⟩) (a₂ := ⟨v, hv⟩) ((hUAt _ hSp.1).symm.trans hSp.2.2)))⟩))
            (fun fc1 h1 fc2 h2 hE => by
              have s1 := Classical.choose_spec (Finset.mem_filter.mp h1).2
              have s2 := Classical.choose_spec (Finset.mem_filter.mp h2).2
              rw [← s1.2.1, ← s2.2.1, hE])
            (fun k hk => by
              obtain ⟨hkR, hkP⟩ := List.mem_filter.mp (List.mem_toFinset.mp hk); have hkL := List.mem_range.mp hkR
              have hU : (stAt k).u = zOf v := (hUAt k hkL).trans (congrArg zOf (beq_iff_eq.mp hkP))
              have hA : (stAt k).face ∈ A := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU ▸ (hStepFH _ _).1,
                  (Finset.mem_inter.mp (((dr.st _).ddsF_iff _).mp (List.getElem_mem (stAt k).hrLt))).2⟩, k, hkL, rfl, hU⟩
              refine ⟨(stAt k).face, hA, ?_⟩
              have hSp := Classical.choose_spec (Finset.mem_filter.mp hA).2
              have hEqT := hFaceInj ((sh + Classical.choose (Finset.mem_filter.mp hA).2) % s) ((sh + k) % s)
                (by rw [hStpLen]; exact Nat.mod_lt _ hsP) (by rw [hStpLen]; exact Nat.mod_lt _ hsP) hSp.2.1
              exact mod_add_cancel' hSp.1 hkL hEqT)
        have hBC : B.card = ((List.range s).filter fun k => T.getD k 0 == v).toFinset.card :=
          Finset.card_bij (fun fc hfc => (Classical.choose (Finset.mem_filter.mp hfc).2 + 1) % s)
            (fun fc hfc => by
              have hSp := Classical.choose_spec (Finset.mem_filter.mp hfc).2
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hsP),
                beq_iff_eq.mpr (congrArg Fin.val (hZInj (a₁ := ⟨T.getD _ 0, hTLt _ (Nat.mod_lt _ hsP)⟩) (a₂ := ⟨v, hv⟩) ((hVAt _ hSp.1).symm.trans hSp.2.2)))⟩))
            (fun fc1 h1 fc2 h2 hE => by
              have s1 := Classical.choose_spec (Finset.mem_filter.mp h1).2
              have s2 := Classical.choose_spec (Finset.mem_filter.mp h2).2
              have hkEq := mod_add_cancel' s1.1 s2.1 (by rw [Nat.add_comm 1, Nat.add_comm 1]; exact hE)
              rw [← s1.2.1, ← s2.2.1, hkEq])
            (fun k hk => by
              obtain ⟨hkR, hkP⟩ := List.mem_filter.mp (List.mem_toFinset.mp hk); have hkL := List.mem_range.mp hkR
              let kP := (k + s - 1) % s; have hkPL : kP < s := Nat.mod_lt _ hsP
              have hS1 : (kP + 1) % s = k := by
                dsimp [kP]; rw [Nat.mod_add_mod, show k + s - 1 + 1 = k + s by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hkL]
              have hV : (stAt kP).v = zOf v := (hVAt kP hkPL).trans (by rw [hS1]; exact congrArg zOf (beq_iff_eq.mp hkP))
              have hB : (stAt kP).face ∈ B := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV ▸ (hStepFH _ _).2,
                  (Finset.mem_inter.mp (((dr.st _).ddsF_iff _).mp (List.getElem_mem (stAt kP).hrLt))).2⟩, kP, hkPL, rfl, hV⟩
              refine ⟨(stAt kP).face, hB, ?_⟩
              have hSp := Classical.choose_spec (Finset.mem_filter.mp hB).2
              have hEqT := hFaceInj ((sh + Classical.choose (Finset.mem_filter.mp hB).2) % s) ((sh + kP) % s)
                (by rw [hStpLen]; exact Nat.mod_lt _ hsP) (by rw [hStpLen]; exact Nat.mod_lt _ hsP) hSp.2.1
              rw [mod_add_cancel' hSp.1 hkPL hEqT, hS1])
        rw [← hUn, Finset.card_union_of_disjoint hDisj, hAC, hBC]; omega
      have hRun := (deep_dss_run_n2_n3_on_cover D (hZMem v hv)).1
      dsimp only [zOf] at hRun hDdsCnt ⊢; rw [hCnt]; omega
    have hDegEq (v : Nat) (hv : v < d) :
        dInt.getD v 0 + ((List.range Kp).filter (compShellSees T g Kp v)).length = siteDegree D (zOf v) := by
      rw [hDIntEq v hv, hSeesEq v hv, ← hBrEq v hv]
      have h1 := (deep_dss_run_n2_n3_on_cover D (hZMem v hv)).2.1
      have h2 := (deep_site_degree_split D (hZMem v hv)).2
      dsimp only [zOf] at h1 h2 ⊢; omega
    have hSpecEdge (p : Nat × Nat) (hp : p ∈ es) : p.1 < d ∧ p.2 < d ∧ VoronoiAdjacent D.center (zOf p.1) (zOf p.2) := by
      have hSub : (List.all es fun q =>
          (walkDirEdges T).contains q || (walkDirEdges T).contains (q.2, q.1) ||
          ddd.any fun (a, b, c) =>
            (a == q.1 && b == q.2) || (b == q.1 && c == q.2) || (c == q.1 && a == q.2) ||
            (b == q.1 && a == q.2) || (c == q.1 && b == q.2) || (a == q.1 && c == q.2)) = true := by
        rcases hD45 with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hSpec hFLe
          have : f = 0 ∨ f = 1 ∨ f = 2 := by
            have h2 : f ≤ 2 := by simpa using hFLe
            omega
          rcases this with hf | hf | hf <;> (rw [hf] at hSpec; simp only [d4CoreSpecs, List.mem_cons, List.not_mem_nil, or_false] at hSpec; rcases hSpec with h | h <;> (try cases h) <;> decide)
        · simp only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hSpec hFLe
          have : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
            have h3 : f ≤ 3 := by simpa using hFLe
            omega
          rcases this with hf | hf | hf | hf <;> (rw [hf] at hSpec; simp only [d5CoreSpecs, List.mem_cons, List.not_mem_nil, or_false] at hSpec; rcases hSpec with h | h | h <;> (try cases h) <;> decide)
      have hP := List.all_eq_true.mp hSub p hp
      have hEdgeDir (a b : Nat) (hE : (a, b) ∈ walkDirEdges T) :
          a < d ∧ b < d ∧ VoronoiAdjacent D.center (zOf a) (zOf b) := by
        obtain ⟨k, hkR, hkE⟩ := List.mem_map.mp hE; have hkL : k < s := hTL ▸ List.mem_range.mp hkR
        rw [hTL, Prod.mk.injEq] at hkE
        have hU := (hUAt k hkL).trans (congrArg zOf hkE.1)
        have hV := (hVAt k hkL).trans (congrArg zOf hkE.2)
        have ⟨huF, hvF⟩ := hStepFH ((sh + k) % s) (by rw [hStpLen]; exact Nat.mod_lt _ hsP)
        exact ⟨hkE.1 ▸ hTLt k hkL, hkE.2 ▸ hTLt _ (Nat.mod_lt _ hsP),
          adjacent_of_face D _ (by rw [← hU, ← hV]; exact hStepNe _ _) (hU ▸ huF) (hV ▸ hvF)⟩
      have hDddLt : ∀ (a b c : Nat), (a, b, c) ∈ ddd → a < d ∧ b < d ∧ c < d :=
        fun _ _ _ hm => d45_ddd_lt hD45 (by rcases hD45 with rfl | rfl <;> simpa using hFLe) hSpec hm
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at hP
      rcases hP with (h1 | h2) | ⟨⟨a, b, c⟩, hMemD, hMatch⟩
      · exact hEdgeDir p.1 p.2 h1
      · obtain ⟨ha, hb, hadj⟩ := hEdgeDir p.2 p.1 h2; exact ⟨hb, ha, hadj.symm⟩
      · obtain ⟨j, hj, hJE⟩ := List.getElem_of_mem hMemD
        have hD := hFcDir ⟨j, hj⟩; rw [hJE] at hD
        have ⟨ha, hb, hc⟩ := hDddLt a b c hMemD
        have hAdjE {x y : Fin D.m} (h : (x, y) ∈ dirE (fcDdd ⟨j, hj⟩)) : VoronoiAdjacent D.center x y :=
          let ⟨_, _, hx, hy, hne, _⟩ := directed_edge_owners D.normalizedCover _ h
          adjacent_of_face D _ hne hx hy
        rcases hMatch with (((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · subst h1 h2; exact ⟨ha, hb, hAdjE (by rw [hD]; simp [List.getD_eq_getElem?_getD, zOf])⟩
        · subst h1 h2; exact ⟨hb, hc, hAdjE (by rw [hD]; simp [List.getD_eq_getElem?_getD, zOf])⟩
        · subst h1 h2; exact ⟨hc, ha, hAdjE (by rw [hD]; simp [List.getD_eq_getElem?_getD, zOf])⟩
        · subst h1 h2; exact ⟨hb, ha, (hAdjE (by rw [hD]; simp [List.getD_eq_getElem?_getD, zOf])).symm⟩
        · subst h1 h2; exact ⟨hc, hb, (hAdjE (by rw [hD]; simp [List.getD_eq_getElem?_getD, zOf])).symm⟩
        · subst h1 h2; exact ⟨ha, hc, (hAdjE (by rw [hD]; simp [List.getD_eq_getElem?_getD, zOf])).symm⟩
    have hEval : evalWalkComp d T dInt es Kp dMin dMax noAdj44 no477 g =
        some (canonHShell (compHArray g Kp)) := by
      unfold evalWalkComp; simp only [hTL, ht0Eq, hRunTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hDegsAt (z : Nat) :
          ((List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length).getD z 0 =
          if z < d then siteDegree D (zOf z) else 0 := by
        by_cases hz : z < d
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz, ite_eq_left hz]
          exact hDegEq z hz
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_none (by rw [List.length_range]; omega), ite_eq_right hz]; rfl
      have hBnd : ((List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length).all
          (fun dg => decide (dMin ≤ dg ∧ dg ≤ dMax)) = true :=
        List.all_eq_true.mpr fun _ hm => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
          rw [hDegEq z (List.mem_range.mp hz)]
          exact decide_eq_true (hDeg _ (hZMem z (List.mem_range.mp hz)))
      have hNoA : (noAdj44 && es.any fun (u, v) =>
          (((List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length).getD u 0 == 4 &&
           ((List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length).getD v 0 == 4)) = false := by
        cases hA : noAdj44 with
        | false => simp
        | true =>
          simp only [Bool.true_and, List.any_eq_false]; intro ⟨u, v⟩ hp
          obtain ⟨hu, hv, hadj⟩ := hSpecEdge (u, v) hp
          simp only [hDegsAt u, hDegsAt v, ite_eq_left hu, ite_eq_left hv, Bool.and_eq_true, beq_iff_eq]
          intro ⟨h1, h2⟩; exact hNoAdj hA _ (hZMem u hu) _ (hZMem v hv) hadj h1 h2
      have hNo4 : (no477 && (decide (1 ≤ ((List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length).count 4) &&
          decide (2 ≤ ((List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length).count 7))) = false := by
        cases h4 : no477 with
        | false => simp
        | true =>
          simp only [Bool.true_and]; by_contra hT'
          have ⟨hc4, hc7⟩ := (Bool.and_eq_true _ _).mp (Bool.eq_true_of_not_eq_false hT')
          set degs := (List.range d).map fun w => dInt.getD w 0 + ((List.range Kp).filter (compShellSees T g Kp w)).length
          have h4Ex : ∃ v0 < d, siteDegree D (zOf v0) = 4 := by
            have hPos : 0 < (degs.filter (· == 4)).length := by rw [← List.count_eq_length_filter]; exact of_decide_eq_true hc4
            have hm := List.mem_filter.mp (List.getElem_mem hPos)
            obtain ⟨v0, hv0, hE⟩ := List.mem_map.mp hm.1
            have hd0' : dInt.getD v0 0 + ((List.range Kp).filter (compShellSees T g Kp v0)).length = 4 := by
              rw [hE]; exact beq_iff_eq.mp hm.2
            exact ⟨v0, List.mem_range.mp hv0, (hDegEq v0 (List.mem_range.mp hv0)).symm.trans hd0'⟩
          have h7Ex : ∃ v1 v2, v1 < d ∧ v2 < d ∧ v1 ≠ v2 ∧ siteDegree D (zOf v1) = 7 ∧ siteDegree D (zOf v2) = 7 := by
            have hF : ((List.range d).filter fun v => siteDegree D (zOf v) == 7).length ≥ 2 := by
              have hC : degs.count 7 = ((List.range d).filter fun v => siteDegree D (zOf v) == 7).length := by
                rw [List.count_eq_length_filter, List.filter_map, List.length_map]
                congr 1; apply List.filter_congr; intro v hv
                change (dInt.getD v 0 + ((List.range Kp).filter (compShellSees T g Kp v)).length == 7) = _
                rw [hDegEq v (List.mem_range.mp hv)]
              rw [← hC]; exact of_decide_eq_true hc7
            let L := (List.range d).filter fun v => siteDegree D (zOf v) == 7
            have hNdL : L.Nodup := List.nodup_range.filter _
            have h0 : 0 < L.length := by change 2 ≤ L.length at hF; omega
            have h1 : 1 < L.length := by change 2 ≤ L.length at hF; omega
            have m0 := List.mem_filter.mp (List.getElem_mem h0)
            have m1 := List.mem_filter.mp (List.getElem_mem h1)
            exact ⟨L[0]'h0, L[1]'h1, List.mem_range.mp m0.1, List.mem_range.mp m1.1,
              fun he => by have := (List.Nodup.getElem_inj_iff hNdL).mp he; omega,
              beq_iff_eq.mp m0.2, beq_iff_eq.mp m1.2⟩
          obtain ⟨v0, hv0, hd0⟩ := h4Ex
          obtain ⟨v1, v2, hv1, hv2, h12, hd1, hd2⟩ := h7Ex
          exact hNo477 h4 ⟨zOf v0, hZMem v0 hv0, zOf v1, hZMem v1 hv1, zOf v2, hZMem v2 hv2,
            fun e => by rw [e, hd1] at hd0; omega,
            fun e => by rw [e, hd2] at hd0; omega,
            fun e => h12 (congrArg Fin.val (hZInj (a₁ := ⟨v1, hv1⟩) (a₂ := ⟨v2, hv2⟩) e)),
            hd0, hd1, hd2⟩
      simp only [hBnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNoA, hNo4]
    -- Now assemble `WalkCore` using `foldl_buildCore_spec` and `hRingMap p0 hp0Lt`.
    obtain ⟨shW, i2f, ears, ei, hI2fLen, hI2fLt, hEarsSpec, hRingEq, hEarFaceEx⟩ := hRingMap p0 hp0Lt
    have hCore := foldl_buildCore_spec hKP T g hGLen hGSum
    set res := buildCoreFromComp Kp T g
    let deepBij : Fin d ≃ {v : Fin D.m // v ∈ DeepSites D} :=
      Equiv.ofBijective (fun v => ⟨zOf v.val, hZMem v.val v.isLt⟩)
        ⟨fun i j h => hZInj (congrArg Subtype.val h),
         fun ⟨z, hz⟩ => let ⟨v, hv, hE⟩ := hZSurj z hz; ⟨⟨v, hv⟩, Subtype.ext hE⟩⟩
    have hSddRowEq (u : Fin Kp) :
        res.2.getD u.val [] =
          ((List.range s).filter fun t => (g.take t).sum % Kp == u.val).reverse.map fun t =>
            (T.getD ((t + 1) % s) 0, T.getD t 0) := by
      have := hCore.2.2.1 u.val u.isLt; rwa [hTL] at this
    have hSddRowFilt (u : Fin Kp) (r : Nat) (hr : r < (res.2.getD u.val []).length) :
        ∃ k < s, (g.take k).sum % Kp = u.val ∧
          (res.2.getD u.val []).getD r (0, 0) = (T.getD ((k + 1) % s) 0, T.getD k 0) := by
      rw [hSddRowEq u] at hr ⊢
      rw [List.getD_eq_getElem _ _ hr, List.getElem_map]
      have hm := List.mem_filter.mp (List.mem_reverse.mp (List.getElem_mem (by rw [List.length_map] at hr; exact hr)))
      exact ⟨_, List.mem_range.mp hm.1, beq_iff_eq.mp hm.2, rfl⟩
    have hSddRowNd (u : Nat) (hu : u < Kp) : (res.2.getD u []).Nodup := by
      rw [hSddRowEq ⟨u, hu⟩]
      exact List.Nodup.map_on (fun t1 h1 t2 h2 hE => by
        have m1 := List.mem_filter.mp (List.mem_reverse.mp h1)
        have m2 := List.mem_filter.mp (List.mem_reverse.mp h2)
        have h1L := List.mem_range.mp m1.1; have h2L := List.mem_range.mp m2.1
        have hP1 := beq_iff_eq.mp m1.2; have hP2 := beq_iff_eq.mp m2.2
        rw [hTakeMod t1 h1L] at hP1; rw [hTakeMod t2 h2L] at hP2
        have hO1 : (stAt t1).off = (p0 + u) % Kp := by rw [← hOffEq t1]; dsimp only [sOff] at hP1 ⊢; rw [hP1]
        have hO2 : (stAt t2).off = (p0 + u) % Kp := by rw [← hOffEq t2]; dsimp only [sOff] at hP2 ⊢; rw [hP2]
        have hVE := (Prod.mk.inj hE).1; have hUE := (Prod.mk.inj hE).2
        have hD1 : ((stAt t1).v, (stAt t1).u) ∈ dirE (stAt t1).face := hStepDir _ _
        have hD2 : ((stAt t2).v, (stAt t2).u) ∈ dirE (stAt t2).face := hStepDir _ _
        rw [(hVAt t1 h1L).trans ((congrArg zOf hVE).trans (hVAt t2 h2L).symm),
            (hUAt t1 h1L).trans ((congrArg zOf hUE).trans (hUAt t2 h2L).symm)] at hD1
        have hFE := directed_edge_unique D.normalizedCover _ _ _ hD1 hD2
        exact mod_add_cancel' h1L h2L (hFaceInj _ _ (by rw [hStpLen]; exact Nat.mod_lt _ hsP)
          (by rw [hStpLen]; exact Nat.mod_lt _ hsP) hFE)) (List.nodup_reverse.mpr (List.nodup_range.filter _))
    have hDssStepEx (u : Fin Kp) : ∃ k < s, ∃ r < g.getD k 0, ((g.take k).sum + r) % Kp = u.val := by
      let k := ((Finset.univ.filter fun x : Fin s => x.val ≤ tL ∧ sOff x.val ≤ u.val).max'
        ⟨⟨0, hsP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by rw [show sOff 0 = 0 from hSOff0]; exact Nat.zero_le _⟩⟩).val
      have hkSpec := Finset.mem_filter.mp (Finset.max'_mem
        (Finset.univ.filter fun x : Fin s => x.val ≤ tL ∧ sOff x.val ≤ u.val)
        ⟨⟨0, hsP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by rw [show sOff 0 = 0 from hSOff0]; exact Nat.zero_le _⟩⟩)
      have hkLt : k < s := Fin.isLt _
      have hkLeTL : k ≤ tL := hkSpec.2.1; have hkLeU : sOff k ≤ u.val := hkSpec.2.2
      have hrLt : u.val - sOff k < g.getD k 0 := by
        rw [getD0 (by rw [hGLen, hTL]; exact hkLt)]; simp only [g, List.getElem_map, List.getElem_range]
        by_cases c1 : k < tL
        · have hU_lt : u.val < sOff (k + 1) := by
            by_contra hGe; push Not at hGe
            have hMLe := Finset.le_max' (Finset.univ.filter fun x : Fin s => x.val ≤ tL ∧ sOff x.val ≤ u.val)
              ⟨k + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt c1) htL⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_of_lt c1, hGe⟩)
            have : k + 1 ≤ k := Fin.le_def.mp hMLe; omega
          rw [Nat.mod_eq_of_lt (by omega : k + 1 < s)]; have := hSOffM k c1
          simp [show ¬(sOff (k + 1) = sOff k) by omega, show sOff k < sOff (k + 1) by omega]; omega
        · have hkEq : k = tL := by omega
          have hN0 : sOff ((k + 1) % s) = 0 := by
            rw [hkEq]; by_cases h1 : tL + 1 < s; · rw [Nat.mod_eq_of_lt h1]; exact hZeroAfter _ (by omega) h1
            · rw [show tL + 1 = s by omega, Nat.mod_self]; exact hSOff0
          have hPL : 0 < sOff tL := hPosL
          rw [hN0, hkEq]; simp only [show (0 == sOff tL) = false by rw [beq_eq_false_iff_ne]; omega,
            Bool.false_eq_true, ↓reduceIte, show ¬(sOff tL < 0) by omega]
          exact Nat.sub_lt_sub_right (hkEq ▸ hkLeU) u.isLt
      exact ⟨k, hkLt, u.val - sOff k, hrLt, by
        rw [← Nat.mod_add_mod, hTakeMod k hkLt, show sOff k + (u.val - sOff k) = u.val by omega, Nat.mod_eq_of_lt u.isLt]⟩
    have hEarIdx : ei ∈ (if cSS == 0 then [0] else List.range Kp) := by
      rcases hCSS with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte] at hEarsSpec ⊢; simp [hEarsSpec.2.2.2]
      · simp only [show (1 = 0) ↔ False by decide, ↓reduceIte,
          show (1 == 0) = false by decide, Bool.false_eq_true] at hEarsSpec ⊢
        obtain ⟨_, _, _, hEiLt, _⟩ := hEarsSpec; exact List.mem_range.mpr hEiLt
    refine ⟨T, ddd, dInt, es, g, canonHShell (compHArray g Kp), ei, shW, {
      Kp := Kp, hKp := hKp, hKpPos := hKP, hdPos := hdP,
      i2f := i2f, hI2fLen := hI2fLen, hI2fLt := hI2fLt, ears := ears,
      hEars := by rcases hCSS with rfl | rfl
                  · simp only [↓reduceIte] at hEarsSpec ⊢; exact ⟨hEarsSpec.1, hEarsSpec.2.1, hEarsSpec.2.2.1⟩
                  · simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hEarsSpec ⊢
                    obtain ⟨fm, h1, h2, h3, h4, h5⟩ := hEarsSpec; exact ⟨ei, fm, h1, h2, h3, h4, h5⟩,
      deepBij := deepBij, dss := res.1, sdd := res.2, ddd := ddd,
      hDssSz := hCore.1, hSddSz := hCore.2.1, hSddNd := hSddRowNd,
      hDddNd := hDddNd, hDddDisj := hDddDisj,
      dssFace := fun u => (dr.st (dr.fin (p0 + u.val))).fOut,
      sddFace := fun u r => (stAt (Classical.choose (hSddRowFilt u r.val r.isLt))).face,
      dddFace := fcDdd,
      earFace := fun e => Classical.choose (hEarFaceEx e),
      hDSS_dir := fun u => by
        dsimp only; rw [hRingEq u, hRingEq ⟨(u.val + 1) % Kp, Nat.mod_lt _ hKP⟩]
        have hRot : finRotate dr.C.length (dr.fin (p0 + u.val)) = dr.fin (p0 + (u.val + 1) % Kp) :=
          Fin.ext (by
            rw [finRotate_val]; dsimp [RingD.fin]
            refine (congrArg (fun n => ((0 + (p0 + u.val)) % n + 1) % n) hCLen).trans
              ((?_ : ((0 + (p0 + u.val)) % Kp + 1) % Kp = (0 + (p0 + (u.val + 1) % Kp)) % Kp).trans
                (congrArg (fun n => (0 + (p0 + (u.val + 1) % Kp)) % n) hCLen.symm))
            rw [Nat.zero_add, Nat.zero_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
        have hF := fOut_dir_star dr (dr.fin (p0 + u.val)); rw [hRot] at hF
        obtain ⟨k, hkL, r, hr, hPosU⟩ := hDssStepEx u
        have hDssVal : res.1.getD u.val 0 = T.getD ((k + 1) % s) 0 := by
          have := hCore.2.2.2 u.val u.isLt k (hTL ▸ hkL) r hr hPosU; rwa [hTL] at this
        have hZVR : zOf (res.1.getD u.val 0) = (dr.st (dr.fin (p0 + u.val))).vR := by
          rw [hDssVal]; refine (hVAt k hkL).symm.trans ((hStepVR (stAt k) rfl (by
            have hPosG : 0 < g.getD k 0 := by omega
            exact (hGPosR k hkL).mp hPosG)).trans ?_)
          by_cases hr0 : r = 0
          · subst hr0; rw [Nat.add_zero, hTakeMod k hkL] at hPosU
            exact stD_val dr (Fin.ext (by
              dsimp [RingD.fin]; rw [Nat.zero_add, Nat.zero_add, hCLen, ← hOffEq k, Nat.mod_mod, show sOff k = u.val from hPosU])) (fun _ x => x.vR)
          · have hCh := zero_chain_vRL' dr (stAt k).off r
              (fun j h1 h2 => hGapZero k hkL j h1 (by omega)) (by omega)
            have hEnd : dr.fin ((stAt k).off + r) = dr.fin (p0 + u.val) :=
              Fin.ext (by
                dsimp [RingD.fin]; rw [Nat.zero_add, Nat.zero_add, hCLen, ← hOffEq k, Nat.mod_add_mod, Nat.add_assoc]
                have hTM : sOff k = (g.take k).sum % Kp := (hTakeMod k hkL).symm
                rw [hTM, show p0 + ((g.take k).sum % Kp + r) = (p0 + r) + (g.take k).sum % Kp by omega,
                    Nat.add_mod_mod, show p0 + r + (g.take k).sum = p0 + ((g.take k).sum + r) by omega,
                    ← Nat.add_mod_mod p0 ((g.take k).sum + r), hPosU])
            exact (hCh.trans (stD_val dr hEnd (fun _ x => x.vL))).trans
              (dssV_vL_eq_vR' (dr.fin (p0 + u.val)) (by
                have h := hGapZero k hkL r (by omega) hr
                exact (congrArg (fun idx => (dr.st idx).ddsF.length) hEnd.symm).trans h))
        have hZDss : (deepBij ⟨res.1.getD u.val 0 % d, Nat.mod_lt _ hdP⟩).val = zOf (res.1.getD u.val 0) := by
          have hLt : res.1.getD u.val 0 < d := hDssVal ▸ hTLt _ (Nat.mod_lt _ hsP)
          change zOf (res.1.getD u.val 0 % d) = zOf (res.1.getD u.val 0)
          rw [Nat.mod_eq_of_lt hLt]
        rw [hF, hZDss, hZVR]
      hDSS_inj := fun u1 u2 hEq => Fin.ext (mod_add_cancel' u1.isLt u2.isLt (by
        have := congrArg Fin.val (dr.hFOutInj hEq); simpa [RingD.fin, hCLen] using this)),
      hSDD_dir := fun u r => by
        dsimp only; rw [hRingEq u]
        have hSp := Classical.choose_spec (hSddRowFilt u r.val r.isLt)
        set k := Classical.choose (hSddRowFilt u r.val r.isLt)
        rw [hSp.2.2]
        have hD := ddsFace_dir_star dr (dr.fin (stAt k).off) (stAt k).r (stAt k).hrLt
        have hFinEq : dr.fin (stAt k).off = dr.fin (p0 + u.val) :=
          Fin.ext (by dsimp [RingD.fin]; rw [Nat.zero_add, Nat.zero_add, hCLen, ← hOffEq k]; dsimp only [sOff] at hTakeMod ⊢; rw [← hTakeMod k hSp.1, hSp.2.1, Nat.mod_mod])
        have hDU : (deepBij ⟨T.getD ((k + 1) % s) 0 % d, Nat.mod_lt _ hdP⟩).val = (stAt k).v := by
          change zOf (T.getD ((k + 1) % s) 0 % d) = (stAt k).v
          rw [Nat.mod_eq_of_lt (hTLt _ (Nat.mod_lt _ hsP))]; exact (hVAt k hSp.1).symm
        have hDV : (deepBij ⟨T.getD k 0 % d, Nat.mod_lt _ hdP⟩).val = (stAt k).u := by
          change zOf (T.getD k 0 % d) = (stAt k).u
          rw [Nat.mod_eq_of_lt (hTLt k hSp.1)]; exact (hUAt k hSp.1).symm
        rw [hDU, hDV, ← hFinEq]; exact hD,
      hSDD_inj := fun u1 u2 r1 r2 hEq => by
        have s1 := Classical.choose_spec (hSddRowFilt u1 r1.val r1.isLt)
        have s2 := Classical.choose_spec (hSddRowFilt u2 r2.val r2.isLt)
        have hKeq := mod_add_cancel' s1.1 s2.1 (hFaceInj _ _ (by rw [hStpLen]; exact Nat.mod_lt _ hsP)
          (by rw [hStpLen]; exact Nat.mod_lt _ hsP) hEq)
        have huE : u1 = u2 := Fin.ext (by rw [← s1.2.1, ← s2.2.1, hKeq])
        subst huE; refine ⟨rfl, ?_⟩
        have hPair : (res.2.getD u1.val []).getD r1.val (0, 0) = (res.2.getD u1.val []).getD r2.val (0, 0) := by
          rw [s1.2.2, s2.2.2, hKeq]
        rw [List.getD_eq_getElem _ _ r1.isLt, List.getD_eq_getElem _ _ r2.isLt] at hPair
        exact (List.Nodup.getElem_inj_iff (hSddRowNd u1.val u1.isLt)).mp hPair,
      hDDD_dir := fun j => by
        dsimp only; have hD := hFcDir j
        have hLtD := d45_ddd_lt hD45 (by rcases hD45 with rfl | rfl <;> simpa using hFLe) hSpec (List.getElem_mem j.isLt)
        have hB1 : (deepBij ⟨ddd[j].1 % d, Nat.mod_lt _ hdP⟩).val = eD.getD (mp.getD ddd[j].1 0) dflt :=
          congrArg (fun x => eD.getD (mp.getD x 0) dflt) (Nat.mod_eq_of_lt hLtD.1)
        have hB2 : (deepBij ⟨ddd[j].2.1 % d, Nat.mod_lt _ hdP⟩).val = eD.getD (mp.getD ddd[j].2.1 0) dflt :=
          congrArg (fun x => eD.getD (mp.getD x 0) dflt) (Nat.mod_eq_of_lt hLtD.2.1)
        have hB3 : (deepBij ⟨ddd[j].2.2 % d, Nat.mod_lt _ hdP⟩).val = eD.getD (mp.getD ddd[j].2.2 0) dflt :=
          congrArg (fun x => eD.getD (mp.getD x 0) dflt) (Nat.mod_eq_of_lt hLtD.2.2)
        rw [hB1, hB2, hB3]; exact hD,
      hDDD_inj := hFcInj,
      hEar_dir := fun e => Classical.choose_spec (hEarFaceEx e),
      hEar_inj := fun e1 e2 _ => Fin.ext (by
        rcases hCSS with rfl | rfl
        · simp at hEarsSpec; have := e1.isLt; simp [hEarsSpec.1] at this
        · simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hEarsSpec; obtain ⟨_, h1, _⟩ := hEarsSpec
          have a1 : e1.val < 1 := by simpa [h1] using e1.isLt
          have a2 : e2.val < 1 := by simpa [h1] using e2.isLt
          omega) },
      hSpec, hTL ▸ mem_compositions' s Kp g hsP (hGLen.trans hTL) hGSum, hEval,
      rfl, rfl, rfl, rfl, hEarIdx,
      fun h1 => by subst h1; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hEarsSpec; obtain ⟨fm, hE, _⟩ := hEarsSpec; exact ⟨ei, fm, hE, rfl⟩⟩
  -- Dispatch all 10 `(d, f, T)` walk templates.
  have hStepMatch0 := walkCtx_stepMatch_all hsP stp hStpLen hStepNext eD heD_nd heD_len heD_mem dflt W0 hW0Len hW0At hU_mem sh0 mp0 T hSh0Lt hMp0Nd hMp0Len hMp0Lt hRel0
  have hZ0Mem := hStepMatch0.2.2.2.2.1
  have hZ0Inj := hStepMatch0.2.2.2.2.2.1
  have hZ0Surj := hStepMatch0.2.2.2.2.2.2
  have hOwInDdd (sh : Nat) (hSh : sh < s) (mp : List Nat) (hMpNd : mp.Nodup) (hMpLen : mp.length = d)
      (hMpLt : ∀ x ∈ mp, x < d) (hRel : (W0.drop sh ++ W0.take sh).map mp.idxOf = T)
      {a b : Nat} (ha : a < d) (hb : b < d) (hAB : (a, b) ∈ walkDirEdges T) (hNoBA : (b, a) ∉ walkDirEdges T) :
      ∃ fc ∈ dddFaces D, (eD.getD (mp.getD a 0) dflt, eD.getD (mp.getD b 0) dflt) ∈ dirE fc := by
    obtain ⟨hTL, hTLt, hUAt, hVAt, hZM, hZI, _⟩ :=
      walkCtx_stepMatch_all hsP stp hStpLen hStepNext eD heD_nd heD_len heD_mem dflt W0 hW0Len hW0At hU_mem sh mp T hSh hMpNd hMpLen hMpLt hRel
    obtain ⟨k, hkR, hkE⟩ := List.mem_map.mp hAB; have hkL : k < s := hTL ▸ List.mem_range.mp hkR
    rw [hTL, Prod.mk.injEq] at hkE
    have hU := (hUAt k hkL).trans (congrArg (fun v => eD.getD (mp.getD v 0) dflt) hkE.1)
    have hV := (hVAt k hkL).trans (congrArg (fun v => eD.getD (mp.getD v 0) dflt) hkE.2)
    let t := (sh + k) % s; have htS : t < stp.length := (Nat.mod_lt _ hsP).trans_eq hStpLen.symm
    have hRev : (eD.idxOf (stp[t]'htS).v, eD.idxOf (stp[t]'htS).u) ∉ walkDirEdges W0 := fun hMem => by
      obtain ⟨t2, ht2R, hEq2⟩ := List.mem_map.mp hMem; have ht2L : t2 < s := hW0Len ▸ List.mem_range.mp ht2R
      rw [hW0Len, hW0At t2 ht2L, hW0At ((t2 + 1) % s) (Nat.mod_lt _ hsP)] at hEq2
      have hN2 := hStepNext t2 (ht2L.trans_eq hStpLen.symm); simp only [hStpLen] at hN2
      let k2 := (t2 + s - sh) % s; have hk2L : k2 < s := Nat.mod_lt _ hsP
      have hM2 : (sh + k2) % s = t2 := by
        dsimp [k2]; rw [Nat.add_mod_mod, show sh + (t2 + s - sh) = t2 + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht2L]
      have hU2 : eD.getD (mp.getD (T.getD k2 0) 0) dflt = eD.getD (mp.getD b 0) dflt :=
        (hUAt k2 hk2L).symm.trans ((congrArg CycleDDSStep.u (by dsimp only; congr 1)).trans
          ((hIdxInj (hU_mem _ _) (hV_mem _ _) (congrArg Prod.fst hEq2)).trans hV))
      have hV2 : eD.getD (mp.getD (T.getD ((k2 + 1) % s) 0) 0) dflt = eD.getD (mp.getD a 0) dflt :=
        (hVAt k2 hk2L).symm.trans ((congrArg CycleDDSStep.v (by dsimp only; congr 1)).trans
          (hN2.trans ((hIdxInj (hU_mem _ _) (hU_mem _ _) (congrArg Prod.snd hEq2)).trans hU)))
      exact hNoBA (List.mem_map.mpr ⟨k2, List.mem_range.mpr (hTL.symm ▸ hk2L), by
        rw [hTL, Prod.mk.injEq]
        exact ⟨congrArg Fin.val (hZI (a₁ := ⟨T.getD k2 0, hTLt k2 hk2L⟩) (a₂ := ⟨b, hb⟩) hU2),
               congrArg Fin.val (hZI (a₁ := ⟨T.getD ((k2 + 1) % s) 0, hTLt _ (Nat.mod_lt _ hsP)⟩) (a₂ := ⟨a, ha⟩) hV2)⟩⟩)
    obtain ⟨fc2, hfc2, hu2, hv2⟩ := (hDirRevNot t htS).mp hRev
    have hDir2 := ((directed_or_swap_iff _ (positiveTriangle fc2)
      (positiveTriangle_valid D.normalizedCover fc2) _ _).mpr
      ⟨hStepNe t htS, (positiveTriangle_vertices fc2) ▸ hu2, (positiveTriangle_vertices fc2) ▸ hv2⟩).resolve_right
      fun hR => by
        have hEq := directed_edge_unique D.normalizedCover _ _ _ hR (hStepDir t htS)
        have c1 := (Finset.mem_filter.mp hfc2).2
        have c2 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((dr.st _).ddsF_iff _).mp (List.getElem_mem (stp[t]'htS).hrLt))).2).2
        rw [hEq] at c1; exact Nat.succ_ne_self 2 (c1.symm.trans c2)
    exact ⟨fc2, hfc2, by rwa [← hU, ← hV]⟩
  have hDddCntOf (z : Fin D.m) (S : List (Nat × Nat × Nat)) (fc : Fin S.length → D.Face)
      (hInj : Function.Injective fc) (hMem : ∀ j, fc j ∈ dddFaces D) (hLen : S.length = f)
      (hDir : ∀ j, dirE (fc j) = {(eD.getD (mp0.getD S[j].1 0) dflt, eD.getD (mp0.getD S[j].2.1 0) dflt),
        (eD.getD (mp0.getD S[j].2.1 0) dflt, eD.getD (mp0.getD S[j].2.2 0) dflt),
        (eD.getD (mp0.getD S[j].2.2 0) dflt, eD.getD (mp0.getD S[j].1 0) dflt)})
      (v : Nat) (hv : v < d) (hZv : z = eD.getD (mp0.getD v 0) dflt)
      (hSLt : ∀ t ∈ S, t.1 < d ∧ t.2.1 < d ∧ t.2.2 < d) :
      deepDddCount D z = (S.filter fun t => t.1 == v || t.2.1 == v || t.2.2 == v).length := by
    have hAll : Finset.univ.image fc = dddFaces D :=
      Finset.eq_of_subset_of_card_le (fun _ hx => let ⟨j, _, hj⟩ := Finset.mem_image.mp hx; hj ▸ hMem j)
        (by rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin, hLen])
    unfold deepDddCount incidentFaces; rw [← hAll]
    rw [show (({f ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.actualDelaunayFaces D | z ∈ f.val} ∩ Finset.univ.image fc) : Finset D.Face) =
      (Finset.univ.filter fun j : Fin S.length => z ∈ (fc j).val).image fc from by
        ext g; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hg⟩, j, hj⟩ => ⟨j, hj ▸ hg, hj⟩, fun ⟨j, hj, hE⟩ => ⟨⟨hE ▸ (Finset.mem_filter.mp (hMem j)).1, hE ▸ hj⟩, j, hE⟩⟩]
    rw [Finset.card_image_of_injective _ hInj]
    have hEqF : (Finset.univ.filter fun j : Fin S.length => z ∈ (fc j).val).card =
        ((List.finRange S.length).filter fun j => S[j].1 == v || S[j].2.1 == v || S[j].2.2 == v).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, Bool.or_eq_true, beq_iff_eq, face_val_of_dir' (hDir j), Finset.mem_insert,
        Finset.mem_singleton, hZv]
      have ⟨h1, h2, h3⟩ := hSLt S[j] (List.getElem_mem j.isLt)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h | h
        · exact Or.inl (Or.inl (congrArg Fin.val (hZ0Inj (a₁ := ⟨v, hv⟩) (a₂ := ⟨S[j].1, h1⟩) h)).symm)
        · exact Or.inl (Or.inr (congrArg Fin.val (hZ0Inj (a₁ := ⟨v, hv⟩) (a₂ := ⟨S[j].2.1, h2⟩) h)).symm)
        · exact Or.inr (congrArg Fin.val (hZ0Inj (a₁ := ⟨v, hv⟩) (a₂ := ⟨S[j].2.2, h3⟩) h)).symm
      · rcases h with (h | h) | h
        · exact Or.inl (by change eD[mp0[v]?.getD 0]?.getD dflt = eD[mp0[S[j.val].1]?.getD 0]?.getD dflt; rw [show S[j.val].1 = v from h])
        · exact Or.inr (Or.inl (by change eD[mp0[v]?.getD 0]?.getD dflt = eD[mp0[S[j.val].2.1]?.getD 0]?.getD dflt; rw [show S[j.val].2.1 = v from h]))
        · exact Or.inr (Or.inr (by change eD[mp0[v]?.getD 0]?.getD dflt = eD[mp0[S[j.val].2.2]?.getD 0]?.getD dflt; rw [show S[j.val].2.2 = v from h]))
    rw [hEqF]
    have hMap : S = (List.finRange S.length).map (fun j => S[j]) :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    conv_rhs => rw [hMap, List.filter_map, List.length_map]
    rfl
  have hDddShift (sh2 : Nat) (hSh2 : sh2 < d) (hTCyc : T = List.range d) :
      ∃ mp' : List Nat, (sh0 + sh2) % s < s ∧ mp'.Nodup ∧ mp'.length = d ∧ (∀ x ∈ mp', x < d) ∧
        (W0.drop ((sh0 + sh2) % s) ++ W0.take ((sh0 + sh2) % s)).map mp'.idxOf = T ∧
        (∀ v < d, eD.getD (mp'.getD v 0) dflt = eD.getD (mp0.getD ((v + sh2) % d) 0) dflt) := by
    have hEqS : s = d := by have := hStepMatch0.1; simp [hTCyc] at this; exact this.symm
    let mp' := (List.range d).map fun x => mp0.getD ((x + sh2) % d) 0
    have hNd' : mp'.Nodup := (List.nodup_map_iff_inj_on List.nodup_range).mpr fun x hx y hy hE => by
      rw [getD0 (by rw [hMp0Len]; exact Nat.mod_lt _ hdP), getD0 (by rw [hMp0Len]; exact Nat.mod_lt _ hdP)] at hE
      exact mod_add_cancel' (List.mem_range.mp hx) (List.mem_range.mp hy)
        (by have := (List.Nodup.getElem_inj_iff hMp0Nd).mp hE; rw [Nat.add_comm sh2 x, Nat.add_comm sh2 y]; exact this)
    have hZ (v : Nat) (hv : v < d) : eD.getD (mp'.getD v 0) dflt = eD.getD (mp0.getD ((v + sh2) % d) 0) dflt := by
      congr 1; simp [mp', List.getD, hv]
    have hRotLen (r : Nat) : (W0.drop r ++ W0.take r).length = s := by simp [hW0Len]; omega
    have hRotAt (a k : Nat) (ha : a < s) (hk : k < s) :
        (W0.drop a ++ W0.take a).getD k 0 = W0.getD ((a + k) % s) 0 := by
      rw [getD0 (by rw [hRotLen]; exact hk), getD0 (by rw [hW0Len]; exact Nat.mod_lt _ hsP)]
      by_cases c : k < s - a
      · rw [List.getElem_append_left (by simp [hW0Len]; omega), List.getElem_drop]; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
      · rw [List.getElem_append_right (by simp [hW0Len]; omega), List.getElem_take]
        congr 1; rw [List.length_drop, hW0Len, show a + k = (k - (s - a)) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hRel' : (W0.drop ((sh0 + sh2) % s) ++ W0.take ((sh0 + sh2) % s)).map mp'.idxOf = T :=
      List.ext_getElem (by rw [List.length_map, hRotLen, hStepMatch0.1]) fun k hk1 hk2 => by
        have hK : k < d := by simpa [hTCyc] using hk2
        have hKL : k < (W0.drop ((sh0 + sh2) % s) ++ W0.take ((sh0 + sh2) % s)).length := by rw [hRotLen, hEqS]; exact hK
        have hR : (W0.drop ((sh0 + sh2) % s) ++ W0.take ((sh0 + sh2) % s))[k]'hKL =
            W0.getD ((sh0 + (k + sh2) % d) % s) 0 := by
          rw [← getD0 hKL, hRotAt _ k (Nat.mod_lt _ hsP) (by rw [hEqS]; exact hK)]
          congr 1; rw [Nat.mod_add_mod, Nat.add_assoc, show sh2 + k = k + sh2 by omega, hEqS, Nat.add_mod_mod]
        have hW := congrArg (fun xs => xs.getD ((k + sh2) % d) 0) hRel0
        rw [getD0 (by rw [List.length_map, hRotLen, hEqS]; exact Nat.mod_lt _ hdP), List.getElem_map,
            ← getD0 (by rw [hRotLen, hEqS]; exact Nat.mod_lt _ hdP), hRotAt sh0 _ hSh0Lt (by rw [hEqS]; exact Nat.mod_lt _ hdP)] at hW
        have hTAt : T.getD ((k + sh2) % d) 0 = (k + sh2) % d := by
          rw [hTCyc, getD0 (by rw [List.length_range]; exact Nat.mod_lt _ hdP), List.getElem_range]
        rw [hTAt] at hW
        have hMemW : W0.getD ((sh0 + (k + sh2) % d) % s) 0 ∈ mp0 := by
          have hWlt : W0.getD ((sh0 + (k + sh2) % d) % s) 0 < d := by
            rw [getD0 (by rw [hW0Len]; exact Nat.mod_lt _ hsP)]; exact hW0Lt _ (List.getElem_mem _)
          have hInj : Function.Injective (fun j : Fin mp0.length =>
              (⟨mp0[j], hMp0Lt _ (List.getElem_mem j.isLt)⟩ : Fin d)) :=
            fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hMp0Nd).mp (congrArg Fin.val h))
          obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj, by simp [hMp0Len]⟩).2 ⟨_, hWlt⟩
          have hjv : mp0[j.val]'j.isLt = W0.getD ((sh0 + (k + sh2) % d) % s) 0 := congrArg Fin.val hj
          rw [← hjv]; exact List.getElem_mem j.isLt
        have hEl : mp'[k]'(by simp [mp', hK]) = W0.getD ((sh0 + (k + sh2) % d) % s) 0 := by
          simp only [mp', List.getElem_map, List.getElem_range]
          rw [getD0 (by rw [hMp0Len]; exact Nat.mod_lt (k + sh2) hdP)]
          have hIdx := List.idxOf_lt_length_of_mem hMemW
          exact (by congr 1; exact hW.symm : mp0[(k + sh2) % d]'_ = mp0[mp0.idxOf _]'hIdx).trans (List.getElem_idxOf hIdx)
        rw [List.getElem_map]
        have hTK : T[k]'hk2 = k := by rw [← getD0 hk2, hTCyc, getD0 (by rw [List.length_range]; exact hK), List.getElem_range]
        exact (congrArg mp'.idxOf (hR.trans hEl.symm)).trans ((List.Nodup.idxOf_getElem hNd' k (by simp [mp', hK])).trans hTK.symm)
    exact ⟨mp', Nat.mod_lt _ hsP, hNd', by simp [mp'], fun _ hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rw [getD0 (by rw [hMp0Len]; exact Nat.mod_lt _ hdP)]; exact hMp0Lt _ (List.getElem_mem _),
      hRel', hZ⟩
  rcases hD45 with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at hTMem ⊢
    have hfCases : f = 0 ∨ f = 1 ∨ f = 2 := by have := hFLe; simp at this; omega
    rcases hfCases with hf | hf | hf
    · rw [hf] at hTMem ⊢; simp only [d4WalkTemplates, List.mem_cons, List.not_mem_nil, or_false] at hTMem
      rcases hTMem with rfl | rfl
      · simpa only [beq_self_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [] [3, 1, 1, 1] [(0, 1), (0, 2), (0, 3)]
          (by rw [hf]; simp [d4CoreSpecs]) List.nodup_nil (fun i => Fin.elim0 i)
          ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
           fun j => Fin.elim0 j, fun v hv => by
            unfold deepDddCount; rw [Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hf.le), Nat.add_zero]
            interval_cases v <;> decide⟩
      · simpa only [beq_self_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [] [2, 1, 2, 1] [(0, 1), (0, 2), (2, 3)]
          (by rw [hf]; simp [d4CoreSpecs]) List.nodup_nil (fun i => Fin.elim0 i)
          ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
           fun j => Fin.elim0 j, fun v hv => by
            unfold deepDddCount; rw [Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hf.le), Nat.add_zero]
            interval_cases v <;> decide⟩
    · rw [hf] at hTMem ⊢; simp only [d4WalkTemplates, List.mem_singleton] at hTMem; subst hTMem
      have hNe (i j : Nat) (hi : i < 4) (hj : j < 4) (h : i ≠ j) :
          eD.getD (mp0.getD i 0) dflt ≠ eD.getD (mp0.getD j 0) dflt :=
        fun e => h (congrArg Fin.val (hZ0Inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e))
      obtain ⟨f0, hf0, hD0⟩ := ddd_tri_of_f1 hf (hNe 3 0 (by decide) (by decide) (by decide))
        (hNe 3 2 (by decide) (by decide) (by decide))
        (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide))
        (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide))
      simpa only [beq_self_eq_true, ↓reduceIte, hf] using
        hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 2, 3)] [3, 1, 2, 2]
        [(0, 1), (0, 2), (0, 3), (2, 3)] (by rw [hf]; simp [d4CoreSpecs]) (List.nodup_singleton _)
        (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
        ⟨fun _ => f0, fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl,
         fun j => by fin_cases j; exact hD0,
         fun v hv => by
          rw [hDddCntOf _ [(0, 2, 3)] (fun _ => f0) (fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl)
            (fun _ => hf0) (by simpa using hf.symm) (fun j => by fin_cases j; exact hD0) v hv rfl
            (fun t ht => by simp at ht; subst ht; decide)]
          interval_cases v <;> decide⟩
    · rw [hf] at hTMem ⊢; simp only [d4WalkTemplates, List.mem_singleton] at hTMem; subst hTMem
      have hNe (i j : Nat) (hi : i < 4) (hj : j < 4) (h : i ≠ j) :
          eD.getD (mp0.getD i 0) dflt ≠ eD.getD (mp0.getD j 0) dflt :=
        fun e => h (congrArg Fin.val (hZ0Inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e))
      rcases four_cycle_ddd_split hf (hNe 0 1 (by decide) (by decide) (by decide))
          (hNe 0 2 (by decide) (by decide) (by decide)) (hNe 0 3 (by decide) (by decide) (by decide))
          (hNe 1 2 (by decide) (by decide) (by decide)) (hNe 1 3 (by decide) (by decide) (by decide))
          (hNe 2 3 (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 3) (b := 0) (by decide) (by decide) (by decide) (by decide)) with
        ⟨f0, hf0, f1, hf1, h01, hD0, hD1⟩ | ⟨f0, hf0, f1, hf1, h01, hD0, hD1⟩
      · simpa only [beq_self_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 1, 2), (0, 2, 3)] [3, 2, 3, 2]
          [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)] (by rw [hf]; simp [d4CoreSpecs])
          (List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩)
          (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; exact Bool.false_ne_true h))
          ⟨fun j => if j.val = 0 then f0 else f1,
           fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01,
           fun j => by fin_cases j <;> simp [hD0, hD1],
           fun v hv => by
            rw [hDddCntOf _ [(0, 1, 2), (0, 2, 3)] (fun j => if j.val = 0 then f0 else f1)
              (fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01)
              (fun j => by fin_cases j <;> simp [hf0, hf1])
              (by simpa using hf.symm) (fun j => by fin_cases j <;> simp [hD0, hD1])
              v hv rfl (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide)]
            interval_cases v <;> decide⟩
      · obtain ⟨mp', hSh', hNd', hLn', hLt', hRel', hZ'⟩ := hDddShift 1 (by decide) (by decide)
        simpa only [beq_self_eq_true, ↓reduceIte, hf] using
          hFinish ((sh0 + 1) % s) hSh' mp' hNd' hLn' hLt' hRel' [(0, 1, 2), (0, 2, 3)] [3, 2, 3, 2]
          [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)] (by rw [hf]; simp [d4CoreSpecs])
          (List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩)
          (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; exact Bool.false_ne_true h))
          ⟨fun j => if j.val = 0 then f0 else f1,
           fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01,
           fun j => by
            fin_cases j
            · change dirE f0 = {(eD.getD (mp'.getD 0 0) dflt, eD.getD (mp'.getD 1 0) dflt),
                (eD.getD (mp'.getD 1 0) dflt, eD.getD (mp'.getD 2 0) dflt),
                (eD.getD (mp'.getD 2 0) dflt, eD.getD (mp'.getD 0 0) dflt)}
              rw [hZ' 0 (by decide), hZ' 1 (by decide), hZ' 2 (by decide)]; exact hD0
            · change dirE f1 = {(eD.getD (mp'.getD 0 0) dflt, eD.getD (mp'.getD 2 0) dflt),
                (eD.getD (mp'.getD 2 0) dflt, eD.getD (mp'.getD 3 0) dflt),
                (eD.getD (mp'.getD 3 0) dflt, eD.getD (mp'.getD 0 0) dflt)}
              rw [hZ' 0 (by decide), hZ' 2 (by decide), hZ' 3 (by decide)]; exact hD1,
           fun v hv => by
            rw [hZ' v hv, hDddCntOf _ [(1, 2, 3), (1, 3, 0)] (fun j => if j.val = 0 then f0 else f1)
              (fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01)
              (fun j => by fin_cases j <;> simp [hf0, hf1])
              (by simpa using hf.symm) (fun j => by fin_cases j <;> simp [hD0, hD1])
              ((v + 1) % 4) (Nat.mod_lt _ (by decide)) rfl (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide)]
            interval_cases v <;> decide⟩
  · simp only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hTMem ⊢
    have hfCases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by have := hFLe; simp at this; omega
    have hNe (i j : Nat) (hi : i < 5) (hj : j < 5) (h : i ≠ j) :
        eD.getD (mp0.getD i 0) dflt ≠ eD.getD (mp0.getD j 0) dflt :=
      fun e => h (congrArg Fin.val (hZ0Inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e))
    rcases hfCases with hf | hf | hf | hf
    · rw [hf] at hTMem ⊢; simp only [d5WalkTemplates, List.mem_cons, List.not_mem_nil, or_false] at hTMem
      rcases hTMem with rfl | rfl | rfl
      · simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [] [4, 1, 1, 1, 1]
          [(0, 1), (0, 2), (0, 3), (0, 4)] (by rw [hf]; simp [d5CoreSpecs]) List.nodup_nil (fun i => Fin.elim0 i)
          ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
           fun j => Fin.elim0 j, fun v hv => by
            unfold deepDddCount; rw [Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hf.le), Nat.add_zero]
            interval_cases v <;> decide⟩
      · simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [] [3, 1, 1, 2, 1]
          [(0, 1), (0, 2), (0, 3), (3, 4)] (by rw [hf]; simp [d5CoreSpecs]) List.nodup_nil (fun i => Fin.elim0 i)
          ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
           fun j => Fin.elim0 j, fun v hv => by
            unfold deepDddCount; rw [Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hf.le), Nat.add_zero]
            interval_cases v <;> decide⟩
      · simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [] [2, 1, 2, 2, 1]
          [(0, 1), (0, 2), (2, 3), (3, 4)] (by rw [hf]; simp [d5CoreSpecs]) List.nodup_nil (fun i => Fin.elim0 i)
          ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
           fun j => Fin.elim0 j, fun v hv => by
            unfold deepDddCount; rw [Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hf.le), Nat.add_zero]
            interval_cases v <;> decide⟩
    · rw [hf] at hTMem ⊢; simp only [d5WalkTemplates, List.mem_cons, List.not_mem_nil, or_false] at hTMem
      rcases hTMem with rfl | rfl | rfl
      · obtain ⟨f0, hf0, hD0⟩ := ddd_tri_of_f1 hf (hNe 4 0 (by decide) (by decide) (by decide))
          (hNe 4 3 (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 3) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 3) (b := 4) (by decide) (by decide) (by decide) (by decide))
        simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 3, 4)] [4, 1, 1, 2, 2]
          [(0, 1), (0, 2), (0, 3), (0, 4), (3, 4)] (by rw [hf]; simp [d5CoreSpecs]) (List.nodup_singleton _)
          (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
          ⟨fun _ => f0, fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl,
           fun j => by fin_cases j; exact hD0,
           fun v hv => by
            rw [hDddCntOf _ [(0, 3, 4)] (fun _ => f0) (fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl)
              (fun _ => hf0) (by simpa using hf.symm) (fun j => by fin_cases j; exact hD0) v hv rfl
              (fun t ht => by simp at ht; subst ht; decide)]
            interval_cases v <;> decide⟩
      · obtain ⟨f0, hf0, hD0⟩ := ddd_tri_of_f1 hf (hNe 2 4 (by decide) (by decide) (by decide))
          (hNe 2 0 (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 4) (b := 0) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide))
        have hD0' : dirE f0 = {(eD.getD (mp0.getD 0 0) dflt, eD.getD (mp0.getD 2 0) dflt),
            (eD.getD (mp0.getD 2 0) dflt, eD.getD (mp0.getD 4 0) dflt),
            (eD.getD (mp0.getD 4 0) dflt, eD.getD (mp0.getD 0 0) dflt)} := by
          rw [hD0]; exact Finset.ext fun q => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl),
                   by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl⟩
        simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 2, 4)] [3, 1, 3, 1, 2]
          [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4)] (by rw [hf]; simp [d5CoreSpecs]) (List.nodup_singleton _)
          (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
          ⟨fun _ => f0, fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl,
           fun j => by fin_cases j; exact hD0',
           fun v hv => by
            rw [hDddCntOf _ [(0, 2, 4)] (fun _ => f0) (fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl)
              (fun _ => hf0) (by simpa using hf.symm) (fun j => by fin_cases j; exact hD0') v hv rfl
              (fun t ht => by simp at ht; subst ht; decide)]
            interval_cases v <;> decide⟩
      · obtain ⟨f0, hf0, hD0⟩ := ddd_tri_of_f1 hf (hNe 4 2 (by decide) (by decide) (by decide))
          (hNe 4 3 (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 3) (b := 4) (by decide) (by decide) (by decide) (by decide))
        simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(2, 3, 4)] [2, 1, 3, 2, 2]
          [(0, 1), (0, 2), (2, 3), (3, 4), (2, 4)] (by rw [hf]; simp [d5CoreSpecs]) (List.nodup_singleton _)
          (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
          ⟨fun _ => f0, fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl,
           fun j => by fin_cases j; exact hD0,
           fun v hv => by
            rw [hDddCntOf _ [(2, 3, 4)] (fun _ => f0) (fun j1 j2 _ => by fin_cases j1; fin_cases j2; rfl)
              (fun _ => hf0) (by simpa using hf.symm) (fun j => by fin_cases j; exact hD0) v hv rfl
              (fun t ht => by simp at ht; subst ht; decide)]
            interval_cases v <;> decide⟩
    · rw [hf] at hTMem ⊢; simp only [d5WalkTemplates, List.mem_cons, List.not_mem_nil, or_false] at hTMem
      rcases hTMem with rfl | rfl
      · rcases four_cycle_ddd_split hf (hNe 0 2 (by decide) (by decide) (by decide))
            (hNe 0 3 (by decide) (by decide) (by decide)) (hNe 0 4 (by decide) (by decide) (by decide))
            (hNe 2 3 (by decide) (by decide) (by decide)) (hNe 2 4 (by decide) (by decide) (by decide))
            (hNe 3 4 (by decide) (by decide) (by decide))
            (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide))
            (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide))
            (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 3) (b := 4) (by decide) (by decide) (by decide) (by decide))
            (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 4) (b := 0) (by decide) (by decide) (by decide) (by decide)) with
          ⟨f0, hf0, f1, hf1, h01, hD0, hD1⟩ | ⟨f0, hf0, f1, hf1, h01, hD0, hD1⟩
        · simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
            hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 2, 3), (0, 3, 4)] [4, 1, 2, 3, 2]
            [(0, 1), (0, 2), (0, 3), (0, 4), (2, 3), (3, 4)] (by rw [hf]; simp [d5CoreSpecs])
            (List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩)
            (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; exact Bool.false_ne_true h))
            ⟨fun j => if j.val = 0 then f0 else f1,
             fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01,
             fun j => by fin_cases j <;> simp [hD0, hD1],
             fun v hv => by
              rw [hDddCntOf _ [(0, 2, 3), (0, 3, 4)] (fun j => if j.val = 0 then f0 else f1)
                (fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01)
                (fun j => by fin_cases j <;> simp [hf0, hf1])
                (by simpa using hf.symm) (fun j => by fin_cases j <;> simp [hD0, hD1])
                v hv rfl (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide)]
              interval_cases v <;> decide⟩
        · have hD1' : dirE f1 = {(eD.getD (mp0.getD 0 0) dflt, eD.getD (mp0.getD 2 0) dflt),
              (eD.getD (mp0.getD 2 0) dflt, eD.getD (mp0.getD 4 0) dflt),
              (eD.getD (mp0.getD 4 0) dflt, eD.getD (mp0.getD 0 0) dflt)} := by
            rw [hD1]; exact Finset.ext fun q => by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl,
                     by rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
          simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
            hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 2, 4), (2, 3, 4)] [3, 1, 3, 2, 3]
            [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4), (3, 4)] (by rw [hf]; simp [d5CoreSpecs])
            (List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩)
            (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; exact Bool.false_ne_true h))
            ⟨fun j => if j.val = 0 then f1 else f0,
             fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01,
             fun j => by fin_cases j <;> simp [hD0, hD1'],
             fun v hv => by
              rw [hDddCntOf _ [(0, 2, 4), (2, 3, 4)] (fun j => if j.val = 0 then f1 else f0)
                (fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01)
                (fun j => by fin_cases j <;> simp [hf0, hf1])
                (by simpa using hf.symm) (fun j => by fin_cases j <;> simp [hD0, hD1'])
                v hv rfl (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide)]
              interval_cases v <;> decide⟩
      · obtain ⟨f0, hf0, f1, hf1, h01, hD0, hD1⟩ := ddd_bowtie_of_f2 hf
          (hNe 0 1 (by decide) (by decide) (by decide)) (hNe 0 2 (by decide) (by decide) (by decide))
          (hNe 0 3 (by decide) (by decide) (by decide)) (hNe 0 4 (by decide) (by decide) (by decide))
          (hNe 1 2 (by decide) (by decide) (by decide)) (hNe 1 3 (by decide) (by decide) (by decide))
          (hNe 1 4 (by decide) (by decide) (by decide)) (hNe 2 3 (by decide) (by decide) (by decide))
          (hNe 2 4 (by decide) (by decide) (by decide)) (hNe 3 4 (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 2) (b := 0) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 0) (b := 3) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 3) (b := 4) (by decide) (by decide) (by decide) (by decide))
          (hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := 4) (b := 0) (by decide) (by decide) (by decide) (by decide))
        simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
          hFinish sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 [(0, 1, 2), (0, 3, 4)] [4, 2, 2, 2, 2]
          [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)] (by rw [hf]; simp [d5CoreSpecs])
          (List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩)
          (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; exact Bool.false_ne_true h))
          ⟨fun j => if j.val = 0 then f0 else f1,
           fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01,
           fun j => by fin_cases j <;> simp [hD0, hD1],
           fun v hv => by
            rw [hDddCntOf _ [(0, 1, 2), (0, 3, 4)] (fun j => if j.val = 0 then f0 else f1)
              (fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> (try exact rfl) <;> simp only [↓reduceIte, show ¬(1 = 0) by decide] at hE <;> first | exact absurd hE h01 | exact absurd hE.symm h01)
              (fun j => by fin_cases j <;> simp [hf0, hf1])
              (by simpa using hf.symm) (fun j => by fin_cases j <;> simp [hD0, hD1])
              v hv rfl (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> decide)]
            interval_cases v <;> decide⟩
    · rw [hf] at hTMem ⊢; simp only [d5WalkTemplates, List.mem_singleton] at hTMem; subst hTMem
      let z5 : Fin 5 → Fin D.m := fun i => eD.getD (mp0.getD i.val 0) dflt
      have hNoDds : ∀ fc ∈ ddsFaces D, ∀ i j : Fin 5, (z5 i, z5 j) ∈ dirE fc → i = finRotate 5 j := by
        intro fc hfc i j hDir
        obtain ⟨tRaw, htRaw, hFt⟩ := hFaceSurj fc hfc
        have hEqS : s = 5 := by have := hStepMatch0.1; simp at this; exact this.symm
        let k := (tRaw + s - sh0) % s; have hkL : k < s := Nat.mod_lt _ hsP
        have hM : (sh0 + k) % s = tRaw := by
          dsimp [k]; rw [Nat.add_mod_mod, show sh0 + (tRaw + s - sh0) = tRaw + s by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (htRaw.trans_eq hStpLen)]
        have hkM : (sh0 + k) % s < stp.length := by rw [hStpLen]; exact Nat.mod_lt _ hsP
        have hFk : (stp[(sh0 + k) % s]'hkM).face = fc := by simpa [hM] using hFt
        have hD := ddsFace_dir_star dr (dr.fin (stp[(sh0 + k) % s]'hkM).off) (stp[(sh0 + k) % s]'hkM).r (stp[(sh0 + k) % s]'hkM).hrLt
        change dirE (stp[(sh0 + k) % s]'hkM).face = _ at hD; rw [hFk] at hD
        rw [hD] at hDir; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hDir
        rcases hDir with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact absurd (show z5 i ∈ ShellSites D by rw [h1]; exact dr.hS _) (fun hs => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (hZ0Mem i.val i.isLt))
        · have hTr : ∀ x < 5, [0, 1, 2, 3, 4].getD x 0 = x := by intro x hx; interval_cases x <;> rfl
          have hV : (stp[(sh0 + k) % s]'hkM).v = z5 ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
            have h0 := hStepMatch0.2.2.2.1 k hkL
            simpa only [hEqS, hTr ((k + 1) % 5) (Nat.mod_lt _ (by decide))] using h0
          have hU : (stp[(sh0 + k) % s]'hkM).u = z5 ⟨k, hEqS ▸ hkL⟩ := by
            have h0 := hStepMatch0.2.2.1 k hkL
            simpa only [hEqS, hTr k (hEqS ▸ hkL)] using h0
          have hiE : i = ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩ := hZ0Inj (h1.trans hV)
          have hjE : j = ⟨k, hEqS ▸ hkL⟩ := hZ0Inj (h2.trans hU)
          rw [hiE, hjE]; exact Fin.ext (by rw [finRotate_val])
        · exact absurd (show z5 j ∈ ShellSites D by rw [h2]; exact dr.hS _) (fun hs => Finset.disjoint_left.mp (disjoint_shell_deep D) hs (hZ0Mem j.val j.isLt))
      obtain ⟨ap, f0, f1, f2, hf0, hf1, hf2, h01, h02, h12, hD0, hD1, hD2⟩ :=
        five_cycle_ddd_split hf z5 hZ0Inj
          (fun v hv => let ⟨i, hi, hE⟩ := hZ0Surj v hv; Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hE⟩)
          hNoDds
          (fun i => by
            have hi := hOwInDdd sh0 hSh0Lt mp0 hMp0Nd hMp0Len hMp0Lt hRel0 (a := i.val) (b := (finRotate 5 i).val)
              i.isLt (finRotate 5 i).isLt
              (by fin_cases i <;> decide) (by fin_cases i <;> decide)
            simpa [z5] using hi)
      obtain ⟨mp', hSh', hNd', hLn', hLt', hRel', hZ'⟩ := hDddShift ap.val ap.isLt (by decide)
      have hZ5 (i : Fin 5) : eD.getD (mp'.getD i.val 0) dflt = z5 (ap + i) := by
        rw [hZ' i.val i.isLt]; dsimp [z5]; congr 2; change (i.val + ap.val) % 5 = (ap.val + i.val) % 5; rw [Nat.add_comm]
      have hZ5n (i : Nat) (hi : i < 5) : eD.getD (mp'.getD i 0) dflt = z5 (ap + ⟨i, hi⟩) := hZ5 ⟨i, hi⟩
      simpa only [show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hf] using
        hFinish ((sh0 + ap.val) % s) hSh' mp' hNd' hLn' hLt' hRel'
        [(0, 1, 2), (0, 2, 3), (0, 3, 4)] [4, 2, 3, 3, 2]
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)] (by rw [hf]; simp [d5CoreSpecs])
        (List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩)
        (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (intro h; exact Bool.false_ne_true h))
        ⟨fun j => if j.val = 0 then f0 else if j.val = 1 then f1 else f2,
         fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> dsimp only at hE <;> first | rfl | exact absurd hE h01 | exact absurd hE.symm h01 | exact absurd hE h02 | exact absurd hE.symm h02 | exact absurd hE h12 | exact absurd hE.symm h12,
         fun j => by
          fin_cases j
          · change dirE f0 = {(eD.getD (mp'.getD 0 0) dflt, eD.getD (mp'.getD 1 0) dflt),
              (eD.getD (mp'.getD 1 0) dflt, eD.getD (mp'.getD 2 0) dflt),
              (eD.getD (mp'.getD 2 0) dflt, eD.getD (mp'.getD 0 0) dflt)}
            rw [hZ5n 0 (by decide), hZ5n 1 (by decide), hZ5n 2 (by decide), show ap + ⟨0, by decide⟩ = ap from add_zero ap]; exact hD0
          · change dirE f1 = {(eD.getD (mp'.getD 0 0) dflt, eD.getD (mp'.getD 2 0) dflt),
              (eD.getD (mp'.getD 2 0) dflt, eD.getD (mp'.getD 3 0) dflt),
              (eD.getD (mp'.getD 3 0) dflt, eD.getD (mp'.getD 0 0) dflt)}
            rw [hZ5n 0 (by decide), hZ5n 2 (by decide), hZ5n 3 (by decide), show ap + ⟨0, by decide⟩ = ap from add_zero ap]; exact hD1
          · change dirE f2 = {(eD.getD (mp'.getD 0 0) dflt, eD.getD (mp'.getD 3 0) dflt),
              (eD.getD (mp'.getD 3 0) dflt, eD.getD (mp'.getD 4 0) dflt),
              (eD.getD (mp'.getD 4 0) dflt, eD.getD (mp'.getD 0 0) dflt)}
            rw [hZ5n 0 (by decide), hZ5n 3 (by decide), hZ5n 4 (by decide), show ap + ⟨0, by decide⟩ = ap from add_zero ap]; exact hD2,
         fun v hv => by
          rw [hZ' v hv, hDddCntOf _ [(ap.val, (ap + 1).val, (ap + 2).val),
              (ap.val, (ap + 2).val, (ap + 3).val), (ap.val, (ap + 3).val, (ap + 4).val)]
            (fun j => if j.val = 0 then f0 else if j.val = 1 then f1 else f2)
            (fun j1 j2 hE => by fin_cases j1 <;> fin_cases j2 <;> dsimp only at hE <;> first | rfl | exact absurd hE h01 | exact absurd hE.symm h01 | exact absurd hE h02 | exact absurd hE.symm h02 | exact absurd hE h12 | exact absurd hE.symm h12)
            (fun j => by fin_cases j <;> simp [hf0, hf1, hf2])
            (by simpa using hf.symm)
            (fun j => by
              fin_cases j
              · exact hD0
              · exact hD1
              · exact hD2)
            ((v + ap.val) % 5) (Nat.mod_lt _ (by decide)) rfl
            (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> exact ⟨Fin.isLt _, Fin.isLt _, Fin.isLt _⟩)]
          fin_cases ap <;> interval_cases v <;> decide⟩

/-! ## Section 5: `clean_ring_d45`, `ear1_ring_d4`, All `5/5` Class Theorems & Unified Dispatcher -/

private lemma d4_ddd_le_two' (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30) (hd4 : deepCount D = 4) :
    (dddFaces D).card ≤ 2 := by
  classical
  have hELe : (DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D).card ≤ 6 :=
    (Finset.card_le_card (show DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepVoronoiEdges D ⊆ (DeepSites D).powersetCard 2 from
      fun e he => Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,
        ((DiskCovering.Geometry.UnitDiskVoronoi.mem_voronoiEdges_iff D.center e).mp
          (Finset.mem_filter.mp he).1).1⟩)).trans
      (by rw [Finset.card_powersetCard, DeepSites_card, hd4]; decide)
  have hDC := (deep_edge_face_double_count D).1
  have hD := (deep_edge_face_double_count D).2 (deep_euler_of_connected D hT (deepGraphConnected_of_m30 D hT hm30)).1
  rw [hd4] at hD; by_contra hGt; have hF3 : (dddFaces D).card = 3 := by omega
  have hAll : ∃ z ∈ DeepSites D, ∀ f ∈ dddFaces D, z ∈ f.val := by
    by_contra hNo; push Not at hNo
    have hC := (Finset.card_le_card (show DeepSites D ⊆ (dddFaces D).biUnion (fun f => DeepSites D \ f.val) from
      fun z hz => let ⟨f, hf, hnf⟩ := hNo z hz; Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_sdiff.mpr ⟨hz, hnf⟩⟩)).trans
      Finset.card_biUnion_le
    rw [Finset.sum_congr rfl (fun f hf => by
          rw [Finset.card_sdiff_of_subset ((mem_dddFaces_iff D f).mp hf), DeepSites_card, hd4, f.card]),
        Finset.sum_const, smul_eq_mul, hF3, DeepSites_card, hd4] at hC; omega
  obtain ⟨z, hzD, hzAll⟩ := hAll
  have hDdd3 : deepDddCount D z = 3 := by
    unfold deepDddCount
    have hSub : dddFaces D ⊆ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.incidentFaces D z :=
      fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzAll f hf⟩
    rw [Finset.inter_eq_right.mpr hSub, hF3]
  have hDD3 : deepDegree D z ≤ 3 :=
    (Finset.card_le_card (show neighbors D.center z ∩ DeepSites D ⊆ (DeepSites D).erase z from
      fun _ hw => Finset.mem_erase.mpr ⟨(mem_neighbors.mp (Finset.mem_inter.mp hw).1).1.symm,
        (Finset.mem_inter.mp hw).2⟩)).trans
      (by rw [Finset.card_erase_of_mem hzD, DeepSites_card, hd4])
  have hDds0 : DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.deepDdsCount D z = 0 := by
    have := deep_dss_run_n2_n3_on_cover D hzD; omega
  have hzInt := DeepSites_subset_interior D hzD; have hk4 := interior_degree_ge_four D hzInt
  have hzNb := (mem_interiorSites_iff D z).mp hzInt
  obtain ⟨u, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle (k := siteDegree D z)
    D.normalizedCover hzNb rfl
  have huInj : Function.Injective (fun i => (u i).val) := fun i j h =>
    F.injective (by rw [(hcyc i).2, (hcyc j).2, Subtype.ext h])
  have hImg : Finset.univ.image (fun i => (u i).val) = neighbors D.center z :=
    Finset.eq_of_subset_of_card_le (fun _ hw => let ⟨i, _, hi⟩ := Finset.mem_image.mp hw; hi ▸ mem_neighbors.mpr (u i).property)
      (by rw [Finset.card_image_of_injective _ huInj, Finset.card_univ, Fintype.card_fin]; rfl)
  obtain ⟨f0, hf0⟩ := Finset.card_pos.mp (show 0 < (dddFaces D).card by omega)
  obtain ⟨w, hwF, hwNe⟩ : ∃ w ∈ f0.val, w ≠ z :=
    let ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (f0.val.erase z).card by
      rw [Finset.card_erase_of_mem (hzAll f0 hf0), f0.card]; decide)
    ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
  obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp
    (hImg.symm ▸ mem_neighbors.mpr (adjacent_of_face D f0 hwNe.symm (hzAll f0 hf0) hwF))
  obtain ⟨i0, hi0⟩ : ∃ i0, (u i0).val ∉ DeepSites D := by
    by_contra hA; push Not at hA
    have hLe := (Finset.card_le_card (show neighbors D.center z ⊆ neighbors D.center z ∩ DeepSites D from
      fun x hx => let ⟨i, _, hi⟩ := Finset.mem_image.mp (hImg.symm ▸ hx); Finset.mem_inter.mpr ⟨hx, hi ▸ hA i⟩)).trans hDD3
    exact absurd hLe (by change ¬siteDegree D z ≤ 3; omega)
  have hTrans : ∃ i : Fin (siteDegree D z),
      (u i).val ∈ DeepSites D ∧ (u (finRotate (siteDegree D z) i)).val ∉ DeepSites D := by
    have hP : ∀ m, (u ((finRotate (siteDegree D z))^[m] i1)).val ∉ DeepSites D →
        ∃ i, (u i).val ∈ DeepSites D ∧ (u (finRotate (siteDegree D z) i)).val ∉ DeepSites D := fun m => by
      induction m with
      | zero => intro h; exact (h (hi1 ▸ (mem_dddFaces_iff D f0).mp hf0 hwF)).elim
      | succ r ih => intro h
                     by_cases hr : (u ((finRotate (siteDegree D z))^[r] i1)).val ∈ DeepSites D
                     · exact ⟨_, hr, by simpa [Function.iterate_succ_apply'] using h⟩
                     · exact ih hr
    have hIter (m : Nat) : ((finRotate (siteDegree D z))^[m] i1).val = (i1.val + m) % siteDegree D z := by
      induction m with
      | zero => simp [Nat.mod_eq_of_lt i1.isLt]
      | succ r ih => rw [Function.iterate_succ_apply', finRotate_val, ih]; simp [Nat.mod_add_mod, Nat.add_assoc]
    exact hP ((i0.val + siteDegree D z - i1.val) % siteDegree D z)
      (by rwa [show (finRotate (siteDegree D z))^[(i0.val + siteDegree D z - i1.val) % siteDegree D z] i1 = i0 from
        Fin.ext (by rw [hIter, Nat.add_mod_mod, show i1.val + (i0.val + siteDegree D z - i1.val) = i0.val + siteDegree D z by have := i1.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt])])
  obtain ⟨i, hD1, hN2⟩ := hTrans
  have hFV : (F i).val.val = {z, (u i).val, (u (finRotate (siteDegree D z) i)).val} := by
    rw [(hcyc i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hzNb (u i)).complete_faces, (hcyc i).1]
  exact Finset.card_ne_zero.mpr ⟨(F i).val, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hFV]; simp⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hSub : ({z, (u i).val} : Finset _) = (F i).val.val ∩ DeepSites D := Finset.ext fun x => by
        rw [Finset.mem_inter, hFV]; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, hzD⟩; exact ⟨Or.inr (Or.inl rfl), hD1⟩,
          fun ⟨h1, h2⟩ => h1.elim Or.inl fun h => h.elim Or.inr fun h3 => (hN2 (h3 ▸ h2)).elim⟩
      rw [← hSub, Finset.card_pair (u i).property.1]⟩⟩⟩ hDds0

private lemma ring_fout_eq' {D : C30} (C : SimpleCycle (deepRingEdges D))
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext)
    (hPrev : ∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev)
    (i : Fin C.length) : (st i).fOut = (st (finRotate C.length i)).fIn :=
  directed_edge_unique D.normalizedCover _ _ (C.vertex i, C.vertex (finRotate C.length i))
    (by rw [hNext i]; exact (st i).fOut_dir)
    (by have hP := hPrev (finRotate C.length i); rw [(finRotate C.length).symm_apply_apply] at hP
        rw [hP]; exact (st _).fIn_dir)

private lemma ring_fout_inj' {D : C30} (C : SimpleCycle (deepRingEdges D))
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    (hGe4 : 4 ≤ C.length)
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext) :
    Function.Injective (fun i : Fin C.length => (st i).fOut) := fun i j hij => by
  dsimp only at hij
  have hVal : ({(st i).vR, C.vertex i, C.vertex (finRotate C.length i)} : Finset (Fin D.m)) =
      {(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} := by
    have h1 := (st i).fOut_val; rw [← hNext i] at h1
    have h2 := (st j).fOut_val; rw [← hNext j] at h2; rw [← h1, ← h2, hij]
  have hiM : C.vertex i ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset _) := by
    rw [← hVal]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hiM
  rcases hiM with hD | hEq | hSwap
  · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS i) (hD.symm ▸ (st j).vR_mem)).elim
  · exact C.vertex_injective hEq
  · have hiN : C.vertex (finRotate C.length i) ∈ ({(st j).vR, C.vertex j, C.vertex (finRotate C.length j)} : Finset _) := by
      rw [← hVal]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiN
    rcases hiN with hD | hRev | hEqN
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (hD.symm ▸ (st j).vR_mem)).elim
    · have hDirI : (C.vertex i, C.vertex (finRotate C.length i)) ∈ dirE (st i).fOut := by
        rw [hNext i]; exact (st i).fOut_dir
      have hDirJ : (C.vertex j, C.vertex (finRotate C.length j)) ∈ dirE (st i).fOut := by
        rw [hij, hNext j]; exact (st j).fOut_dir
      rw [← hSwap, ← hRev] at hDirJ
      exact (positive_no_reverse D.normalizedCover _ hDirI hDirJ).elim
    · have hv := congrArg Fin.val ((C.vertex_injective hSwap).trans (C.vertex_injective hEqN).symm)
      rw [finRotate_val] at hv; have := i.isLt
      by_cases hlt : i.val + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = C.length by omega, Nat.mod_self] at hv; omega

private lemma clean_ring_d45 (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) {K : Nat} (hK : shellCount D = K) :
    ∃ (dr : RingD D), dr.C.length = K ∧
      Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D ∧
      (∀ {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
        (h4 : t4 < (flattenCycleSteps D dr.C dr.st 0).length),
        ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u =
          ((flattenCycleSteps D dr.C dr.st 0)[t3]'(by omega)).u →
        ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u =
          ((flattenCycleSteps D dr.C dr.st 0)[t4]'(by omega)).u →
        ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u ≠
          ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u → False) ∧
      (∀ p0 : Nat, p0 < K →
        ∃ (shW : Nat) (i2f : List Nat) (ears : List (Nat × Nat)) (ei : Nat),
          i2f.length = K ∧ (∀ u < K, i2f.getD u 0 < K) ∧
          (ears = [] ∧ K = K ∧ i2f = List.range K ∧ ei = 0) ∧
          (∀ u : Fin K,
            cRing D hT ha0 hK shW ⟨i2f.getD u.val 0 % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ =
            dr.C.vertex (dr.fin (p0 + u.val))) ∧
          (∀ e : Fin ears.length, ∃ fE : D.Face,
            let (rep, fm) := ears[e]
            let sAt idx := cRing D hT ha0 hK shW ⟨idx % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
            dirE fE = {(sAt (i2f.getD rep 0), sAt fm),
                       (sAt fm, sAt (i2f.getD ((rep + 1) % K) 0)),
                       (sAt (i2f.getD ((rep + 1) % K) 0), sAt (i2f.getD rep 0))})) := by
  classical
  have hPureE : pureShellSites D = ∅ := Finset.card_eq_zero.mp
    (by have := pureShell_pocket_conservation_of_cover D hT hm30; omega)
  have hCleanOOO : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  obtain ⟨C, hCLen, st, s0, hImgDS, hNext, hPrev, hS, hVRL, hSh, _, hSumDds, hEulerD, hDdsUniq⟩ :=
    DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract.deepRing_clean_props D hT ha0 hm30 hPureE hCleanOOO hK
  have hGe4 := (deepRingEdges_cycle_covers_all D (deepGraphConnected_of_m30 D hT hm30) C).2
  have hFOutInj := ring_fout_inj' C st hS hGe4 hNext
  let dr : RingD D := ⟨C, st, hImgDS, hGe4, hS, hNext, hPrev, ring_fout_eq' C st hNext hPrev,
    hVRL, hFOutInj, hDdsUniq, hSumDds, hEulerD⟩
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hKP : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hDssImg : Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D := by
    have hCent := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
    have hPart : (centralFaces D).card =
        (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
      have hSubC {S : Finset D.Face} (hSsub : ∀ f ∈ S, f.val ⊆ D.interiorSites) : S ⊆ centralFaces D :=
        fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSsub f hf⟩
      have hDS_sub {S : Finset D.Face} (h1 : ∀ f ∈ S, 1 ≤ (f.val ∩ DeepSites D).card) : S ⊆ centralFaces D :=
        hSubC fun f hf v hv => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (h1 f hf)
          by_cases hzv : z = v
          · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
          · have hadj := adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv
            have hU := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1 (mem_neighbors.mpr hadj)
            rwa [← shell_union_deep_eq_interior D]
      have hU : centralFaces D = (sssFaces D ∪ dssFaces D) ∪ (ddsFaces D ∪ dddFaces D) := by
        apply Finset.Subset.antisymm
        · intro fc hfc
          have hLe : (fc.val ∩ DeepSites D).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans fc.card.le
          simp only [Finset.mem_union, sssFaces, dssFaces, ddsFaces, dddFaces,
            Finset.mem_filter]
          interval_cases hc : (fc.val ∩ DeepSites D).card
          · left; left; exact ⟨hfc, rfl⟩
          · left; right; exact ⟨Finset.mem_univ _, rfl⟩
          · right; left; exact ⟨Finset.mem_univ _, rfl⟩
          · right; right; exact ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.union_subset
            (Finset.union_subset (hSubC fun f hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
              (hDS_sub fun f hf => by rw [(Finset.mem_filter.mp hf).2]))
            (Finset.union_subset (hDS_sub fun f hf => by rw [(Finset.mem_filter.mp hf).2]; omega)
              (hDS_sub fun f hf => by rw [(Finset.mem_filter.mp hf).2]; omega))
      have hDisj {S1 S2 : Finset D.Face} {a b : Nat} (hab : a ≠ b)
          (h1 : ∀ f ∈ S1, (f.val ∩ DeepSites D).card = a)
          (h2 : ∀ f ∈ S2, (f.val ∩ DeepSites D).card = b) : Disjoint S1 S2 :=
        Finset.disjoint_left.mpr fun f hf1 hf2 => hab ((h1 f hf1).symm.trans (h2 f hf2))
      have hSssC : ∀ f ∈ sssFaces D, (f.val ∩ DeepSites D).card = 0 := fun _ h => (Finset.mem_filter.mp h).2
      have hDssC : ∀ f ∈ dssFaces D, (f.val ∩ DeepSites D).card = 1 := fun _ h => (Finset.mem_filter.mp h).2
      have hDdsC : ∀ f ∈ ddsFaces D, (f.val ∩ DeepSites D).card = 2 := fun _ h => (Finset.mem_filter.mp h).2
      have hDddC : ∀ f ∈ dddFaces D, (f.val ∩ DeepSites D).card = 3 := fun _ h => (Finset.mem_filter.mp h).2
      rw [hU,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hDisj (by decide) hSssC hDdsC, hDisj (by decide) hSssC hDddC⟩,
             Finset.disjoint_union_right.mpr ⟨hDisj (by decide) hDssC hDdsC, hDisj (by decide) hDssC hDddC⟩⟩),
          Finset.card_union_of_disjoint (hDisj (by decide) hSssC hDssC),
          Finset.card_union_of_disjoint (hDisj (by decide) hDdsC hDddC)]
      omega
    have hGe : K ≤ (dssFaces D).card := by
      have hc := Finset.card_le_card (show Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) ⊆ dssFaces D from
        fun _ hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (dr.st i).fOut_dss)
      rwa [Finset.card_image_of_injective _ hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
    exact dss_img_eq dr hK (cSS := 0) (by simpa using hCLen) (by have := dr.hEulerD; omega)
  have hOutEq : ∀ (coeff : D.Face → ZMod 2) (cyc : Edge D.center → ZMod 2),
      (∑ f : D.Face, coeff f • faceBoundary f) = cyc →
      (∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites) →
      ∀ i : Fin dr.C.length,
        coeff (dr.st i).fOut = cyc (edgeOfAdjacent (adjacent_of_face D (dr.st i).fOut
          (a := dr.C.vertex i) (b := dr.C.vertex (finRotate dr.C.length i))
          (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (dr.st i).fOut_dir
              rwa [← dr.hNext i] at hne)
          (by rw [(dr.st i).fOut_val]; simp)
          (by rw [(dr.st i).fOut_val, ← dr.hNext i]; simp))) := fun coeff cyc hfill hint i => by
    let t : Fin K := ⟨(i.val + K - s0 % K) % K, Nat.mod_lt _ hKP⟩; let idx := t.cast hSzP.symm
    have hiK : i.val < K := hCLen ▸ i.isLt
    have hCycSh : (s0 + t.val) % K = i.val := by
      dsimp [t]; rw [Nat.add_mod_mod, show s0 + (i.val + K - s0 % K) = i.val + (s0 - s0 % K) + K by
        have := Nat.mod_le s0 K; have := Nat.mod_lt s0 hKP; omega, Nat.add_mod_right,
        show s0 - s0 % K = K * (s0 / K) by have := Nat.div_add_mod s0 K; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hiK]
    have hV1 : P.vertex idx = C.vertex i := (hSh t).trans (congrArg C.vertex (Fin.ext (by
      change (s0 + t.val) % C.length = i.val
      exact (congrArg (fun m => (s0 + t.val) % m) hCLen).trans hCycSh)))
    let tN : Fin K := ⟨(t.val + 1) % K, Nat.mod_lt _ hKP⟩
    have hV2 : P.vertex (finRotate P.size idx) = C.vertex (finRotate C.length i) :=
      (show P.vertex (finRotate P.size idx) = shellRing P (tN.cast hK.symm) by
        unfold shellRing; congr 1; exact Fin.ext (by rw [finRotate_val]; simp [idx, tN, hSzP])).trans
        ((hSh tN).trans (congrArg C.vertex (Fin.ext (by
          rw [finRotate_val]
          have h1 : (s0 + tN.val) % K = (i.val + 1) % K := by
            dsimp [tN]; rw [Nat.add_mod_mod, show s0 + (t.val + 1) = (s0 + t.val) + 1 by omega,
              ← Nat.mod_add_mod (s0 + t.val) K 1, hCycSh]
          change (s0 + tN.val) % C.length = (i.val + 1) % C.length
          exact (congrArg (fun m => (s0 + tN.val) % m) hCLen).trans
            (h1.trans (congrArg (fun m => (i.val + 1) % m) hCLen.symm))))))
    have hOv := P.outside_vertices idx; have hB := P.support_outer idx
    have hFne : P.outsideFace idx ≠ (st i).fOut := fun heq => by
      have hIn : P.support idx ∈ (st i).fOut.val := by rw [← heq, hOv]; simp
      rw [(st i).fOut_val] at hIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with hD | h1 | h2
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) hB (hD ▸ (st i).vR_mem)
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h1 ▸ hB) (hS i)
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h2 ▸ hB) (by rw [← hNext i]; exact hS _)
    have hE := coeff_two_faces' hfill (adjacent_of_face D (st i).fOut
      (a := C.vertex i) (b := C.vertex (finRotate C.length i))
      (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
          rwa [← hNext i] at hne)
      (by rw [(st i).fOut_val]; simp) (by rw [(st i).fOut_val, ← hNext i]; simp))
      hFne.symm (by rw [(st i).fOut_val]; simp) (by rw [(st i).fOut_val, ← hNext i]; simp)
      (by rw [hOv, hV1]; simp) (by rw [hOv, hV2]; simp)
    have hZ := (interior_cycle_filling_no_untouched_shell D hfill hint).1 (P.outsideFace idx)
      (P.support idx) hB (by rw [hOv]; simp)
    rwa [hZ, add_zero] at hE
  have hMono := (flatMap_finRange_lex' (fun off : Fin dr.C.length => (dr.stAt off.val).ddsF.length)
    (fun off r => (⟨off.val, off.isLt, r.val, by simp [r.isLt]⟩ : CycleDDSStep D dr.C dr.st 0))
    (fun p => (p.off, p.r)) (fun _ _ => rfl)).1
  refine ⟨dr, hCLen, hDssImg, fun h12 h23 h34 h4 ha hb hab =>
      cycle_noncrossing dr.C dr.st dr.hS (by have := dr.hGe4; omega) dr.hNext dr.hPrev hOutEq
        (fun coeff cyc hfill hint i => by
          let j := (finRotate dr.C.length).symm i
          have hRot : finRotate dr.C.length j = i := (finRotate dr.C.length).apply_symm_apply i
          exact (congrArg coeff (by have := dr.hFOutEq j; rw [hRot] at this; exact this.symm)).trans
            ((hOutEq coeff cyc hfill hint j).trans
              (congrArg cyc (Subtype.ext (by dsimp [edgeOfAdjacent]; rw [show (finRotate dr.C.length).symm i = j from rfl, hRot])))))
        hMono h12 h23 h34 h4 ha hb hab, fun p0 _ => ?_⟩
  refine ⟨(p0 + K - s0 % K) % K, List.range K, [], 0, List.length_range,
    fun u hu => by rw [getD0 (by simpa using hu), List.getElem_range]; exact hu,
    ⟨rfl, rfl, rfl, rfl⟩, fun u => ?_, fun e => absurd e.isLt (by simp)⟩
  have hAt : (List.range K).getD u.val 0 = u.val := by
    rw [getD0 (by simp [u.isLt]), List.getElem_range]
  have hL : cRing D hT ha0 hK ((p0 + K - s0 % K) % K) ⟨(List.range K).getD u.val 0 % K, Nat.mod_lt _ hKP⟩ =
      cRing D hT ha0 hK ((p0 + K - s0 % K) % K) u :=
    cRing_idx_eq D hT ha0 hK _ _ u.isLt (by rw [hAt, Nat.mod_eq_of_lt u.isLt])
  rw [hL, cRing_val_eq]
  have hT := hSh ⟨((p0 + K - s0 % K) % K + u.val) % K, Nat.mod_lt _ hKP⟩
  unfold shellRing at hT
  refine (congrArg P.vertex (Fin.ext (by simp))).trans (hT.trans (congrArg C.vertex (Fin.ext ?_)))
  dsimp [RingD.fin]; simp only [hCLen, Nat.add_mod_mod, Nat.mod_add_mod, Nat.zero_add]
  have := Nat.mod_lt s0 hKP
  rw [show s0 + (p0 + K - s0 % K + u.val) = p0 + u.val + (s0 - s0 % K) + K by
        have := Nat.mod_le s0 K; omega,
      Nat.add_mod_right, show s0 - s0 % K = K * (s0 / K) by have := Nat.div_add_mod s0 K; omega,
      Nat.add_mul_mod_self_left]
  exact congrArg ((p0 + u.val) % ·) hCLen.symm

private lemma cycle_noncrossing_ear1' {D : C30} (dr : RingD D)
    {sEar : Fin D.m} {fEar : D.Face} {iEar : Fin dr.C.length}
    (hEarShell : sEar ∈ ShellSites D) (hNotEar : ∀ i : Fin dr.C.length, dr.C.vertex i ≠ sEar)
    (hOtherEar : ∀ i : Fin dr.C.length,
      (∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
        dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val) ∨
      (i = iEar ∧ fEar ≠ (dr.st i).fOut ∧
        dr.C.vertex i ∈ fEar.val ∧ sEar ∈ fEar.val ∧ dr.C.vertex (finRotate dr.C.length i) ∈ fEar.val ∧
        ∃ fP : D.Face, fP ≠ fEar ∧ dr.C.vertex i ∈ fP.val ∧ sEar ∈ fP.val ∧ ∃ o ∈ BoundarySites D, o ∈ fP.val))
    {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (h4 : t4 < (flattenCycleSteps D dr.C dr.st 0).length)
    (haEq : ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u =
      ((flattenCycleSteps D dr.C dr.st 0)[t3]'(by omega)).u)
    (hbEq : ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u =
      ((flattenCycleSteps D dr.C dr.st 0)[t4]'(by omega)).u)
    (hab : ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u ≠
      ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u) : False := by
  let C := dr.C; let st := dr.st
  let steps := flattenCycleSteps D C st 0
  have hMono := (flatMap_finRange_lex' (fun off : Fin C.length => (dr.stAt off.val).ddsF.length)
    (fun off r => (⟨off.val, off.isLt, r.val, r.isLt⟩ : CycleDDSStep D C st 0))
    (fun p => (p.off, p.r)) (fun _ _ => rfl)).1
  have h1s : t1 < steps.length := by change t1 < (flattenCycleSteps D dr.C dr.st 0).length; omega
  have h2s : t2 < steps.length := by change t2 < (flattenCycleSteps D dr.C dr.st 0).length; omega
  have h3s : t3 < steps.length := by change t3 < (flattenCycleSteps D dr.C dr.st 0).length; omega
  have h4s : t4 < steps.length := h4
  let p1 := steps[t1]'h1s; let p2 := steps[t2]'h2s
  let p3 := steps[t3]'h3s; let p4 := steps[t4]'h4s
  let a := p1.u; let b := p2.u
  let idx (off : Nat) : Fin C.length := ⟨(0 + off) % C.length, Nat.mod_lt _ C.length_pos⟩
  have haD : a ∈ DeepSites D := (st _).ddsV_mem _ (List.getElem_mem (cycleDDSStep_idx_lt p1).1)
  have hbD : b ∈ DeepSites D := (st _).ddsV_mem _ (List.getElem_mem (cycleDDSStep_idx_lt p2).1)
  have hMonoLe {x y : Nat} (hxy : x < y) (hy : y < steps.length) :
      (steps[x]'(lt_trans hxy hy)).off ≤ (steps[y]'hy).off := by
    rcases hMono x y (lt_trans hxy hy) hy hxy with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have h12le : p1.off ≤ p2.off := hMonoLe h12 h2s
  have h23le : p2.off ≤ p3.off := hMonoLe h23 h3s
  have h34le : p3.off ≤ p4.off := hMonoLe h34 h4
  have hStepREq (q1 q2 : CycleDDSStep D C st 0) (hO : q1.off = q2.off) (hU : q1.u = q2.u) : q1.r = q2.r := by
    cases q1 with | mk o1 ho1 r1 hr1 => cases q2 with | mk o2 ho2 r2 hr2 =>
    dsimp only at hO; subst hO
    exact (List.Nodup.getElem_inj_iff (ddsV_nodup (dr.hS _) (st ⟨(0 + o1) % C.length, Nat.mod_lt _ C.length_pos⟩))).mp hU
  have h13_lt : p1.off < p3.off := by
    by_contra hge
    have hr12 := ((hMono t1 t2 h1s h2s h12).resolve_left (by change ¬p1.off < p2.off; omega)).2
    have hr23 := ((hMono t2 t3 h2s h3s h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
    have hEqR := hStepREq p1 p3 (by omega) haEq; change p1.r < p2.r at hr12; change p2.r < p3.r at hr23; omega
  have h24_lt : p2.off < p4.off := by
    by_contra hge
    have hr23 := ((hMono t2 t3 h2s h3s h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
    have hr34 := ((hMono t3 t4 h3s h4s h34).resolve_left (by change ¬p3.off < p4.off; omega)).2
    have hEqR := hStepREq p2 p4 (by omega) hbEq; change p2.r < p3.r at hr23; change p3.r < p4.r at hr34; omega
  let lenA := p3.off - p1.off + 1
  let vs : List (Fin D.m) := a :: (List.range lenA).map fun k => C.vertex (idx (p1.off + k))
  have hvsLen : 3 ≤ vs.length := by simp [vs, lenA]; omega
  have hidx_inj : ∀ {x y : Nat}, x < C.length → y < C.length → idx x = idx y → x = y := fun hx hy hEq => by
    have hv := congrArg Fin.val hEq; dsimp [idx] at hv; rw [Nat.zero_add, Nat.zero_add] at hv
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
  have hvsNd : vs.Nodup := List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨_, _, hk⟩ := List.mem_map.mp hm
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) (by rw [← hk]; exact dr.hS _) haD,
    (List.nodup_map_iff_inj_on List.nodup_range).mpr fun k1 hk1 k2 hk2 hEq => by
      have h1 : k1 < lenA := List.mem_range.mp hk1; have h2 : k2 < lenA := List.mem_range.mp hk2
      have h3 : p3.off < C.length := p3.hoffLt
      have hInj := hidx_inj (x := p1.off + k1) (y := p1.off + k2) (by dsimp [lenA] at h1; omega)
        (by dsimp [lenA] at h2; omega) (C.vertex_injective hEq)
      omega⟩
  have hvsAdj : ∀ k (hk : k < vs.length),
      VoronoiAdjacent D.center (vs[k]'hk) (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := fun k hk => by
    have hL : vs.length = lenA + 1 := by simp [vs]
    by_cases ck0 : k = 0
    · subst ck0
      have h1 : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (idx p1.off) := by
        simp only [show (0 + 1) % vs.length = 1 from Nat.mod_eq_of_lt (by omega), vs,
          List.getElem_cons_succ, List.getElem_map, List.getElem_range, Nat.add_zero]
      rw [show vs[0]'hk = a from rfl, h1]
      have hfv := (st (idx p1.off)).ddsF_verts p1.r p1.hrLt
      exact adjacent_of_face D p1.face (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS _) haD)
        (by change a ∈ ((st (idx p1.off)).ddsF[p1.r]'p1.hrLt).val; rw [hfv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by change C.vertex (idx p1.off) ∈ ((st (idx p1.off)).ddsF[p1.r]'p1.hrLt).val; rw [hfv]; exact Finset.mem_insert_self _ _)
    · by_cases ckl : k = lenA
      · subst ckl
        have h0 : vs[lenA]'hk = C.vertex (idx p3.off) := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hk]; conv_lhs => rw [show lenA = (lenA - 1) + 1 by omega]
          simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : lenA - 1 < lenA), Option.map_some]
          congr 2; dsimp [idx]; congr 1; congr 1; dsimp [lenA]; omega)
        have h1 : vs[(lenA + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = a := by
          simp only [show (lenA + 1) % vs.length = 0 by rw [show lenA + 1 = vs.length by omega, Nat.mod_self]]; rfl
        rw [h0, h1]; have hfv := (st (idx p3.off)).ddsF_verts p3.r p3.hrLt
        have ha3 : a = (st (idx p3.off)).ddsV[p3.r]'(cycleDDSStep_idx_lt p3).1 := haEq
        exact adjacent_of_face D p3.face (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS _) haD)
          (by change C.vertex (idx p3.off) ∈ ((st (idx p3.off)).ddsF[p3.r]'p3.hrLt).val; rw [hfv]; exact Finset.mem_insert_self _ _)
          (by change a ∈ ((st (idx p3.off)).ddsF[p3.r]'p3.hrLt).val; rw [hfv, ha3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · have h1 : vs[k]'hk = C.vertex (idx (p1.off + (k - 1))) := by cases k with | zero => omega | succ m => simp [vs]
        have h2 : vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (idx (p1.off + k)) := by
          simp only [show (k + 1) % vs.length = k + 1 from Nat.mod_eq_of_lt (by omega), vs,
            List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        rw [h1, h2]
        have hRot : finRotate C.length (idx (p1.off + (k - 1))) = idx (p1.off + k) :=
          Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [Nat.mod_add_mod]; congr 1; omega)
        have hDir := (st (idx (p1.off + (k - 1)))).fOut_dir; rw [← dr.hNext _, hRot] at hDir
        obtain ⟨_, _, hv1, hv2, hne, _⟩ := directed_edge_owners D.normalizedCover _ hDir
        exact adjacent_of_face D _ hne hv1 hv2
  obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ :=
    DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition.exists_filling_of_simple_cycle D vs hvsLen hvsNd hvsAdj
  let edgeSet : Finset (Finset (Fin D.m)) := (Finset.univ : Finset (Fin vs.length)).image fun i =>
    ({vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m))
  let cyc := fun e : Edge D.center => if e.val ∈ edgeSet then (1 : ZMod 2) else 0
  have hvsMem_iff (x : Fin D.m) : x ∈ vs.toFinset ↔ x = a ∨ ∃ q, q < lenA ∧ C.vertex (idx (p1.off + q)) = x := by
    simp only [vs, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range]
  have hvsSucc (q) (hq : q < lenA) (hql : q + 1 < vs.length) : vs[q + 1]'hql = C.vertex (idx (p1.off + q)) :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hql]; simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hq, Option.map_some])
  have hvsLast (hll : lenA < vs.length) : vs[lenA]'hll = C.vertex (idx p3.off) := Option.some.inj (by
    rw [← List.getElem?_eq_getElem hll]; conv_lhs => rw [show lenA = (lenA - 1) + 1 by omega]
    simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : lenA - 1 < lenA), Option.map_some]
    congr 2; dsimp [idx]; congr 1; congr 1; dsimp [lenA]; omega)
  have hvsWrap (k) (hk : k < vs.length) : vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega)) =
      if k = lenA then a else C.vertex (idx (p1.off + k)) := by
    have hL : vs.length = lenA + 1 := by simp [vs]
    by_cases hkl : k = lenA
    · simp only [hkl, ↓reduceIte, show (lenA + 1) % vs.length = 0 by rw [show lenA + 1 = vs.length by omega, Nat.mod_self]]; rfl
    · simp only [hkl, ↓reduceIte]; exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt (by omega : k + 1 < vs.length)]
        simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : k < lenA), Option.map_some])
  have hintCyc : ∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites := fun e hne z hz =>
    ((hvsMem_iff z).mp (hcycSub e hne hz)).elim (fun h => h ▸ DeepSites_subset_interior D haD)
      (fun ⟨_, _, h⟩ => h ▸ ShellSites_subset_interior D (dr.hS _))
  have hZ := interior_cycle_filling_no_untouched_shell D hfill hintCyc
  have hNoEarCyc : ∀ e, sEar ∈ e.val → cyc e = 0 := fun e hm => by
    by_contra hne
    rcases (hvsMem_iff sEar).mp (hcycSub e hne hm) with h | ⟨_, _, h⟩
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hEarShell (h ▸ haD)
    · exact hNotEar _ h
  have hOutEq (i : Fin C.length) : coeff (st i).fOut = cyc (edgeOfAdjacent (adjacent_of_face D (st i).fOut
      (a := C.vertex i) (b := C.vertex (finRotate C.length i))
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir; rwa [← dr.hNext i] at h)
      (by rw [(st i).fOut_val]; simp [C, st]) (by rw [(st i).fOut_val, ← dr.hNext i]; simp [C, st]))) := by
    have hV1 : C.vertex i ∈ (st i).fOut.val := by rw [(st i).fOut_val]; simp [C, st]
    have hV2 : C.vertex (finRotate C.length i) ∈ (st i).fOut.val := by rw [(st i).fOut_val, ← dr.hNext i]; simp [C, st]
    rcases hOtherEar i with ⟨f2, hne, h1, h2, o, ho, hof⟩ | ⟨_, hneF, h1F, hEF, h2F, fP, hfPne, h1P, hEP, o, ho, hoP⟩
    · have hE := coeff_two_faces' hfill (adjacent_of_face D (st i).fOut
        (a := C.vertex i) (b := C.vertex (finRotate C.length i))
        (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir; rwa [← dr.hNext i] at h)
        hV1 hV2) hne.symm hV1 hV2 h1 h2
      rwa [hZ.1 f2 o ho hof, add_zero] at hE
    · have hFE : coeff fEar = 0 := by
        have hE1 := coeff_two_faces' hfill (adjacent_of_face D fEar (hNotEar i) h1F hEF) hfPne.symm h1F hEF h1P hEP
        rw [hZ.1 fP o ho hoP, add_zero] at hE1
        exact hE1.trans (hNoEarCyc _ (by change sEar ∈ ({_, _} : Finset _); simp))
      have hE := coeff_two_faces' hfill (adjacent_of_face D (st i).fOut
        (a := C.vertex i) (b := C.vertex (finRotate C.length i))
        (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir; rwa [← dr.hNext i] at h)
        hV1 hV2) hneF.symm hV1 hV2 h1F h2F
      rwa [hFE, add_zero] at hE
  have hInEq (i : Fin C.length) : coeff (st i).fIn = cyc (edgeOfAdjacent (adjacent_of_face D (st i).fIn
      (a := C.vertex ((finRotate C.length).symm i)) (b := C.vertex i)
      (by obtain ⟨_, _, _, _, h, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir; rwa [← dr.hPrev i] at h)
      (by rw [(st i).fIn_val, ← dr.hPrev i]; simp [C, st]) (by rw [(st i).fIn_val]; simp [C, st]))) := by
    let j := (finRotate C.length).symm i; have hRot : finRotate C.length j = i := (finRotate C.length).apply_symm_apply i
    exact (congrArg coeff (by have := dr.hFOutEq j; rw [hRot] at this; exact this.symm)).trans
      ((hOutEq j).trans (congrArg cyc (Subtype.ext (by dsimp [edgeOfAdjacent]; rw [show (finRotate C.length).symm i = j from rfl, hRot]))))
  have hCycDeep0 (j : Fin C.length) (w : Fin D.m) (hwD : w ∈ DeepSites D) (hadj : VoronoiAdjacent D.center (C.vertex j) w)
      (hNo : w ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) : cyc (edgeOfAdjacent hadj) = 0 := by
    let e := edgeOfAdjacent hadj; change (if e.val ∈ edgeSet then (1 : ZMod 2) else 0) = 0; by_contra hne
    have hMemE : e.val ∈ edgeSet := by by_contra hn; exact hne (ite_eq_right hn)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hMemE
    have hSet : ({C.vertex j, w} : Finset _) = {vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} := hk.symm
    have hL : vs.length = lenA + 1 := by simp [vs]
    have hNotS (q) : C.vertex (idx q) ≠ w := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS _) hwD
    have hNotDA : C.vertex j ≠ a := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (dr.hS j) (h ▸ haD)
    have hK_case : k.val = 0 ∨ k.val = lenA := by
      have hwM : w ∈ ({vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset _) := by rw [← hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
      rcases hwM with h | h
      · by_cases hk0 : k.val = 0; · exact Or.inl hk0
        · have hV := hvsSucc (k.val - 1) (by omega) (by omega)
          exact (hNotS _ ((show vs[k.val]'k.isLt = C.vertex (idx (p1.off + (k.val - 1))) by
            simpa [show k.val - 1 + 1 = k.val by omega] using hV).symm.trans h.symm)).elim
      · by_cases hkl : k.val = lenA; · exact Or.inr hkl
        · rw [hvsWrap k.val k.isLt, ite_eq_right hkl] at h; exact (hNotS _ h.symm).elim
    rcases hK_case with hk0 | hkl
    · rw [show vs[k.val]'k.isLt = a from Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hk0]; rfl),
          hvsWrap k.val k.isLt, ite_eq_right (by omega), hk0, Nat.add_zero] at hSet
      have hwM : w ∈ ({a, C.vertex (idx p1.off)} : Finset _) := by rw [← hSet]; simp
      have hjM : C.vertex j ∈ ({a, C.vertex (idx p1.off)} : Finset _) := by rw [← hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwM hjM
      exact hNo.elim (fun hn => hn (hwM.resolve_right (hNotS _ ∘ Eq.symm))) (fun ⟨h1, _⟩ => h1 (C.vertex_injective (hjM.resolve_left hNotDA)))
    · rw [show vs[k.val]'k.isLt = C.vertex (idx p3.off) from Option.some.inj (by
            rw [← List.getElem?_eq_getElem k.isLt, hkl, List.getElem?_eq_getElem (by omega)]; exact congrArg some (hvsLast (by omega))),
          hvsWrap k.val k.isLt, ite_eq_left hkl] at hSet
      have hwM : w ∈ ({C.vertex (idx p3.off), a} : Finset _) := by rw [← hSet]; simp
      have hjM : C.vertex j ∈ ({C.vertex (idx p3.off), a} : Finset _) := by rw [← hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwM hjM
      exact hNo.elim (fun hn => hn (hwM.resolve_left (hNotS _ ∘ Eq.symm))) (fun ⟨_, h3⟩ => h3 (C.vertex_injective (hjM.resolve_right hNotDA)))
  have hDdsStep (j : Fin C.length) (r : Nat) (hr : r + 1 < (st j).ddsF.length)
      (hNo : (st j).ddsV[r + 1]'(by rw [(st j).hLen]; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'(by omega)) = coeff ((st j).ddsF[r + 1]'hr) := by
    have hD := (st j).ddsV_mem _ (List.getElem_mem (show r + 1 < (st j).ddsV.length by rw [(st j).hLen]; omega))
    have hadj := adjacent_of_face D ((st j).ddsF[r + 1]'hr) (a := C.vertex j) (b := (st j).ddsV[r + 1]'(by rw [(st j).hLen]; omega))
      (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS j) hD)
      (by rw [(st j).ddsF_verts (r + 1) hr]; exact Finset.mem_insert_self _ _)
      (by rw [(st j).ddsF_verts (r + 1) hr]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact CharTwo.add_eq_zero.mp ((coeff_two_faces' hfill hadj (fun h => by have := (List.Nodup.getElem_inj_iff (st j).ddsF_nodup).mp h; omega)
      (by rw [(st j).ddsF_verts r (by omega)]; exact Finset.mem_insert_self _ _)
      (by rw [(st j).ddsF_verts r (by omega)]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by rw [(st j).ddsF_verts (r + 1) hr]; exact Finset.mem_insert_self _ _)
      (by rw [(st j).ddsF_verts (r + 1) hr]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans (hCycDeep0 j _ hD hadj hNo))
  have hDdsFirst (j : Fin C.length) (hp : 0 < (st j).ddsF.length) (hNo : (st j).vL ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff (st j).fIn = coeff ((st j).ddsF[0]'hp) := by
    have hV0 : (st j).ddsV[0]'(by rw [(st j).hLen]; omega) = (st j).vL := by
      have h := (st j).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(st j).hLen]; omega)] at h; exact Option.some.inj h
    have hadj := adjacent_of_face D (st j).fIn (a := C.vertex j) (b := (st j).vL)
      (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS j) (st j).vL_mem)
      (by rw [(st j).fIn_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by rw [(st j).fIn_val]; exact Finset.mem_insert_self _ _)
    have hNe : (st j).fIn ≠ (st j).ddsF[0]'hp := fun h => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((st j).ddsF_iff _).mp (List.getElem_mem hp))).2).2
      rw [← h] at h1; have h2 := (Finset.mem_filter.mp (st j).fIn_dss).2; omega
    exact CharTwo.add_eq_zero.mp ((coeff_two_faces' hfill hadj hNe
      (by rw [(st j).fIn_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by rw [(st j).fIn_val]; exact Finset.mem_insert_self _ _)
      (by rw [(st j).ddsF_verts 0 hp]; exact Finset.mem_insert_self _ _)
      (by rw [(st j).ddsF_verts 0 hp, hV0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans (hCycDeep0 j _ (st j).vL_mem hadj hNo))
  have hDdsLast (j : Fin C.length) (hp : 0 < (st j).ddsF.length) (hNo : (st j).vR ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[(st j).ddsF.length - 1]'(by omega)) = coeff (st j).fOut := by
    have hVL : (st j).ddsV[(st j).ddsF.length - 1 + 1]'(by rw [(st j).hLen]; omega) = (st j).vR := by
      have h := (st j).ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(st j).hLen]; omega)] at h
      exact (by congr 1; rw [(st j).hLen]; omega : _ = (st j).ddsV[(st j).ddsV.length - 1]'(by rw [(st j).hLen]; omega)).trans (Option.some.inj h)
    have hadj := adjacent_of_face D (st j).fOut (a := C.vertex j) (b := (st j).vR)
      (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ dr.hS j) (st j).vR_mem)
      (by rw [(st j).fOut_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [(st j).fOut_val]; exact Finset.mem_insert_self _ _)
    have hNe : (st j).ddsF[(st j).ddsF.length - 1]'(by omega) ≠ (st j).fOut := fun h => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (((st j).ddsF_iff _).mp (List.getElem_mem (show (st j).ddsF.length - 1 < _ by omega)))).2).2
      rw [h] at h1; have h2 := (Finset.mem_filter.mp (st j).fOut_dss).2; omega
    exact CharTwo.add_eq_zero.mp ((coeff_two_faces' hfill hadj hNe
      (by rw [(st j).ddsF_verts _ (by omega)]; exact Finset.mem_insert_self _ _)
      (by rw [(st j).ddsF_verts _ (by omega), hVL]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by rw [(st j).fOut_val]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by rw [(st j).fOut_val]; exact Finset.mem_insert_self _ _)).trans (hCycDeep0 j _ (st j).vR_mem hadj hNo))
  have hChainUp (j : Fin C.length) (r) (hr : r < (st j).ddsF.length)
      (hNo : ∀ m (_ : m ≤ r), (st j).ddsV[m]'(by have := (st j).hLen; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'hr) = coeff (st j).fIn := by
    induction r with
    | zero =>
      have hV0 : (st j).ddsV[0]'(by rw [(st j).hLen]; omega) = (st j).vL := by
        have h := (st j).ddsV_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(st j).hLen]; omega)] at h; exact Option.some.inj h
      exact (hDdsFirst j hr (hV0 ▸ hNo 0 (Nat.zero_le _))).symm
    | succ m ih => exact (hDdsStep j m hr (hNo (m + 1) le_rfl)).symm.trans (ih (by omega) (fun x hx => hNo x (by omega)))
  have hChainDown (j : Fin C.length) (r) (hr : r < (st j).ddsF.length)
      (hNo : ∀ m, r < m → (hm : m ≤ (st j).ddsF.length) →
        (st j).ddsV[m]'(by have := (st j).hLen; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'hr) = coeff (st j).fOut := by
    have hAux : ∀ k (_ : r + k < (st j).ddsF.length), coeff ((st j).ddsF[r]'hr) = coeff ((st j).ddsF[r + k]'(by omega)) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (ih (by omega)).trans (hDdsStep j (r + m) hm (hNo (r + m + 1) (by omega) (by omega)))
    have hVL : (st j).ddsV[(st j).ddsF.length]'(by rw [(st j).hLen]; omega) = (st j).vR := by
      have h := (st j).ddsV_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [(st j).hLen]; omega)] at h
      simpa [(st j).hLen] using Option.some.inj h
    exact (hAux ((st j).ddsF.length - 1 - r) (by omega)).trans
      (by simpa [show r + ((st j).ddsF.length - 1 - r) = (st j).ddsF.length - 1 by omega] using
        hDdsLast j (by omega) (hVL ▸ hNo (st j).ddsF.length (by omega) le_rfl))
  have hOutVal (off) (_ : off < C.length) (hIn : p1.off ≤ off ∧ off < p3.off) : coeff (st (idx off)).fOut = 1 := by
    rw [hOutEq (idx off)]; let k := off - p1.off
    have h1 := hcyc1 ⟨k + 1, by simp [vs, lenA]; omega⟩
    have hE : edgeOfAdjacent (adjacent_of_face D (st (idx off)).fOut (a := C.vertex (idx off)) (b := C.vertex (finRotate C.length (idx off)))
        (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fOut_dir; rwa [← dr.hNext _] at hne)
        (by rw [(st (idx off)).fOut_val]; simp [C, st]) (by rw [(st (idx off)).fOut_val, ← dr.hNext _]; simp [C, st])) =
        edgeOfAdjacent (hvsAdj (k + 1) (by simp [vs, lenA]; omega)) := Subtype.ext (by
      dsimp only [edgeOfAdjacent]
      rw [hvsSucc k (by omega) (by simp [vs, lenA]; omega), hvsWrap (k + 1) (by simp [vs, lenA]; omega),
          ite_eq_right (by omega), show p1.off + k = off by omega,
          show finRotate C.length (idx off) = idx (p1.off + (k + 1)) from
            Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [Nat.mod_add_mod]; congr 1; omega)])
    rwa [hE]
  have hInVal (off) (_ : off < C.length) (hIn : p1.off < off ∧ off ≤ p3.off) : coeff (st (idx off)).fIn = 1 := by
    rw [hInEq (idx off)]; let k := off - p1.off
    have h1 := hcyc1 ⟨k, by simp [vs, lenA]; omega⟩
    have hE : edgeOfAdjacent (adjacent_of_face D (st (idx off)).fIn (a := C.vertex ((finRotate C.length).symm (idx off))) (b := C.vertex (idx off))
        (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fIn_dir; rwa [← dr.hPrev _] at hne)
        (by rw [(st (idx off)).fIn_val, ← dr.hPrev _]; simp [C, st]) (by rw [(st (idx off)).fIn_val]; simp [C, st])) =
        edgeOfAdjacent (hvsAdj k (by simp [vs, lenA]; omega)) := Subtype.ext (by
      dsimp only [edgeOfAdjacent]
      have hPI : (finRotate C.length).symm (idx off) = idx (off - 1) := (finRotate C.length).injective (by
        rw [(finRotate C.length).apply_symm_apply]; exact Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [Nat.mod_add_mod]; congr 1; omega))
      rw [hPI, show vs[k]'(by simp [vs, lenA]; omega) = C.vertex (idx (off - 1)) by
            simpa [show k - 1 + 1 = k by omega, show p1.off + (k - 1) = off - 1 by omega] using hvsSucc (k - 1) (by omega) (by simp [vs, lenA]; omega),
          hvsWrap k (by simp [vs, lenA]; omega), ite_eq_right (by omega), show p1.off + k = off by omega])
    rwa [hE]
  have hOutVal0 (off) (hoffLt : off < C.length) (hOut : off = p3.off) : coeff (st (idx off)).fOut = 0 := by
    rw [hOutEq (idx off)]; let e := edgeOfAdjacent (adjacent_of_face D (st (idx off)).fOut
      (a := C.vertex (idx off)) (b := C.vertex (finRotate C.length (idx off)))
      (by obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fOut_dir; rwa [← dr.hNext _] at hne)
      (by rw [(st (idx off)).fOut_val]; simp [C, st]) (by rw [(st (idx off)).fOut_val, ← dr.hNext _]; simp [C, st]))
    change (if e.val ∈ edgeSet then (1 : ZMod 2) else 0) = 0; by_contra hne
    have hMemE : e.val ∈ edgeSet := by by_contra hn; exact hne (ite_eq_right hn)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hMemE
    have hNI : finRotate C.length (idx off) = idx ((off + 1) % C.length) :=
      Fin.ext (by rw [finRotate_val]; dsimp [idx]; rw [Nat.zero_add, Nat.zero_add, Nat.mod_add_mod, Nat.mod_mod])
    have hSet : ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset _) =
        {vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} := by rw [← hNI]; exact hk.symm
    have hNotDA (z) : C.vertex (idx z) ≠ a := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (dr.hS _) (h ▸ haD)
    have hL : vs.length = lenA + 1 := by simp [vs]
    have hkNe0 : k.val ≠ 0 := fun hk0 => by
      have haM : a ∈ ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset _) := by
        rw [hSet, show vs[k.val]'k.isLt = a from Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hk0]; rfl)]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at haM; exact haM.elim (hNotDA _ ∘ Eq.symm) (hNotDA _ ∘ Eq.symm)
    have hkNeL : k.val ≠ lenA := fun hkl => by
      have haM : a ∈ ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset _) := by
        rw [hSet, hvsWrap k.val k.isLt, ite_eq_left hkl]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at haM; exact haM.elim (hNotDA _ ∘ Eq.symm) (hNotDA _ ∘ Eq.symm)
    rw [show vs[k.val]'k.isLt = C.vertex (idx (p1.off + (k.val - 1))) by
          simpa [show k.val - 1 + 1 = k.val by omega] using hvsSucc (k.val - 1) (by omega) (by omega),
        hvsWrap k.val k.isLt, ite_eq_right hkNeL] at hSet
    have hm1 : C.vertex (idx off) ∈ ({C.vertex (idx (p1.off + (k.val - 1))), C.vertex (idx (p1.off + k.val))} : Finset _) := by rw [← hSet]; simp
    have hm2 : C.vertex (idx ((off + 1) % C.length)) ∈ ({C.vertex (idx (p1.off + (k.val - 1))), C.vertex (idx (p1.off + k.val))} : Finset _) := by rw [← hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have h1 := hm1.imp (fun h => hidx_inj hoffLt (by have := p3.hoffLt; omega) (C.vertex_injective h))
      (fun h => hidx_inj hoffLt (by have := p3.hoffLt; omega) (C.vertex_injective h))
    have h2 := hm2.imp (fun h => hidx_inj (Nat.mod_lt _ C.length_pos) (by have := p3.hoffLt; omega) (C.vertex_injective h))
      (fun h => hidx_inj (Nat.mod_lt _ C.length_pos) (by have := p3.hoffLt; omega) (C.vertex_injective h))
    by_cases hc : off + 1 < C.length
    · rw [Nat.mod_eq_of_lt hc] at h2; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · have hGe4 : 4 ≤ C.length := dr.hGe4; rw [show off + 1 = C.length by omega, Nat.mod_self] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (dsimp [lenA] at *; omega)
  have hDdsV_eq_a (o m) (q : CycleDDSStep D C st 0) (hO : q.off = o) (hQ : q.u = a)
      (hm : m < (st (idx o)).ddsV.length) (hEqA : (st (idx o)).ddsV[m]'hm = a) : m = q.r := by
    cases q with | mk oq hoq rq hrq =>
      dsimp only [CycleDDSStep.off, CycleDDSStep.u, CycleDDSStep.r] at hO hQ ⊢; subst hO
      exact (List.Nodup.getElem_inj_iff (ddsV_nodup (dr.hS _) (st (idx oq)))).mp (hEqA.trans hQ.symm)
  have hP2_in : coeff p2.face = 1 := by
    by_cases hLt : p2.off < p3.off
    · refine (hChainDown (idx p2.off) p2.r p2.hrLt fun m hm hml => ?_).trans (hOutVal p2.off p2.hoffLt ⟨h12le, hLt⟩)
      by_cases hEq1 : p2.off = p1.off
      · left; have hr12 := ((hMono t1 t2 h1s h2s h12).resolve_left (by change ¬p1.off < p2.off; omega)).2
        intro hEqA; have := hDdsV_eq_a p2.off m p1 hEq1.symm rfl (by rw [(st (idx p2.off)).hLen]; omega) hEqA
        change p1.r < p2.r at hr12; omega
      · right; exact ⟨fun h => hEq1 (hidx_inj p2.hoffLt p1.hoffLt h), fun h => by have := hidx_inj p2.hoffLt p3.hoffLt h; omega⟩
    · have hE23 : p2.off = p3.off := by omega
      have hr23 := ((hMono t2 t3 h2s h3s h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
      refine (hChainUp (idx p2.off) p2.r p2.hrLt fun m hm => ?_).trans (hInVal p2.off p2.hoffLt ⟨by omega, by omega⟩)
      left; intro hEqA
      have hMLt : m < (st (idx p2.off)).ddsV.length := by
        change m ≤ p2.r at hm; have hrL : p2.r < (st (idx p2.off)).ddsF.length := p2.hrLt
        rw [(st (idx p2.off)).hLen]; omega
      have := hDdsV_eq_a p2.off m p3 hE23.symm haEq.symm hMLt hEqA
      change p2.r < p3.r at hr23; omega
  have hP4_out : coeff p4.face = 0 := by
    by_cases hGt : p3.off < p4.off
    · refine hZ.2.2 (C.vertex (idx p4.off)) (dr.hS _) (fun e hMe => ?_) p4.face
        (by change C.vertex (idx p4.off) ∈ ((st (idx p4.off)).ddsF[p4.r]'p4.hrLt).val; rw [(st (idx p4.off)).ddsF_verts p4.r p4.hrLt]; exact Finset.mem_insert_self _ _)
      by_contra hne
      rcases (hvsMem_iff _).mp (hcycSub e hne hMe) with h | ⟨q, hq, h⟩
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (dr.hS _) (h ▸ haD)
      · have hq' : q < p3.off - p1.off + 1 := hq
        have hEqO : p4.off = p1.off + q := hidx_inj p4.hoffLt (by have := p3.hoffLt; omega) (C.vertex_injective h.symm)
        omega
    · have hE34 : p4.off = p3.off := by omega
      have hr34 := ((hMono t3 t4 h3s h4s h34).resolve_left (by change ¬p3.off < p4.off; omega)).2
      refine (hChainDown (idx p4.off) p4.r p4.hrLt fun m hm hml => ?_).trans (hOutVal0 p4.off p4.hoffLt hE34)
      left; intro hEqA; have := hDdsV_eq_a p4.off m p3 hE34.symm haEq.symm (by rw [(st (idx p4.off)).hLen]; omega) hEqA
      change p3.r < p4.r at hr34; omega
  have hBTouch : ∀ e, b ∈ e.val → cyc e = 0 := fun e hbE => by
    by_contra hne
    rcases (hvsMem_iff _).mp (hcycSub e hne hbE) with hEq | ⟨_, _, hEq⟩
    · exact hab hEq
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hEq ▸ dr.hS _) hbD
  have hEq := hZ.2.1 b (DeepSites_subset_interior D hbD) hBTouch p2.face p4.face
    (by change p2.u ∈ ((st (idx p2.off)).ddsF[p2.r]'p2.hrLt).val; rw [(st _).ddsF_verts p2.r p2.hrLt]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (by change b ∈ ((st (idx p4.off)).ddsF[p4.r]'p4.hrLt).val; rw [(st _).ddsF_verts p4.r p4.hrLt]
        have hB4 : b = (st (idx p4.off)).ddsV[p4.r]'(cycleDDSStep_idx_lt p4).1 := hbEq
        rw [hB4]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [hP2_in, hP4_out] at hEq; exact one_ne_zero hEq

set_option maxHeartbeats 800000 in
private lemma ear1_ring_d4 (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) {K : Nat} (hK : shellCount D = K) :
    ∃ (dr : RingD D), dr.C.length = K - 1 ∧ 5 ≤ K ∧
      Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D ∧
      (∀ {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
        (h4 : t4 < (flattenCycleSteps D dr.C dr.st 0).length),
        ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u =
          ((flattenCycleSteps D dr.C dr.st 0)[t3]'(by omega)).u →
        ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u =
          ((flattenCycleSteps D dr.C dr.st 0)[t4]'(by omega)).u →
        ((flattenCycleSteps D dr.C dr.st 0)[t2]'(by omega)).u ≠
          ((flattenCycleSteps D dr.C dr.st 0)[t1]'(by omega)).u → False) ∧
      (∀ p0 : Nat, p0 < K - 1 →
        ∃ (shW : Nat) (i2f : List Nat) (ears : List (Nat × Nat)) (ei : Nat),
          i2f.length = K - 1 ∧ (∀ u < K - 1, i2f.getD u 0 < K) ∧
          (∃ fm, ears = [(ei, fm)] ∧ (K - 1) + 1 = K ∧ ei < K - 1 ∧
            fm = (i2f.getD ei 0 + 1) % K ∧ i2f = (List.range K).filter (· != fm)) ∧
          (∀ u : Fin (K - 1),
            cRing D hT ha0 hK shW ⟨i2f.getD u.val 0 % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩ =
            dr.C.vertex (dr.fin (p0 + u.val))) ∧
          (∀ e : Fin ears.length, ∃ fE : D.Face,
            let (rep, fm) := ears[e]
            let sAt idx := cRing D hT ha0 hK shW ⟨idx % K, Nat.mod_lt _ (hK ▸ shellCount_pos_of_residual D hT)⟩
            dirE fE = {(sAt (i2f.getD rep 0), sAt fm),
                       (sAt fm, sAt (i2f.getD ((rep + 1) % (K - 1)) 0)),
                       (sAt (i2f.getD ((rep + 1) % (K - 1)) 0), sAt (i2f.getD rep 0))})) := by
  classical
  have hPure1 : (pureShellSites D).card = 1 := by
    have := pureShell_pocket_conservation_of_cover D hT hm30; omega
  obtain ⟨sEar, hPureEq⟩ := Finset.card_eq_one.mp hPure1
  have hCleanOOO : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  obtain ⟨dr⟩ := deepRing_base_d45 D hT hm30
  have hEarMem : sEar ∈ pureShellSites D := by rw [hPureEq]; simp
  have hEarShell : sEar ∈ ShellSites D := (Finset.mem_filter.mp hEarMem).1
  have hEarNoDeep : ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center sEar v := (Finset.mem_filter.mp hEarMem).2
  have hDSSdiff : deepShellSites D = (ShellSites D).erase sEar := by
    ext s; simp only [Finset.mem_erase]; constructor
    · intro hs; refine ⟨fun h => ?_, (Finset.mem_filter.mp hs).1⟩
      subst h; obtain ⟨_, z, hz, ha⟩ := Finset.mem_filter.mp hs; exact hEarNoDeep z hz ha
    · rintro ⟨hne, hsS⟩; by_contra hN
      have hP : s ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hsS, fun v hv ha => hN (Finset.mem_filter.mpr ⟨hsS, v, hv, ha⟩)⟩
      rw [hPureEq, Finset.mem_singleton] at hP; exact hne hP
  have hNotEar (i : Fin dr.C.length) : dr.C.vertex i ≠ sEar := fun h => by
    have hd : dr.C.vertex i ∈ deepShellSites D := dr.hImgDS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hDSSdiff, Finset.mem_erase] at hd; exact hd.1 h
  have hCLen : dr.C.length = K - 1 := by
    have := Finset.card_image_of_injective (Finset.univ : Finset (Fin dr.C.length)) dr.C.vertex_injective
    rw [dr.hImgDS, hDSSdiff, Finset.card_erase_of_mem hEarShell, ShellSites_card, hK,
        Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hK5 : 5 ≤ K := by have := dr.hGe4; omega
  have hKP : 0 < K := by omega
  let P := extractCentralPatchData D hT (canonicalCoreCover D hT ha0)
  have hCentCard := centralFaces_card_eq D hT (canonicalCoreCover D hT ha0) P
  have hPartC : (centralFaces D).card =
      (sssFaces D).card + (dssFaces D).card + (ddsFaces D).card + (dddFaces D).card := by
    have hSubC {S : Finset D.Face} (hSsub : ∀ f ∈ S, f.val ⊆ D.interiorSites) : S ⊆ centralFaces D :=
      fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSsub f hf⟩
    have hDS_sub {S : Finset D.Face} (h1 : ∀ f ∈ S, 1 ≤ (f.val ∩ DeepSites D).card) : S ⊆ centralFaces D :=
      hSubC fun f hf v hv => by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (h1 f hf)
        by_cases hzv : z = v
        · exact DeepSites_subset_interior D (hzv ▸ (Finset.mem_inter.mp hz).2)
        · have hadj := adjacent_of_face D f hzv (Finset.mem_inter.mp hz).1 hv
          have hU := (deep_site_degree_split D (Finset.mem_inter.mp hz).2).1 (mem_neighbors.mpr hadj)
          rwa [← shell_union_deep_eq_interior D]
    have hU : centralFaces D = (sssFaces D ∪ dssFaces D) ∪ (ddsFaces D ∪ dddFaces D) := by
      apply Finset.Subset.antisymm
      · intro fc hfc
        have hLe : (fc.val ∩ DeepSites D).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans fc.card.le
        simp only [Finset.mem_union, sssFaces, dssFaces, ddsFaces, dddFaces, Finset.mem_filter]
        interval_cases hc : (fc.val ∩ DeepSites D).card
        · left; left; exact ⟨hfc, rfl⟩
        · left; right; exact ⟨Finset.mem_univ _, rfl⟩
        · right; left; exact ⟨Finset.mem_univ _, rfl⟩
        · right; right; exact ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.union_subset
          (Finset.union_subset (hSubC fun f hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
            (hDS_sub fun f hf => by rw [(Finset.mem_filter.mp hf).2]))
          (Finset.union_subset (hDS_sub fun f hf => by rw [(Finset.mem_filter.mp hf).2]; omega)
            (hDS_sub fun f hf => by rw [(Finset.mem_filter.mp hf).2]; omega))
    have hDisj {S1 S2 : Finset D.Face} {a b : Nat} (hab : a ≠ b)
        (h1 : ∀ f ∈ S1, (f.val ∩ DeepSites D).card = a)
        (h2 : ∀ f ∈ S2, (f.val ∩ DeepSites D).card = b) : Disjoint S1 S2 :=
      Finset.disjoint_left.mpr fun f hf1 hf2 => hab ((h1 f hf1).symm.trans (h2 f hf2))
    have hSssC : ∀ f ∈ sssFaces D, (f.val ∩ DeepSites D).card = 0 := fun _ h => (Finset.mem_filter.mp h).2
    have hDssC : ∀ f ∈ dssFaces D, (f.val ∩ DeepSites D).card = 1 := fun _ h => (Finset.mem_filter.mp h).2
    have hDdsC : ∀ f ∈ ddsFaces D, (f.val ∩ DeepSites D).card = 2 := fun _ h => (Finset.mem_filter.mp h).2
    have hDddC : ∀ f ∈ dddFaces D, (f.val ∩ DeepSites D).card = 3 := fun _ h => (Finset.mem_filter.mp h).2
    rw [hU,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hDisj (by decide) hSssC hDdsC, hDisj (by decide) hSssC hDddC⟩,
           Finset.disjoint_union_right.mpr ⟨hDisj (by decide) hDssC hDdsC, hDisj (by decide) hDssC hDddC⟩⟩),
        Finset.card_union_of_disjoint (hDisj (by decide) hSssC hDssC),
        Finset.card_union_of_disjoint (hDisj (by decide) hDdsC hDddC)]
    omega
  have hSzP : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
  have hDssGe : K - 1 ≤ (dssFaces D).card := by
    have hc := Finset.card_le_card (show Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) ⊆ dssFaces D from
      fun _ hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ (dr.st i).fOut_dss)
    rwa [Finset.card_image_of_injective _ dr.hFOutInj, Finset.card_univ, Fintype.card_fin, hCLen] at hc
  obtain ⟨tEar, htEar⟩ : ∃ tEar : Fin K, shellRing P (tEar.cast hK.symm) = sEar := by
    have hEarP : sEar ∈ Finset.univ.image P.vertex := by
      rw [P.vertex_image]; exact Finset.mem_inter.mpr ⟨ShellSites_subset_interior D hEarShell, hEarShell⟩
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hEarP
    exact ⟨idx.cast hSzP, by unfold shellRing; congr 1⟩
  let fEar := P.insideFace (tEar.cast hSzP.symm)
  have hInEarF : fEar ∈ sssFaces D :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
      obtain ⟨hzF, hzD⟩ := Finset.mem_inter.mp hz
      have hEarF : sEar ∈ fEar.val :=
        (show P.vertex (tEar.cast hSzP.symm) = sEar from htEar) ▸
          (dirE_props (P.inside_edge (tEar.cast hSzP.symm))).1
      exact hEarNoDeep z hzD (adjacent_of_face D _
        (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) hzD) hEarF hzF)⟩
  have hSssEq1 : (sssFaces D).card = 1 := le_antisymm (by have := dr.hEulerD; omega) (Finset.card_pos.mpr ⟨_, hInEarF⟩)
  have hDssImg : Finset.univ.image (fun i : Fin dr.C.length => (dr.st i).fOut) = dssFaces D :=
    dss_img_eq dr hK hCLen (by have := dr.hEulerD; omega)
  have hSssEq : sssFaces D = {fEar} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hInEarF)
      (by rw [hSssEq1, Finset.card_singleton])).symm
  let tPrev : Fin K := ⟨(tEar.val + K - 1) % K, Nat.mod_lt _ hKP⟩
  let tNext : Fin K := ⟨(tEar.val + 1) % K, Nat.mod_lt _ hKP⟩
  let vP := shellRing P (tPrev.cast hK.symm); let vN := shellRing P (tNext.cast hK.symm)
  have hRotP : finRotate P.size (tPrev.cast hSzP.symm) = tEar.cast hSzP.symm :=
    Fin.ext (by rw [finRotate_val]; dsimp [tPrev]; rw [hSzP]; exact mod_pred_succ tEar.isLt)
  have hRotN : finRotate P.size (tEar.cast hSzP.symm) = tNext.cast hSzP.symm :=
    Fin.ext (by rw [finRotate_val]; dsimp [tNext]; simp [hSzP])
  have hF2 : P.insideFace (tPrev.cast hSzP.symm) = fEar := by
    have hS2 : sEar ∈ (P.insideFace (tPrev.cast hSzP.symm)).val := by
      have h := (dirE_props (P.inside_edge (tPrev.cast hSzP.symm))).2.1
      rw [hRotP] at h; exact htEar ▸ h
    have hIn : P.insideFace (tPrev.cast hSzP.symm) ∈ sssFaces D :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩, by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
        exact hEarNoDeep z (Finset.mem_inter.mp hz).2 (adjacent_of_face D _
          (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (Finset.mem_inter.mp hz).2)
          hS2 (Finset.mem_inter.mp hz).1)⟩
    rw [hSssEq, Finset.mem_singleton] at hIn; exact hIn
  have hVP_ne_ear : vP ≠ sEar := fun h => by
    have hi := congrArg Fin.val (P.vertex.injective (h.trans htEar.symm)); dsimp [tPrev] at hi; have := tEar.isLt
    by_cases c1 : tEar.val = 0
    · rw [c1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hi; omega
    · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hi; omega
  have hVN_ne_ear : vN ≠ sEar := fun h => by
    have hi := congrArg Fin.val (P.vertex.injective (h.trans htEar.symm)); dsimp [tNext] at hi; have := tEar.isLt
    by_cases c2 : tEar.val + 1 = K; · rw [c2, Nat.mod_self] at hi; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hi; omega
  have hVP_ne_VN : vP ≠ vN := fun h => by
    have hi := congrArg Fin.val (P.vertex.injective h); dsimp [tPrev, tNext] at hi; have := tEar.isLt
    by_cases c1 : tEar.val = 0
    · rw [c1, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hi; omega
    · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hi
      by_cases c2 : tEar.val + 1 = K; · rw [c2, Nat.mod_self] at hi; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hi; omega
  have hEarDir : dirE fEar = {(vP, sEar), (sEar, vN), (vN, vP)} := by
    have h1 : (vP, sEar) ∈ dirE fEar := by
      have h := P.inside_edge (tPrev.cast hSzP.symm); rw [hF2, hRotP] at h; exact htEar ▸ h
    have h2 : vN ∈ fEar.val := by
      have h := (dirE_props (P.inside_edge (tEar.cast hSzP.symm))).2.1
      rw [hRotN] at h; exact h
    exact dir_of_two_verts' fEar h1 h2 hVP_ne_VN.symm hVN_ne_ear
  have hEarVal : fEar.val = {vP, sEar, vN} := face_val_of_dir' hEarDir
  have hVP_S : vP ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
  have hVN_S : vN ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem _)).2
  have hVP_DS : vP ∈ deepShellSites D := by rw [hDSSdiff]; exact Finset.mem_erase.mpr ⟨hVP_ne_ear, hVP_S⟩
  rw [← dr.hImgDS] at hVP_DS; obtain ⟨iEar, _, hiEar⟩ := Finset.mem_image.mp hVP_DS
  have hMemCS (f : D.Face) (s w : Fin D.m) (hs : s ∈ ShellSites D) (hw : w ∈ ShellSites D)
      (hne : s ≠ w) (hsf : s ∈ f.val) (hwf : w ∈ f.val) : f ∈ centralFaces D ∨ f ∈ ssoFaces P := by
    have hPart := clean_face_partition D hT (canonicalCoreCover D hT ha0) P hCleanOOO
    have hfMem : f ∈ centralFaces D ∪ ssoFaces P ∪ DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.sooFacesClean D := by
      rw [hPart.2.2.2]; exact Finset.mem_univ f
    rcases Finset.mem_union.mp hfMem with h12 | h3
    · exact Finset.mem_union.mp h12
    · exfalso; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
      rw [boundaryEdgeFace_val D k] at hsf hwf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsf hwf
      have hNotB (x : Fin D.m) (hx : x ∈ ShellSites D) (b : Fin D.B) : x ≠ D.boundary.owner b := fun he =>
        Finset.disjoint_left.mp (disjoint_boundary_shell D) (he ▸ D.boundary.owner_boundary b) hx
      have h1 : s = boundaryEdgeApex D k := by
        rcases hsf with h | h | h; exact (hNotB s hs k h).elim; exact (hNotB s hs _ h).elim; exact h
      have h2 : w = boundaryEdgeApex D k := by
        rcases hwf with h | h | h; exact (hNotB w hw k h).elim; exact (hNotB w hw _ h).elim; exact h
      exact hne (h1.trans h2.symm)
  have hIEarNext : dr.C.vertex (finRotate dr.C.length iEar) = vN := by
    obtain ⟨fOpp, hfNe, hvPO, hvNO⟩ := interior_edge_second_face_of_mem D
      (ShellSites_subset_interior D hVP_S) fEar (by rw [hEarVal]; simp) (by rw [hEarVal]; simp) hVP_ne_VN
    have hNotSso : fOpp ∉ ssoFaces P := fun hm => by
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hm
      have hOv := P.outside_vertices idx; rw [hOv] at hvPO hvNO; have hSupB := P.support_outer idx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvPO hvNO
      rcases hvPO with h1 | h1 | hB <;> rcases hvNO with h2 | h2 | hB2
      · exact hVP_ne_VN (h1.trans h2.symm)
      · have hi1 := P.vertex.injective h1; have hi2 := P.vertex.injective h2
        have hv1 := congrArg Fin.val hi1; have hv2 := congrArg Fin.val hi2
        rw [finRotate_val] at hv2; simp only [Fin.val_cast, hSzP] at hv1 hv2
        dsimp [tPrev, tNext] at hv1 hv2; have := tEar.isLt
        by_cases c1 : tEar.val = 0
        · rw [c1] at hv1 hv2
          simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K), Nat.mod_eq_of_lt (by omega : 1 < K)] at hv1 hv2
          rw [← hv1, show K - 1 + 1 = K by omega, Nat.mod_self] at hv2
          omega
        · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : tEar.val - 1 < K)] at hv1
          by_cases c2 : tEar.val + 1 = K
          · rw [c2, Nat.mod_self] at hv2
            rw [← hv1, show tEar.val - 1 + 1 = tEar.val by omega, Nat.mod_eq_of_lt (by omega)] at hv2; omega
          · rw [Nat.mod_eq_of_lt (by omega : tEar.val + 1 < K)] at hv2
            rw [← hv1, show tEar.val - 1 + 1 = tEar.val by omega, Nat.mod_eq_of_lt (by omega)] at hv2; omega
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S
      · have hi1 := P.vertex.injective h1; have hi2 := P.vertex.injective h2
        rw [← hi2] at hi1; have hv := congrArg Fin.val hi1; rw [finRotate_val] at hv
        dsimp [tPrev, tNext] at hv; rw [hSzP] at hv; have := tEar.isLt
        by_cases c1 : tEar.val = 0
        · rw [c1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K), Nat.zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt (by omega : 2 < K)] at hv; omega
        · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : tEar.val - 1 < K)] at hv
          by_cases c2 : tEar.val + 1 = K
          · rw [c2, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < K)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega : tEar.val + 1 < K)] at hv
            by_cases c3 : tEar.val + 2 = K
            · rw [show tEar.val + 1 + 1 = K by omega, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega : tEar.val + 1 + 1 < K)] at hv; omega
      · exact hVP_ne_VN (h1.trans h2.symm)
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB2 ▸ hSupB) hVN_S
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S
      · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hB ▸ hSupB) hVP_S
    have hfC := (hMemCS fOpp vP vN hVP_S hVN_S hVP_ne_VN hvPO hvNO).resolve_right hNotSso
    have hfDss : fOpp ∈ dssFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hNot0 : (fOpp.val ∩ DeepSites D).card ≠ 0 := fun h0 => by
        have hm : fOpp ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
        rw [hSssEq, Finset.mem_singleton] at hm; exact hfNe hm
      have hPair : ({vP, vN} : Finset _) ⊆ fOpp.val := fun x hx => by
        simp at hx; rcases hx with rfl | rfl <;> assumption
      have hSub : fOpp.val ∩ DeepSites D ⊆ fOpp.val \ {vP, vN} := fun z hz => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hz).1, fun hm => by
          simp at hm; rcases hm with rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hVP_S (Finset.mem_inter.mp hz).2
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hVN_S (Finset.mem_inter.mp hz).2⟩
      have hLe := Finset.card_le_card hSub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, fOpp.card, Finset.card_pair hVP_ne_VN] at hLe; omega⟩
    have hOppDir := ((directed_or_swap_iff _ (positiveTriangle fOpp)
      (positiveTriangle_valid D.normalizedCover fOpp) vP vN).mpr
      ⟨hVP_ne_VN, (positiveTriangle_vertices fOpp) ▸ hvPO, (positiveTriangle_vertices fOpp) ▸ hvNO⟩).resolve_right
      fun hRev => hfNe (directed_edge_unique D.normalizedCover _ _ _ hRev (by change (vN, vP) ∈ dirE fEar; rw [hEarDir]; simp))
    have hConn := deepGraphConnected_of_m30 D hT hm30
    have hE : (dr.C.vertex iEar, vN) ∈ deepRingEdges D := by
      rw [hiEar]; exact (deepRingEdges_mem_iff D hConn _ _).mpr
        ⟨fOpp, hfDss, Finset.disjoint_left.mp (disjoint_shell_deep D) hVP_S,
         Finset.disjoint_left.mp (disjoint_shell_deep D) hVN_S, hOppDir⟩
    have hm : (dr.C.vertex iEar, vN) ∈ outgoing (deepRingEdges D) (dr.C.vertex iEar) :=
      Finset.mem_filter.mpr ⟨hE, rfl⟩
    rw [(dr.st iEar).out_eq, Finset.mem_singleton] at hm; rw [dr.hNext iEar]
    exact (congrArg Prod.snd hm).symm
  have hRimMatch (t : Fin K) (ht1 : t ≠ tPrev) (ht2 : t ≠ tEar) :
      ∃ i : Fin dr.C.length, shellRing P (t.cast hK.symm) = dr.C.vertex i ∧
        shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, Nat.mod_lt _ hKP⟩) = dr.C.vertex (finRotate dr.C.length i) := by
    have hFnotEar : P.insideFace (t.cast hSzP.symm) ≠ fEar := fun hEq => by
      obtain ⟨_, _, hv, hw, hvw, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (t.cast hSzP.symm))
      rw [hEq, hEarVal] at hv hw
      have hS1 : P.vertex (t.cast hSzP.symm) ≠ sEar := fun h => ht2 (Fin.ext (by simpa using congrArg Fin.val (P.vertex.injective (h.trans htEar.symm))))
      have hS2 : P.vertex (finRotate P.size (t.cast hSzP.symm)) ≠ sEar := fun h => ht1 (Fin.ext (by
        have hi := congrArg Fin.val ((finRotate P.size).injective ((P.vertex.injective (h.trans htEar.symm)).trans hRotP.symm))
        simpa [tPrev, hSzP] using hi))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      have hv' := hv.elim Or.inl fun h => h.elim (fun he => (hS1 he).elim) Or.inr
      have hw' := hw.elim Or.inl fun h => h.elim (fun he => (hS2 he).elim) Or.inr
      rcases hv' with h1 | h1 <;> rcases hw' with h2 | h2
      · exact hvw (h1.trans h2.symm)
      · exact ht1 (Fin.ext (by simpa using congrArg Fin.val (P.vertex.injective h1)))
      · have hv1 := congrArg Fin.val (P.vertex.injective h1)
        have hv2 := congrArg Fin.val (P.vertex.injective h2)
        rw [finRotate_val] at hv2; simp only [Fin.val_cast, hSzP] at hv1 hv2
        dsimp [tPrev, tNext] at hv1 hv2; have := t.isLt; have := tEar.isLt
        by_cases c0 : tEar.val = 0
        · rw [c0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv1 hv2; rw [hv1, Nat.mod_eq_of_lt (by omega)] at hv2; omega
        · rw [show tEar.val + K - 1 = (tEar.val - 1) + K by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : tEar.val - 1 < K)] at hv2
          by_cases c1 : tEar.val + 1 = K
          · rw [c1, Nat.mod_self] at hv1; rw [hv1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < K)] at hv2; omega
          · rw [Nat.mod_eq_of_lt (by omega : tEar.val + 1 < K)] at hv1; rw [hv1] at hv2
            by_cases c2 : tEar.val + 2 = K
            · rw [show tEar.val + 1 + 1 = K by omega, Nat.mod_self] at hv2; omega
            · rw [Nat.mod_eq_of_lt (by omega : tEar.val + 1 + 1 < K)] at hv2; omega
      · exact hvw (h1.trans h2.symm)
    have hDssF : P.insideFace (t.cast hSzP.symm) ∈ dssFaces D := by
      have hfC : P.insideFace (t.cast hSzP.symm) ∈ centralFaces D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.inside_subset _⟩
      have hNot0 : ((P.insideFace (t.cast hSzP.symm)).val ∩ DeepSites D).card ≠ 0 := fun h0 => by
        have hm : P.insideFace (t.cast hSzP.symm) ∈ sssFaces D := Finset.mem_filter.mpr ⟨hfC, h0⟩
        rw [hSssEq, Finset.mem_singleton] at hm; exact hFnotEar hm
      obtain ⟨_, _, hvf, hwf, hvw, _⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge (t.cast hSzP.symm))
      have hPair : ({P.vertex (t.cast hSzP.symm), P.vertex (finRotate P.size (t.cast hSzP.symm))} : Finset _) ⊆
          (P.insideFace (t.cast hSzP.symm)).val := fun x hx => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hvf
        · exact hwf
      have hSub : (P.insideFace (t.cast hSzP.symm)).val ∩ DeepSites D ⊆
          (P.insideFace (t.cast hSzP.symm)).val \ {P.vertex (t.cast hSzP.symm), P.vertex (finRotate P.size (t.cast hSzP.symm))} :=
        fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hm => by
          simp at hm; rcases hm with rfl | rfl <;>
            exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_inter.mp (P.vertex_mem _)).2 (Finset.mem_inter.mp hz).2⟩
      have hLe := Finset.card_le_card hSub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPair, (P.insideFace _).card, Finset.card_pair hvw] at hLe
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← hDssImg] at hDssF; obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hDssF
    have hE := P.inside_edge (t.cast hSzP.symm)
    obtain ⟨_, _, hvf, hwf, hvw, _⟩ := directed_edge_owners D.normalizedCover _ hE
    have hFval : (P.insideFace (t.cast hSzP.symm)).val = {(dr.st i).vR, dr.C.vertex i, dr.C.vertex (finRotate dr.C.length i)} := by
      rw [← hiEq, (dr.st i).fOut_val, ← dr.hNext i]
    have hvEq : P.vertex (t.cast hSzP.symm) ∈ ({(dr.st i).vR, dr.C.vertex i, dr.C.vertex (finRotate dr.C.length i)} : Finset _) := hFval ▸ hvf
    have hwEq : P.vertex (finRotate P.size (t.cast hSzP.symm)) ∈ ({(dr.st i).vR, dr.C.vertex i, dr.C.vertex (finRotate dr.C.length i)} : Finset _) := hFval ▸ hwf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvEq hwEq
    have hv' := hvEq.resolve_left fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_inter.mp (P.vertex_mem _)).2 (h ▸ (dr.st i).vR_mem)
    have hw' := hwEq.resolve_left fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_inter.mp (P.vertex_mem _)).2 (h ▸ (dr.st i).vR_mem)
    have hDirI : (dr.C.vertex i, dr.C.vertex (finRotate dr.C.length i)) ∈ dirE (P.insideFace (t.cast hSzP.symm)) := by
      rw [← hiEq, dr.hNext i]; exact (dr.st i).fOut_dir
    rcases hv' with hv1 | hv2 <;> rcases hw' with hw1 | hw2
    · exact absurd (hv1.trans hw1.symm) hvw
    · exact ⟨i, hv1, (congrArg P.vertex (Fin.ext (by rw [finRotate_val]; simp [hSzP]))).trans hw2⟩
    · rw [hv2, hw1] at hE; exact (positive_no_reverse D.normalizedCover _ hDirI hE).elim
    · exact absurd (hv2.trans hw2.symm) hvw
  have hShiftAll : ∀ m < K - 1, shellRing P (Fin.cast hK.symm ⟨(tNext.val + m) % K, Nat.mod_lt _ hKP⟩) =
      dr.C.vertex ⟨((finRotate dr.C.length iEar).val + m) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ := by
    intro m; induction m with
    | zero =>
      intro _
      have h1 : (⟨(tNext.val + 0) % K, Nat.mod_lt _ hKP⟩ : Fin K) = tNext :=
        Fin.ext (by show (tNext.val + 0) % K = tNext.val; rw [Nat.add_zero, Nat.mod_eq_of_lt tNext.isLt])
      have h2 : (⟨((finRotate dr.C.length iEar).val + 0) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ : Fin dr.C.length) =
          finRotate dr.C.length iEar :=
        Fin.ext (by show ((finRotate dr.C.length iEar).val + 0) % dr.C.length = _; rw [Nat.add_zero, Nat.mod_eq_of_lt (finRotate dr.C.length iEar).isLt])
      rw [h1, h2]; exact hIEarNext.symm
    | succ r ih =>
      intro hr; let t : Fin K := ⟨(tNext.val + r) % K, Nat.mod_lt _ hKP⟩
      have hL : (tNext.val + r) % K = (tEar.val + 1 + r) % K := by dsimp [tNext]; rw [Nat.mod_add_mod]
      have hNP : t ≠ tPrev := fun h => by
        have hv := congrArg Fin.val h; dsimp [t, tPrev] at hv; rw [hL] at hv; have := tEar.isLt
        by_cases c1 : tEar.val = 0
        · rw [c1] at hv; simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K)] at hv
          rw [Nat.mod_eq_of_lt (by omega : 1 + r < K)] at hv; omega
        · have hPr : tEar.val + K - 1 = (tEar.val - 1) + K := by omega
          rw [hPr, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : tEar.val - 1 < K)] at hv
          by_cases c2 : tEar.val + 1 + r < K
          · rw [Nat.mod_eq_of_lt c2] at hv; omega
          · have hM := mod_sub_self_lt (a := tEar.val + 1 + r) (K := K) (by omega) (by omega)
            rw [hM] at hv; omega
      have hNE : t ≠ tEar := fun h => by
        have hv := congrArg Fin.val h; dsimp [t] at hv; rw [hL] at hv; have := tEar.isLt
        by_cases c2 : tEar.val + 1 + r < K
        · rw [Nat.mod_eq_of_lt c2] at hv; omega
        · have hM := mod_sub_self_lt (a := tEar.val + 1 + r) (K := K) (by omega) (by omega)
          rw [hM] at hv; omega
      obtain ⟨j, hj1, hj2⟩ := hRimMatch t hNP hNE
      have hjEq : j = ⟨((finRotate dr.C.length iEar).val + r) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ :=
        dr.C.vertex_injective (hj1.symm.trans (ih (by omega)))
      have hNT : Fin.cast hK.symm ⟨(t.val + 1) % K, Nat.mod_lt _ hKP⟩ =
          Fin.cast hK.symm ⟨(tNext.val + (r + 1)) % K, Nat.mod_lt _ hKP⟩ :=
        Fin.ext (by dsimp [t]; rw [Nat.mod_add_mod, Nat.add_assoc])
      have hNJ : finRotate dr.C.length j =
          ⟨((finRotate dr.C.length iEar).val + (r + 1)) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ :=
        Fin.ext (by rw [finRotate_val, hjEq]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
      rw [← hNT, hj2, hNJ]
  have hOtherEar : ∀ i : Fin dr.C.length,
      (∃ f2 : D.Face, f2 ≠ (dr.st i).fOut ∧ dr.C.vertex i ∈ f2.val ∧
        dr.C.vertex (finRotate dr.C.length i) ∈ f2.val ∧ ∃ o ∈ BoundarySites D, o ∈ f2.val) ∨
      (i = iEar ∧ fEar ≠ (dr.st i).fOut ∧
        dr.C.vertex i ∈ fEar.val ∧ sEar ∈ fEar.val ∧ dr.C.vertex (finRotate dr.C.length i) ∈ fEar.val ∧
        ∃ fP : D.Face, fP ≠ fEar ∧ dr.C.vertex i ∈ fP.val ∧ sEar ∈ fP.val ∧ ∃ o ∈ BoundarySites D, o ∈ fP.val) := fun i => by
    by_cases hIs : i = iEar
    · right; subst i
      have hFNeOut : fEar ≠ (dr.st iEar).fOut := fun heq => by
        have h1 : (dr.st iEar).vR ∈ fEar.val := by rw [heq, (dr.st iEar).fOut_val]; simp
        rw [hEarVal] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h | h
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hVP_S) (dr.st iEar).vR_mem
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hEarShell) (dr.st iEar).vR_mem
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hVN_S) (dr.st iEar).vR_mem
      have hOv := P.outside_vertices (tPrev.cast hSzP.symm)
      have hB : P.support (tPrev.cast hSzP.symm) ∈ BoundarySites D := P.support_outer (tPrev.cast hSzP.symm)
      have hfPNe : P.outsideFace (tPrev.cast hSzP.symm) ≠ fEar := fun heq => by
        have hIn : P.support (tPrev.cast hSzP.symm) ∈ fEar.val := by rw [← heq, hOv]; simp
        rw [hEarVal] at hIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with h | h | h
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hB) hVP_S
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hB) hEarShell
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ hB) hVN_S
      exact ⟨rfl, hFNeOut, by rw [hEarVal, hiEar]; simp, by rw [hEarVal]; simp,
        by rw [hEarVal, hIEarNext]; simp, P.outsideFace (tPrev.cast hSzP.symm), hfPNe,
        by rw [hOv, hiEar]; exact Finset.mem_insert_self _ _,
        by rw [hOv, hRotP]; exact (show P.vertex (tEar.cast hSzP.symm) = sEar from htEar) ▸ by simp,
        P.support (tPrev.cast hSzP.symm), hB, by rw [hOv]; simp⟩
    · left
      let m := (i.val + (K - 1) - (finRotate dr.C.length iEar).val) % (K - 1)
      have hmLt : m < K - 1 := Nat.mod_lt _ (by omega)
      let t : Fin K := ⟨(tNext.val + m) % K, Nat.mod_lt _ hKP⟩
      have hShiftM := hShiftAll m hmLt
      have hIdxM : (⟨((finRotate dr.C.length iEar).val + m) % dr.C.length, Nat.mod_lt _ dr.C.length_pos⟩ : Fin dr.C.length) = i :=
        Fin.ext (by
          dsimp only [m]
          let a := (finRotate dr.C.length iEar).val
          have hA : a < K - 1 := hCLen ▸ (finRotate dr.C.length iEar).isLt
          have hB : i.val < K - 1 := hCLen ▸ i.isLt
          refine (congrArg (fun n => (a + (i.val + (K - 1) - a) % (K - 1)) % n) hCLen).trans ?_
          rw [Nat.add_mod_mod, show a + (i.val + (K - 1) - a) = i.val + (K - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hB])
      rw [hIdxM] at hShiftM
      have hNP_t : t ≠ tPrev := fun h => by
        have hV := hShiftM.symm; unfold shellRing at hV
        exact hIs (dr.C.vertex_injective (hV.trans (by rw [congrArg (Fin.cast hK.symm) h]; exact hiEar.symm)))
      have hNE_t : t ≠ tEar := fun h => by
        have hV := hShiftM.symm; unfold shellRing at hV
        exact hNotEar i (hV.trans (by rw [congrArg (Fin.cast hK.symm) h]; exact htEar))
      obtain ⟨j, hj1, hj2⟩ := hRimMatch t hNP_t hNE_t
      have hjEq : j = i := dr.C.vertex_injective (hj1.symm.trans hShiftM)
      have hV1 : P.vertex (t.cast hSzP.symm) = dr.C.vertex i := by rw [← hjEq]; simpa [shellRing] using hj1
      have hV2 : P.vertex (finRotate P.size (t.cast hSzP.symm)) = dr.C.vertex (finRotate dr.C.length i) := by
        have hS' : shellRing P (Fin.cast hK.symm ⟨(t.val + 1) % K, Nat.mod_lt _ hKP⟩) =
            P.vertex (finRotate P.size (t.cast hSzP.symm)) :=
          congrArg P.vertex (Fin.ext (by rw [finRotate_val]; simp [hSzP]))
        rw [← hjEq]; exact hS'.symm.trans hj2
      have hOv := P.outside_vertices (t.cast hSzP.symm); have hB := P.support_outer (t.cast hSzP.symm)
      refine ⟨P.outsideFace (t.cast hSzP.symm), fun heq => by
        have hIn : P.support (t.cast hSzP.symm) ∈ (dr.st i).fOut.val := by rw [← heq, hOv]; simp
        rw [(dr.st i).fOut_val] at hIn; simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with hD | h1 | h2
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) hB (hD ▸ (dr.st i).vR_mem)
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h1 ▸ hB) (dr.hS i)
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (h2 ▸ hB) (by rw [← dr.hNext i]; exact dr.hS _),
        by rw [hOv, hV1]; simp, by rw [hOv, hV2]; simp, P.support (t.cast hSzP.symm), hB, by rw [hOv]; simp⟩
  refine ⟨dr, hCLen, hK5, hDssImg, fun h12 h23 h34 h4 ha hb hab =>
      cycle_noncrossing_ear1' dr hEarShell hNotEar hOtherEar h12 h23 h34 h4 ha hb hab, fun p0 hp0Lt => ?_⟩
  · let ei := (iEar.val + (K - 1) - p0) % (K - 1)
    have hEiLt : ei < K - 1 := Nat.mod_lt _ (by omega)
    let fm := ei + 1
    have hFmLt : fm < K := by omega
    let i2f := (List.range K).filter (· != fm)
    let shW := (tEar.val + K - fm) % K
    have hI2fLen : i2f.length = K - 1 := filter_range_length hFmLt
    have hI2fAt (u : Nat) (hu : u < K - 1) : i2f.getD u 0 = if u < fm then u else u + 1 :=
      filt_range_getD hFmLt hu
    have hFmEq : fm = (i2f.getD ei 0 + 1) % K := by
      rw [hI2fAt ei hEiLt, ite_eq_left (by omega : ei < fm), Nat.mod_eq_of_lt hFmLt]
    have hRingEq (u : Fin (K - 1)) :
        cRing D hT ha0 hK shW ⟨i2f.getD u.val 0 % K, Nat.mod_lt _ hKP⟩ = dr.C.vertex (dr.fin (p0 + u.val)) := by
      let m := (u.val + (K - 1) - (ei + 1) % (K - 1)) % (K - 1)
      have hmLt : m < K - 1 := Nat.mod_lt _ (by omega)
      have hU_eq : (ei + 1 + m) % (K - 1) = u.val := by
        dsimp [m]; rw [Nat.add_mod_mod, show ei + 1 + (u.val + (K - 1) - (ei + 1) % (K - 1)) =
          u.val + (K - 1) + (K - 1) * ((ei + 1) / (K - 1)) by
            have := Nat.div_add_mod (ei + 1) (K - 1); have := Nat.mod_lt (ei + 1) (show 0 < K - 1 by omega); omega,
          Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      have hIV := i2f_shift_at (by omega) hFmLt hEiLt hFmEq hmLt
      rw [hU_eq] at hIV
      have hShM := hShiftAll m hmLt
      unfold shellRing at hShM
      have hLHS : cRing D hT ha0 hK shW ⟨i2f.getD u.val 0 % K, Nat.mod_lt _ hKP⟩ =
          P.vertex (Fin.cast hSzP.symm ⟨(tNext.val + m) % K, Nat.mod_lt _ hKP⟩) := by
        rw [cRing_val_eq]; congr 1; apply Fin.ext; dsimp [shW, tNext]
        rw [hIV]
        simp only [Nat.mod_mod, Nat.mod_add_mod]
        conv_lhs => rw [Nat.add_mod (tEar.val + K - fm), Nat.mod_mod, ← Nat.add_mod]
        rw [show tEar.val + K - fm + (fm + 1 + m) = (tEar.val + 1 + m) + K by have := tEar.isLt; have := hFmLt; omega,
            Nat.add_mod_right]
      refine hLHS.trans (hShM.trans (congrArg dr.C.vertex (Fin.ext ?_)))
      dsimp [RingD.fin]; rw [finRotate_val]
      refine (congrArg (fun n => ((iEar.val + 1) % n + m) % n) hCLen).trans
        ((?_ : ((iEar.val + 1) % (K - 1) + m) % (K - 1) = (0 + (p0 + u.val)) % (K - 1)).trans
          (congrArg (fun n => (0 + (p0 + u.val)) % n) hCLen.symm))
      rw [Nat.zero_add]
      have hIE := iEar.isLt; have hP0E : (p0 + ei) % (K - 1) = iEar.val := by
        dsimp [ei]; rw [Nat.add_mod_mod, show p0 + (iEar.val + (K - 1) - p0) = iEar.val + (K - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_add_mod, show (iEar.val + 1 + m) % (K - 1) = (p0 + (ei + 1 + m)) % (K - 1) by
        rw [← hP0E, show (p0 + ei) % (K - 1) + 1 + m = (p0 + ei) % (K - 1) + (1 + m) by omega,
            Nat.mod_add_mod]; congr 1; omega]
      conv_rhs => rw [← hU_eq]
      exact (Nat.add_mod_mod p0 (ei + 1 + m) (K - 1)).symm
    have hEarMap : cRing D hT ha0 hK shW ⟨fm % K, Nat.mod_lt _ hKP⟩ = sEar := by
      rw [cRing_val_eq]; rw [← htEar]; unfold shellRing; congr 1; apply Fin.ext; dsimp [shW]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, show tEar.val + K - fm + fm = tEar.val + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt tEar.isLt]
    have hVPMap : cRing D hT ha0 hK shW ⟨i2f.getD ei 0 % K, Nat.mod_lt _ hKP⟩ = vP := by
      rw [hRingEq ⟨ei, hEiLt⟩, ← hiEar]
      exact congrArg dr.C.vertex (Fin.ext (by
        dsimp [RingD.fin, ei]
        refine (congrArg (fun n => (0 + (p0 + (iEar.val + (K - 1) - p0) % (K - 1))) % n) hCLen).trans ?_
        rw [Nat.zero_add, Nat.add_mod_mod,
          show p0 + (iEar.val + (K - 1) - p0) = iEar.val + (K - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    have hVNMap : cRing D hT ha0 hK shW ⟨i2f.getD ((ei + 1) % (K - 1)) 0 % K, Nat.mod_lt _ hKP⟩ = vN := by
      rw [hRingEq ⟨(ei + 1) % (K - 1), Nat.mod_lt _ (by omega)⟩, ← hIEarNext]
      exact congrArg dr.C.vertex (Fin.ext (by
        rw [finRotate_val]; dsimp [RingD.fin, ei]
        refine (congrArg (fun n => (0 + (p0 + ((iEar.val + (K - 1) - p0) % (K - 1) + 1) % (K - 1))) % n) hCLen).trans
          ((?_ : _ = (iEar.val + 1) % (K - 1)).trans (congrArg (fun n => (iEar.val + 1) % n) hCLen.symm))
        rw [Nat.zero_add, Nat.add_mod_mod,
            show p0 + ((iEar.val + (K - 1) - p0) % (K - 1) + 1) =
              (p0 + 1) + (iEar.val + (K - 1) - p0) % (K - 1) by omega,
            Nat.add_mod_mod, show p0 + 1 + (iEar.val + (K - 1) - p0) = iEar.val + 1 + (K - 1) by omega,
            Nat.add_mod_right]))
    refine ⟨shW, i2f, [(ei, fm)], ei, hI2fLen,
      fun u hu => by rw [hI2fAt u hu]; split_ifs <;> omega,
      ⟨fm, rfl, by omega, hEiLt, hFmEq, rfl⟩, hRingEq, fun e => ?_⟩
    have he0 : e.val = 0 := Nat.lt_one_iff.mp e.isLt
    have heE : [(ei, fm)][e] = (ei, fm) := by change [(ei, fm)][e.val] = _; simp
    exact ⟨fEar, by rw [heE]; dsimp only; rw [hVPMap, hEarMap, hVNMap]; exact hEarDir⟩

/-! ### Final `5/5` `SkelS3CoreAlign` Class Constructors & Unified Dispatcher -/

/-- Shared lift from `walkCore_from_ring` + `checkClassSkelBank_sound` to `SkelS3CoreAlign`
on `optReflectCover mir D` (with exact `SkelBank00` membership and `checkSkelS3WF`). -/
private theorem coreAlign_of_bank
    {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    (hClean : oooBoundaryEdges D = ∅)
    {K d cSS dMin dMax : Nat} {noAdj44 no477 : Bool}
    (hK : shellCount D = K) (hd : deepCount D = d) (hCSS : cSS = 0 ∨ cSS = 1)
    {W : List Nat} {ddd : List (Nat × Nat × Nat)} {dInt : List Nat} {es : List (Nat × Nat)}
    {g ch : List Nat} {ei shW : Nat}
    (wc : WalkCore D hT ha0 K d cSS hK hd shW)
    (hBankOk : checkClassSkelBank K d cSS (dddFaces D).card dMin dMax noAdj44 no477 = true)
    (hSpec : (W, ddd, dInt, es) ∈ (if d == 4 then d4CoreSpecs (dddFaces D).card else d5CoreSpecs (dddFaces D).card))
    (hComp : g ∈ compositions W.length (K - cSS))
    (hEval : evalWalkComp d W dInt es (K - cSS) dMin dMax noAdj44 no477 g = some ch)
    (hWcKp : wc.Kp = K - cSS)
    (hWcDss : wc.dss = (buildCoreFromComp (K - cSS) W g).1)
    (hWcSdd : wc.sdd = (buildCoreFromComp (K - cSS) W g).2)
    (hWcDdd : wc.ddd = ddd)
    (hEi : ei ∈ (if cSS == 0 then [0] else List.range (K - cSS)))
    (hWcEar : cSS = 1 → ∃ rep fm, wc.ears = [(rep, fm)] ∧ rep = ei) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[Int.ofNat K, Int.ofNat d, Int.ofNat cSS, Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  obtain ⟨sd, sb, sid, sk, sh, mir, perm, hSd, hSb, hFind, hWF, hMatch⟩ :=
    checkClassSkelBank_sound hBankOk hSpec hComp hEval hEi
  have hFmE : ∀ rep fm, sk.ears.toList = [(rep, fm)] → (sk.sddEdgeNbrs.getD fm #[]).size = 0 :=
    fun _ _ hSE => skelBank_ear_sdd_empty_of_find hSd hSb hFind hSE
  rw [← hWcKp] at hMatch hWcDss hWcSdd
  cases mir
  · dsimp only [Bool.false_eq_true, ↓reduceIte] at hMatch
    rw [← hWcDss, ← hWcSdd, ← hWcDdd] at hMatch
    obtain ⟨shSk, hAl⟩ := walkCore_to_skelS3CoreAlign wc sk hWF hFmE sh perm ei hWcEar hMatch
    have hSkK : sk.K = K := by
      unfold checkMatchCoreAt at hMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      exact hMatch.1.1.1.1.1.1.1.1.1.1.1.1
    exact ⟨sd, sb, sid, sk, false, shSk, hWF, hSkK.symm ▸ hK, hSd, hSb, hFind, hAl⟩
  · dsimp only [↓reduceIte] at hMatch
    rw [← hWcDss, ← hWcSdd, ← hWcDdd] at hMatch
    obtain ⟨shM, wc', hKp', hDss', hSdd', hDdd', hEar'⟩ := walkCore_mirror hClean wc hCSS
    rw [← hDss', ← hSdd', ← hDdd'] at hMatch
    let eiM := (wc.Kp + wc.Kp - 2 - ei) % wc.Kp
    have hEarM : cSS = 1 → ∃ rep fm, wc'.ears = [(rep, fm)] ∧ rep = eiM := fun h1 => by
      obtain ⟨r1, f1, hE1, hR1⟩ := hWcEar h1
      obtain ⟨r2, f2, r2', f2', hE2, hE2', hR2'⟩ := hEar' h1
      rw [hE1] at hE2; cases hE2
      exact ⟨r2', f2', hE2', by rw [hR2', hR1]⟩
    obtain ⟨shSk, hAl⟩ := walkCore_to_skelS3CoreAlign wc' sk hWF hFmE sh perm eiM hEarM (by rw [hKp']; exact hMatch)
    have hSkK : sk.K = K := by
      unfold checkMatchCoreAt at hMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      exact hMatch.1.1.1.1.1.1.1.1.1.1.1.1
    exact ⟨sd, sb, sid, sk, true, shSk, hWF, hSkK.symm ▸ ((reflectCover_shellCount D).trans hK),
      hSd, hSb, hFind, hAl⟩

/-- **Class 1/5 (Unconditional)**: `(d=4, cSS=0, B=16, K=10, {bh, z})` (`320` sids, `f ∈ {0,1,2}`). -/
theorem d4_cSS0_B16_K10_coreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = 16) (hK : shellCount D = 10) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[10, 4, 0, Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  have hCaps := deep_star_deg_cap_unconditional_of_cover D hT hm30
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 9 := fun z hz =>
    ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCaps.2.1 hB he1 z hz⟩
  have hFLe := d4_ddd_le_two' D hT hm30 hd
  obtain ⟨dr, hCLen, hDssImg, hNC, hRingMap⟩ := clean_ring_d45 D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
    walkCore_from_ring hm30 hK hd (Or.inl rfl) (by decide : 10 + 0 = 10) (Or.inl rfl)
      dr hCLen hDssImg hFLe hNC hDeg false false (by simp) (by simp) hRingMap
  have hBankOk : checkClassSkelBank 10 4 0 (dddFaces D).card 4 9 false false = true := by
    interval_cases (dddFaces D).card
    · exact skelBank_d4_cSS0_K10_f0_ok
    · exact skelBank_d4_cSS0_K10_f1_ok
    · exact skelBank_d4_cSS0_K10_f2_ok
  exact coreAlign_of_bank (oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0) hK hd (Or.inl rfl)
    wc hBankOk hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar

/-- **Class 2/5 (Unconditional)**: `(d=4, cSS=0, B=17, K=9, {bh, z})` (`187` sids, `f ∈ {0,1,2}`). -/
theorem d4_cSS0_B17_K9_coreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = 17) (hK : shellCount D = 9) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[9, 4, 0, Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  have hCaps := deep_star_deg_cap_unconditional_of_cover D hT hm30
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 9 := fun z hz =>
    ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCaps.2.2.2.1 hB he1 z hz⟩
  have hFLe := d4_ddd_le_two' D hT hm30 hd
  obtain ⟨dr, hCLen, hDssImg, hNC, hRingMap⟩ := clean_ring_d45 D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
    walkCore_from_ring hm30 hK hd (Or.inl rfl) (by decide : 9 + 0 = 9) (Or.inl rfl)
      dr hCLen hDssImg hFLe hNC hDeg false false (by simp) (by simp) hRingMap
  have hBankOk : checkClassSkelBank 9 4 0 (dddFaces D).card 4 9 false false = true := by
    interval_cases (dddFaces D).card
    · exact skelBank_d4_cSS0_K9_f0_ok
    · exact skelBank_d4_cSS0_K9_f1_ok
    · exact skelBank_d4_cSS0_K9_f2_ok
  exact coreAlign_of_bank (oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0) hK hd (Or.inl rfl)
    wc hBankOk hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar

/-- **Class 3/5 (Unconditional)**: `(d=5, cSS=0, B=16, K=9, {bh, z})` (`1273` sids, `f ∈ {0,1,2,3}`). -/
theorem d5_cSS0_B16_K9_coreAlign
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = 16) (hK : shellCount D = 9) (hd : deepCount D = 5)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf3 : (dddFaces D).card ≤ 3) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[9, 5, 0, Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  have hCaps := deep_star_deg_cap_unconditional_of_cover D hT hm30
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 9 := fun z hz =>
    ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hCaps.2.1 hB he1 z hz⟩
  obtain ⟨dr, hCLen, hDssImg, hNC, hRingMap⟩ := clean_ring_d45 D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
    walkCore_from_ring hm30 hK hd (Or.inr rfl) (by decide : 9 + 0 = 9) (Or.inl rfl)
      dr hCLen hDssImg (by simpa using hf3) hNC hDeg true false
      (fun _ _ h1 _ h2 ha g1 g2 => unconditional_b16_no_adjacent_deg4_deep D hT hm30 hB h1 h2 ha g1 g2)
      (by simp) hRingMap
  have hBankOk : checkClassSkelBank 9 5 0 (dddFaces D).card 4 9 true false = true := by
    interval_cases (dddFaces D).card
    · exact skelBank_d5_cSS0_K9_f0_ok
    · exact skelBank_d5_cSS0_K9_f1_ok
    · exact skelBank_d5_cSS0_K9_f2_ok
    · exact skelBank_d5_cSS0_K9_f3_ok
  exact coreAlign_of_bank (oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0) hK hd (Or.inl rfl)
    wc hBankOk hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar

/-- **Class 4/5**: `(d=4, cSS=1, B=16, K=10, all)` (`107` sids, `f ∈ {1, 2}`), via `K3HigherDEarDegBoundsEx`. -/
theorem d4_cSS1_B16_K10_coreAlign (hBnd : K3HigherDEarDegBoundsEx)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = 16) (hK : shellCount D = 10) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf12 : (dddFaces D).card = 1 ∨ (dddFaces D).card = 2)
    (hGC : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxCoreFanDegree D ≤ 3)
    (hGT : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D ≤ 3) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[10, 4, 1, Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  obtain ⟨dr, hCLen, _, hDssImg, hNC, hRingMap⟩ := ear1_ring_d4 D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  rcases hf12 with hf1 | hf2
  · have hDeg := hBnd.md26_f1_deg56 D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf1 hGC hGT
    obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
      walkCore_from_ring hm30 hK hd (Or.inl rfl) (by decide : 9 + 1 = 10) (Or.inr rfl)
        dr hCLen hDssImg (by rw [hf1]; decide) hNC hDeg false false (by simp) (by simp) hRingMap
    exact coreAlign_of_bank hClean hK hd (Or.inr rfl) wc
      (by rw [hf1]; exact skelBank_d4_cSS1_K10_f1_ok) hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar
  · by_cases hG3 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxCoreFanDegree D = 3 ∨ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D = 3
    · have hDeg := hBnd.md26_f2_g3_deg56 D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hG3 hGC hGT
      obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
        walkCore_from_ring hm30 hK hd (Or.inl rfl) (by decide : 9 + 1 = 10) (Or.inr rfl)
          dr hCLen hDssImg (by rw [hf2]; decide) hNC hDeg false false (by simp) (by simp) hRingMap
      exact coreAlign_of_bank hClean hK hd (Or.inr rfl) wc
        (by rw [hf2]; exact skelBank_d4_cSS1_K10_f2_g3_ok) hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar
    · push Not at hG3
      have ⟨hMax7, hNo477⟩ := hBnd.md26_f2_le2_deg47_no477 D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 (by omega) (by omega)
      have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 7 := fun z hz =>
        ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hMax7 z hz⟩
      obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
        walkCore_from_ring hm30 hK hd (Or.inl rfl) (by decide : 9 + 1 = 10) (Or.inr rfl)
          dr hCLen hDssImg (by rw [hf2]; decide) hNC hDeg false true (by simp) (fun _ => hNo477) hRingMap
      exact coreAlign_of_bank hClean hK hd (Or.inr rfl) wc
        (by rw [hf2]; exact skelBank_d4_cSS1_K10_f2_le2_ok) hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar

/-- **Class 5/5**: `(d=4, cSS=1, B=17, K=9, all)` (`22` sids, `f = 2`), via `K3HigherDEarDegBoundsEx`. -/
theorem d4_cSS1_B17_K9_coreAlign (hBnd : K3HigherDEarDegBoundsEx)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hB : D.B = 17) (hK : shellCount D = 9) (hd : deepCount D = 4)
    (hc1 : singlePocketCount D = 1) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hf2 : (dddFaces D).card = 2)
    (hGC : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxCoreFanDegree D ≤ 3)
    (hGT : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D ≤ 3) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[9, 4, 1, Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hMax6 := hBnd.md71_f2_deg46 D hT hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hGC hGT
  have hDeg : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z ∧ siteDegree D z ≤ 6 := fun z hz =>
    ⟨interior_degree_ge_four D (DeepSites_subset_interior D hz), hMax6 z hz⟩
  obtain ⟨dr, hCLen, _, hDssImg, hNC, hRingMap⟩ := ear1_ring_d4 D hT ha0 hm30 hc1 hc2 he1 hq0 hK
  obtain ⟨W, ddd, dInt, es, g, ch, ei, shW, wc, hSpec, hComp, hEval, hKp', hDss', hSdd', hDdd', hEi, hEar⟩ :=
    walkCore_from_ring hm30 hK hd (Or.inl rfl) (by decide : 8 + 1 = 9) (Or.inr rfl)
      dr hCLen hDssImg (by rw [hf2]; decide) hNC hDeg false false (by simp) (by simp) hRingMap
  exact coreAlign_of_bank hClean hK hd (Or.inr rfl) wc
    (by rw [hf2]; exact skelBank_d4_cSS1_K9_f2_ok) hSpec hComp hEval hKp' hDss' hSdd' hDdd' hEi hEar

/-- Unified dispatcher constructing `SkelS3CoreAlign` for all `5/5` occurring
`(d ∈ {4, 5}, cSS ∈ {0, 1})` classes of `DPPart00..07` from `K3HigherDEarCorePeelHyp`
(`fd[129, 133, 161, 132]`); the `3` `cSS = 0` classes are completely unconditional. -/
theorem d45_coreAlign_all5_of_corePeel (hCP : K3HigherDEarCorePeelHyp)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hc2 : doublePocketCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hCls :
      (deepCount D = 4 ∧ singlePocketCount D = 0 ∧ D.B = 16 ∧ shellCount D = 10) ∨
      (deepCount D = 4 ∧ singlePocketCount D = 0 ∧ D.B = 17 ∧ shellCount D = 9) ∨
      (deepCount D = 5 ∧ singlePocketCount D = 0 ∧ D.B = 16 ∧ shellCount D = 9 ∧ (dddFaces D).card ≤ 3) ∨
      (deepCount D = 4 ∧ singlePocketCount D = 1 ∧ D.B = 16 ∧ shellCount D = 10 ∧
        ((dddFaces D).card = 1 ∨ (dddFaces D).card = 2) ∧
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxCoreFanDegree D ≤ 3 ∧ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D ≤ 3) ∨
      (deepCount D = 4 ∧ singlePocketCount D = 1 ∧ D.B = 17 ∧ shellCount D = 9 ∧
        (dddFaces D).card = 2 ∧
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxCoreFanDegree D ≤ 3 ∧ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D ≤ 3)) :
    ∃ (sd : Array Int) (sb : K2Map (Array Int) SkelS3) (sid : Nat) (sk : SkelS3)
      (mir : Bool) (shSk : Nat) (hWF : checkSkelS3WF sk = true)
      (hSkK : shellCount (optReflectCover mir D) = sk.K),
      SkelBank00.skel_bank_2054.decode = some sd ∧
      decodeSkelBankS3 sd = some sb ∧
      sb.find? #[Int.ofNat (shellCount D), Int.ofNat (deepCount D),
                 Int.ofNat (singlePocketCount D), Int.ofNat sid] = some sk ∧
      Nonempty (SkelS3CoreAlign (optReflectCover mir D)
        (by cases mir <;> [exact hT; exact reflectCover_residualTarget D hT])
        (by cases mir <;> [exact ha0; exact (reflectCover_attachedLeafCount D hT.1).trans ha0])
        sk hSkK shSk hWF) := by
  have hBnd := k3HigherDEarDegBoundsEx_of_corePeel hCP
  rcases hCls with ⟨hd, hc1, hB, hK⟩ | ⟨hd, hc1, hB, hK⟩ | ⟨hd, hc1, hB, hK, hf3⟩ |
    ⟨hd, hc1, hB, hK, hf12, hGC, hGT⟩ | ⟨hd, hc1, hB, hK, hf2, hGC, hGT⟩
  · simpa [hK, hd, hc1] using d4_cSS0_B16_K10_coreAlign D hT ha0 hm30 hB hK hd hc1 hc2 he1 hq0
  · simpa [hK, hd, hc1] using d4_cSS0_B17_K9_coreAlign D hT ha0 hm30 hB hK hd hc1 hc2 he1 hq0
  · simpa [hK, hd, hc1] using d5_cSS0_B16_K9_coreAlign D hT ha0 hm30 hB hK hd hc1 hc2 he1 hq0 hf3
  · simpa [hK, hd, hc1] using d4_cSS1_B16_K10_coreAlign hBnd D hT ha0 hm30 hB hK hd hc1 hc2 he1 hq0 hf12 hGC hGT
  · simpa [hK, hd, hc1] using d4_cSS1_B17_K9_coreAlign hBnd D hT ha0 hm30 hB hK hd hc1 hc2 he1 hq0 hf2 hGC hGT

end

end DiskCovering.N30.Lower.Residual.PartitionTree.SchemaThreeHigherD
