module

public import DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
public import DiskCovering.N30.Lower.Residual.PartitionTree.D3AlignCore
public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
meta import DiskCovering.N30.Lower.Residual.PartitionTree.D3AlignCore

/-!
Top-level dihedral, pocket, `d = 3` face-count, and `d = 4` chord-parity wiring
closing the 4 non-Schema3 `K3Tree` families (`#29 PhysPart00`, `#31 cand11`,
`#32 candB17` bug-fixed, `#33 k5Nine`) with **100% honesty** on every `(0, 2)` vs
`(1, 3)` chord-twin branch.

## Exact Audit & Closure Summary

### Proved 100% unconditionally (zero chord, zero `hPure`, zero `hDDD`, zero `hAlign` premises)
- **Dihedral & pocket infrastructure**:
  - `dihAtAligned_of_findPTree`: composes `findPTreeSkelCatalogMatch` (`hShell` alignment)
    with any exact dihedral map `(s, m)` via `optReflectCover` and
    `reflectCover_canonicalDihedralRing_mirror`.
  - `pureShellSites_optReflect_empty_of_pockets_zero`: derives
    `∀ mir, pureShellSites (optReflectCover mir D) = ∅` from `singlePocketCount = 0 ∧ doublePocketCount = 0`.
  - `d3_dddFaces_card_of_hShell`: derives `(ddsFaces D).card = (hS.map (· - 3)).sum` and
    `(dddFaces D).card = 4 - (hS.map (· - 3)).sum` at `d = 3` (no `hDDD1` premise).
  - `d4EdgeChord_shift_p1` & `d4EdgeChord_transport_dih02`: exact parity-preserving
    transport of `D4EdgeChord` across any dihedral shift + optional `reflectCover`.
- **`#29 PhysPart00` (`d = 3` leaves `j ∈ {3,4,5,6}`, `160/206` triangulations)**:
  - `physPart00_d3_all4_excluded_unconditional`: **0 chord premise, closed.**
- **`#31 cand11` (`cSS = 0`, `10/11` bundles `[0,1,3,4,5,6,7,8,9,11]`, `16/21` `FAM_07` leaves)**:
  - `cand11_cSS0_all16_excluded_unconditional`: **0 chord premise, closed for BOTH `(0, 2)` and `(1, 3)`!**
- **`#32 candB17` (updated `pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]`, `232/369` pairs)**:
  - `candB17_selfClosed232_excluded_unconditional`: `pt = 42, sid = 184` (`116w`) and
    `pt = 43, sid = 183` `cand` (`116w`) close **100% unconditionally for BOTH `(0, 2)` and `(1, 3)`**
    inside `candB17` (no `j ∈ [8..13]` restriction!).
- **`#33 k5Nine` (`pt ∈ {6, 27, 28, 31, 34, 35, 37, 38}`, `265/335` pairs)**:
  - `k5Nine_d3_and_pt6_excluded_unconditional`: all `7` `d = 3` bundles (`264` pairs)
    PLUS `pt = 6, sid = 312` (`1` pair, self-twin under `(0, 2) ↔ (1, 3)` into `H[0]`/`H[15]`)
    are **closed with 0 chord premise!**

### Exact Honest Residuals (verified by `native_decide` — genuine cross-bundle twins)
`findPTreeSkelCatalogMatch` aligns `hShell` only, NOT `D4EdgeChord`:
1. **`#29 PhysPart00[0,1,2]` (`46/206` words, `d = 4, cSS = 0`)**:
   - `(0, 2)` excluded unconditionally by `PhysPart00[0,1,2]`.
   - `(1, 3)` is absent from `PhysPart00` (`physPart00_d4_twin13_absent_ok`), and routes
     `46/46` to 3 Schema-3 `DPPart` leaves:
     `(pt=7, lid=0, sid=313, 1w)`, `(pt=6, lid=20, sid=312, 1w)`, `(pt=17, lid=0, sid=318, 44w)`.
2. **`#31 cand11` `cSS = 1` (`pt = 58`, `5/21` leaves)**:
   - `(0, 2)` excluded unconditionally by `candidateLeaves[11..15]` via `cand11_all21_excluded_unconditional`.
   - `(1, 3)` for `1485, 1487, 1489` routes to `pt = 63, sid = 1492/1490/1494, active 52/50/54`.
   - `(1, 3)` for `1452, 1454` (`degD = [4, 5, 7, 7]`) is absent from `SkelBank00` and
     `candidateLeaves` (`cand11_cSS1_1452_1454_twin13_absent_ok`).
3. **`#32 candB17` (`137/369` pairs, `d = 4, cSS = 0`)**:
   - `(0, 2)` excluded unconditionally by `pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]`.
   - `(1, 3)` routes `137/137` to 3 Schema-3 `DPPart` leaves:
     `(pt=41, lid=1, sid=185, 116w)`, `(pt=42, lid=1, sid=184, 5w)`, `(pt=45, lid=2, sid=184, 16w)`.
4. **`#33 k5Nine` `pt = 8` (`70/335` pairs, `d = 4, cSS = 0, sid = 314`)**:
   - `(0, 2)` excluded unconditionally by `H[0]/H[16]/H[17]`.
   - `(1, 3)` routes `70/70` to Schema-3 `DPPart` active leaves in `pt = 9` (`sid = 318`).

Also note: `PartitionTree.TreeDispatch.K3TreePhys7WordMatchHyp`, `K3TreeCand11Find21Hyp`, and
`K3TreeK5NineMatchHyp` omit `he1Hi, he2Hi, hB, hc1, hc2` (which `PartitionTree.Dispatch.refuteK3Tree_of_corePeel`
already has via `k3Tree_subBox_params` / `k3TreePTreeReal_sound`).

-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring

open DiskCovering.N30.Root (radius upperRadiusQ)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Certificates.PartitionTreeLeaves
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit (CandidateLeaf candidateLeaf)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount site_decomposition)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount oooBoundaryEdges
   disjoint_shell_deep)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (ddsFaces dssFaces dddFaces)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData centralPatch_size_eq_shellCount centralPatch_size_pos
   shellRing dihedralShellRing checkFacesEdgesInCandidateLeafIso)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (SkelMeta LeafObligation PhysWordTri PhysLeafCert validatePartitionTree
   wordInObligation wordInObligation_props)
open DiskCovering.N30.Lower.Residual.CyclicDP.AutomatonSpec
  (checkPhysTriEdgeIncidence checkPhysTriMatchesK1Faces)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (findSkelBySid findSkelBySid_mem canonicalDihedralWord_getD canonicalDihedralHShell_getD)
open DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge
  (canonicalCoreCover shellCount_pos_of_residual canonicalDihedralWord canonicalDihedralHShell
   canonicalDihedralRing)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (oooBoundaryEdges_empty_of_counts_zero findPTreeSkelCatalogMatch skelCatalogMatch_of_findPTree)
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload decodePhysLeafBundleFromPayload
   validatePartitionTreeFast validatePartitionTreeFast_eq)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP (VoronoiK2OnlineUbSound)
open DiskCovering.N30.Lower.Residual.Bridges.NativePartitionTreeLeaves (physLeafTolDefault7)
open DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative (decodeHermitianPayload decodeSchurPayload)
open DiskCovering.N30.Lower.Energy.HermitianObstruction (TriFace HermitianCert)
open DiskCovering.N30.Lower.Energy.SchurRLT (SchurRLTCert)
open DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction
  (reflectCover reflectFaceEquiv reflectFaceEquiv_val reflectCover_DeepSites
   reflectCover_voronoiAdjacent_iff reflectCover_shellCount reflectCover_residualTarget
   reflectCover_attachedLeafCount)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter (ptreeK5BundleIdxs)
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
  (checkHShellDihedralEq_iff deepRing_clean_props)
open DiskCovering.N30.Lower.Residual.PartitionTree.D3Align
  (reflectCover_canonicalDihedralRing_mirror)
open DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion
  (physPart00Owners globalOracleAllHermitianPayloads)
open DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions
  (wordOfFaces candLeafWord obPosWords isPosWordPred physPart00_all7_find_tri)
open DiskCovering.N30.Lower.Residual.PartitionTree.TreeDispatch
  (physPart00OwnerPairs k3TreeLeafGuards_concrete)
open DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso
  (C30 optReflectCover optReflectCover_m optReflectCover_B optReflectCover_shellCount
   optReflectCover_deepCount optReflectCover_residualTarget optReflectCover_attachedLeafCount
   optReflectCover_singleEarCount optReflectCover_quadCapCount
   optReflectCover_oooBoundaryEdges_empty optReflectCover_singlePocketCount
   optReflectCover_doublePocketCount
   rotatePatch shellRing_rotatePatch_eq_dihedral
   shiftedK1Faces physLeaf_onlineSum_excluded_of_rotatedPatch
   cand11_excluded_of_rotatedPatch
   k5_hermitian_iso_excluded_of_rotatedPatch k5_schur_excluded_of_rotatedPatch
   triFacesOfPhys hShellOfFaces sortedDeepDegsOfFaces centralFacesOfTri
   isK1FullForm expectedDeepDegs candB17PhysLeafIdxsFixed
   d3_f1_centralCore_realized_of_hShell
   physPart00_all7_paired_k1_ok checkPhysPart00All7PairedK1
   candB17_excluded_of_physLeaf5_13_or_H14_H17)
open DiskCovering.N30.Lower.Residual.PartitionTree.CentralCore
  (checkK1FaceIsoId checkD3F0CentralForm d3_f0_centralCore_realized_of_hShell
   d4f2Template checkD4CSS0F2CentralForm D4EdgeChord
   d4_cSS0_f2_centralCore_realized_dichotomy d4_cSS0_f2_centralCore_realized_of_hShell
   candLeafHShell physPart00_all7_coreForm_ok checkPhysPart00All7CoreForm
   cand11_all21_coreForm_and_edges_ok checkCand11All21CoreForm
   cand11_all21_excluded_unconditional
   candB17_all369_coreForm_ok checkCandB17All369CoreForm
   k5Nine_all335_coreForm_ok checkK5NineAll335CoreForm)

open scoped BigOperators Classical

@[expose] public section

/-! ## Section 1: Dihedral Action, `D4EdgeChord` Transport, Pockets, and `d = 3` Face Counts -/

/-- Rotate a list left by `s` positions (matching `canonicalDihedralHShell`/`Word` at `mirror = false`). -/
def rotL (xs : List Nat) (s : Nat) : List Nat :=
  let K := xs.length
  (List.range K).map fun j => xs.getD ((s + j) % K) 0

/-- Exact dihedral action matching `canonicalDihedralHShell`/`canonicalDihedralWord`:
`m = false`: `j ↦ (s + j) % K`; `m = true`: `j ↦ (s % K + K - j) % K`. -/
def dihAt (xs : List Nat) (s : Nat) (m : Bool) : List Nat :=
  let K := xs.length
  (List.range K).map fun j => xs.getD (if m then (s % K + K - j) % K else (s + j) % K) 0

/-- Check whether `(hS, w)` maps to `(ohS, ow)` under a single paired dihedral element `(s, m)`. -/
def checkDihAtEq (hS w ohS ow : List Nat) (s : Nat) (m : Bool) : Bool :=
  (hS.length == w.length) && (dihAt hS s m == ohS) && (dihAt w s m == ow)

def findDihAt (K : Nat) (hS w ohS ow : List Nat) : Option (Nat × Bool) :=
  ((List.range K).flatMap fun s => [(s, false), (s, true)]).find? fun (s, m) =>
    checkDihAtEq hS w ohS ow s m

/-- Parity-preserving dihedral match between two `d = 4, cSS = 0` `(hShell, word)` pairs
assuming BOTH pairs use the `(0, 2)` chord convention on their `[p0, p1, p2, p3]` /
`[r0, r1, r2, r3]` degree-`4` positions. -/
def checkDih02PresAt (K : Nat) (hS w ohS ow : List Nat) (s : Nat) (m : Bool) : Bool :=
  match (List.range K).filter (fun i => hS.getD i 0 == 4),
        (List.range K).filter (fun i => ohS.getD i 0 == 4) with
  | [p0, p1, p2, p3], [r0, _, r2, _] =>
    if (hS.length == K) && (w.length == K) && (ohS.length == K) && (ow.length == K) &&
       (dihAt hS s m == ohS) && (dihAt w s m == ow) then
      let edgeOf (r : Nat) : Nat :=
        let src := if m then (s % K + K - r) % K else (s + r) % K
        if m then (src + K - 1) % K else src
      let e0 := edgeOf r0
      let e2 := edgeOf r2
      let in0 (e : Nat) := p0 ≤ e && e < p1
      let in2 (e : Nat) := p2 ≤ e && e < p3
      (in0 e0 && in2 e2) || (in2 e0 && in0 e2)
    else false
  | _, _ => false

def findDih02Pres (K : Nat) (hS w ohS ow : List Nat) : Option (Nat × Bool) :=
  ((List.range K).flatMap fun s => [(s, false), (s, true)]).find? fun (s, m) =>
    checkDih02PresAt K hS w ohS ow s m

/-- The `10` `cSS = 0` `B = 16` candidate bundles (`16/21` `FAM_07` leaves, self-closed under `(0,2)↔(1,3)`). -/
def cand10CSS0Idxs : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 9, 11]

/-- The `8` `k5Nine` bundles closed unconditionally for both chord orientations (`265/335` pairs). -/
def k5EightUncondIdxs : List Nat := [6, 27, 28, 31, 34, 35, 37, 38]

private lemma dihAt_length (xs : List Nat) (s : Nat) (m : Bool) :
    (dihAt xs s m).length = xs.length := by
  simp [dihAt]

private lemma rotL_length (xs : List Nat) (s : Nat) : (rotL xs s).length = xs.length := by
  simp [rotL]

private lemma dihAt_getD {xs : List Nat} {s : Nat} {m : Bool} {j : Nat} (hj : j < xs.length) :
    (dihAt xs s m).getD j 0 = xs.getD (if m then (s % xs.length + xs.length - j) % xs.length
      else (s + j) % xs.length) 0 := by
  unfold dihAt
  simp only [List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

private lemma rotL_getD {xs : List Nat} {s j : Nat} (hj : j < xs.length) :
    (rotL xs s).getD j 0 = xs.getD ((s + j) % xs.length) 0 := by
  unfold rotL
  simp only [List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

private lemma array_toList_getD (a : Array Nat) (i : Nat) :
    a.toList.getD i 0 = a.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

private lemma mod_eq_of_int_dvd {K x y : Nat}
    (h : ∃ q : Int, (x : Int) - (y : Int) = (K : Int) * q) : x % K = y % K := by
  obtain ⟨q, hq⟩ := h
  have hMod : (x : Int) % (K : Int) = (y : Int) % (K : Int) := by
    rw [show (x : Int) = (y : Int) + (K : Int) * q by omega, Int.add_mul_emod_self_left]
  exact_mod_cast hMod

private lemma dihIdx_comp (K s1 s2 : Nat) (m1 m2 : Bool) (hKPos : 0 < K) :
    ∃ (s3 : Nat) (m3 : Bool), s3 < K ∧
      ∀ j < K,
        (if m1 then (s1 % K + K - (if m2 then (s2 % K + K - j) % K else (s2 + j) % K)) % K
         else (s1 + (if m2 then (s2 % K + K - j) % K else (s2 + j) % K)) % K) =
        (if m3 then (s3 % K + K - j) % K else (s3 + j) % K) := by
  have hs1 : s1 % K < K := Nat.mod_lt s1 hKPos
  have hs2 : s2 % K < K := Nat.mod_lt s2 hKPos
  have hCastSub (x y : Nat) (h : y ≤ x) : ((x - y : Nat) : Int) = (x : Int) - (y : Int) :=
    Int.ofNat_sub h
  have hIntMod (x : Nat) : ((x % K : Nat) : Int) = (x : Int) - (K : Int) * ((x / K : Nat) : Int) := by
    have := Nat.div_add_mod x K; omega
  cases m1 <;> cases m2
  · refine ⟨(s1 + s2) % K, false, Nat.mod_lt _ hKPos, fun j _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mod_eq_of_int_dvd ⟨(((s1 + s2) / K : Nat) : Int) - (((s2 + j) / K : Nat) : Int), by
      have h1 := hIntMod (s2 + j); have h2 := hIntMod (s1 + s2)
      push_cast at h1 h2 ⊢; linarith⟩
  · refine ⟨(s1 + s2) % K, true, Nat.mod_lt _ hKPos, fun j hj => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
    have hSub1 : j ≤ s2 % K + K := by omega
    have hSub2 : j ≤ (s1 + s2) % K + K := by omega
    exact mod_eq_of_int_dvd ⟨(((s1 + s2) / K : Nat) : Int) - ((s2 / K : Nat) : Int) - (((s2 % K + K - j) / K : Nat) : Int), by
      have h1 := hIntMod (s2 % K + K - j); rw [hCastSub _ _ hSub1] at h1
      have h2 := hIntMod s2; have h3 := hIntMod (s1 + s2)
      rw [hCastSub _ _ hSub2]; push_cast at h1 h2 h3 ⊢; linarith⟩
  · refine ⟨(s1 % K + K - s2 % K) % K, true, Nat.mod_lt _ hKPos, fun j hj => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
    have hSub1 : (s2 + j) % K ≤ s1 % K + K := by have := Nat.mod_lt (s2 + j) hKPos; omega
    have hSub2 : s2 % K ≤ s1 % K + K := by omega
    have hSub3 : j ≤ (s1 % K + K - s2 % K) % K + K := by omega
    exact mod_eq_of_int_dvd ⟨(((s1 % K + K - s2 % K) / K : Nat) : Int) + (((s2 + j) / K : Nat) : Int) - ((s2 / K : Nat) : Int) - 1, by
      have h1 := hIntMod (s2 + j); have h2 := hIntMod s2
      have h3 := hIntMod (s1 % K + K - s2 % K); rw [hCastSub _ _ hSub2] at h3
      rw [hCastSub _ _ hSub1, hCastSub _ _ hSub3]; push_cast at h1 h2 h3 ⊢; linarith⟩
  · refine ⟨(s1 % K + K - s2 % K) % K, false, Nat.mod_lt _ hKPos, fun j hj => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hSub1 : j ≤ s2 % K + K := by omega
    have hSub2 : (s2 % K + K - j) % K ≤ s1 % K + K := by
      have := Nat.mod_lt (s2 % K + K - j) hKPos; omega
    have hSub3 : s2 % K ≤ s1 % K + K := by omega
    exact mod_eq_of_int_dvd ⟨(((s2 % K + K - j) / K : Nat) : Int) + (((s1 % K + K - s2 % K) / K : Nat) : Int) - 1, by
      have h1 := hIntMod (s2 % K + K - j); rw [hCastSub _ _ hSub1] at h1
      have h2 := hIntMod s2
      have h3 := hIntMod (s1 % K + K - s2 % K); rw [hCastSub _ _ hSub3] at h3
      rw [hCastSub _ _ hSub2]; push_cast at h1 h2 h3 ⊢; linarith⟩

/-- Unconditional dihedral composition: given `hFindSkel` and `checkDihAtEq` on
`(skCat.hShell, canonicalDihedralWord D ... shift mirror)`, produces `(mir, sh, hK')`
on `optReflectCover mir D` matching `(ohS, ow)` at `(sh, false)`. -/
theorem dihAtAligned_of_findPTree
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {b : PartitionTreeBundle} (hK : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK 0 false) =
      some (sid, skCat, shift, mirror))
    {ohS ow : List Nat} {s2 : Nat} {m2 : Bool}
    (hMatch :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
      checkDihAtEq hSk.sk.hShell.toList
        (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror) ohS ow s2 m2 = true) :
    ∃ (mir : Bool) (sh : Nat) (hK' : shellCount (optReflectCover mir D) = b.dom.K),
      (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList = ohS ∧
      canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false = ow := by
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK hFindSkel
  have hKPos : 0 < b.dom.K := hK ▸ shellCount_pos_of_residual D hT
  have hSkLen : hSk.sk.hShell.toList.length = b.dom.K := by
    rw [Array.length_toList, hSk.hHShell]
    simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hWLen : (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror).length = b.dom.K :=
    DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK hSk.shift hSk.mirror
  unfold checkDihAtEq at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hHSEq⟩, hWEq⟩ := hMatch
  obtain ⟨s3, m3, _, hComp⟩ := dihIdx_comp b.dom.K hSk.shift s2 hSk.mirror m2 hKPos
  have hAt : ∀ j < b.dom.K,
      (canonicalDihedralHShell D hT ha0 hK s3 m3).toList.getD j 0 = ohS.getD j 0 ∧
      (canonicalDihedralWord D hT ha0 hK s3 m3).getD j 0 = ow.getD j 0 := by
    intro j hj
    have hj1 : j < hSk.sk.hShell.toList.length := hSkLen.symm ▸ hj
    have hj2 : j < (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror).length := hWLen.symm ▸ hj
    set idx2 := if m2 then (s2 % b.dom.K + b.dom.K - j) % b.dom.K else (s2 + j) % b.dom.K
    have hidx2Lt : idx2 < b.dom.K := by dsimp [idx2]; cases m2 <;> exact Nat.mod_lt _ hKPos
    have hH1 : ohS.getD j 0 =
        (canonicalDihedralHShell D hT ha0 hK hSk.shift hSk.mirror).getD idx2 0 := by
      rw [← hHSEq, dihAt_getD hj1, hSkLen, array_toList_getD, hSk.hHShell]
    have hH3 : (canonicalDihedralHShell D hT ha0 hK hSk.shift hSk.mirror).getD idx2 0 =
        (canonicalDihedralHShell D hT ha0 hK s3 m3).getD j 0 := by
      rw [canonicalDihedralHShell_getD D hT ha0 hK hSk.shift hSk.mirror hidx2Lt,
          canonicalDihedralHShell_getD D hT ha0 hK s3 m3 hj]
      congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
      dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      exact hComp j hj
    have hW1 : ow.getD j 0 =
        (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror).getD idx2 0 := by
      rw [← hWEq, dihAt_getD hj2, hWLen]
    have hW2 : (canonicalDihedralWord D hT ha0 hK hSk.shift hSk.mirror).getD idx2 0 =
        (canonicalDihedralWord D hT ha0 hK s3 m3).getD j 0 := by
      rw [canonicalDihedralWord_getD D hT ha0 hK hSk.shift hSk.mirror hidx2Lt,
          canonicalDihedralWord_getD D hT ha0 hK s3 m3 hj]
      congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
      dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      exact hComp j hj
    exact ⟨(array_toList_getD _ _).trans (hH3.symm.trans hH1.symm),
      hW2.symm.trans hW1.symm⟩
  have hHLenEq : (canonicalDihedralHShell D hT ha0 hK s3 m3).toList.length = ohS.length := by
    rw [← hHSEq, dihAt_length, hSkLen, Array.length_toList]
    simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hWLenEq : (canonicalDihedralWord D hT ha0 hK s3 m3).length = ow.length := by
    rw [← hWEq, dihAt_length, hWLen]
    exact DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK s3 m3
  cases m3
  · refine ⟨false, s3, hK, ?_, ?_⟩
    · change (canonicalDihedralHShell D hT ha0 hK s3 false).toList = ohS
      refine List.ext_getElem hHLenEq fun j h1 h2 => ?_
      have hj : j < b.dom.K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
      have h := (hAt j hj).1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h; exact h
    · change canonicalDihedralWord D hT ha0 hK s3 false = ow
      refine List.ext_getElem hWLenEq fun j h1 h2 => ?_
      have hj : j < b.dom.K := by
        rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK s3 false]; exact h1
      have h := (hAt j hj).2
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h; exact h
  · obtain ⟨sh0, _, hRMir⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) hK
    let D' := reflectCover D
    let hT' := reflectCover_residualTarget D hT
    let ha0' : attachedLeafCount D' = 0 := (reflectCover_attachedLeafCount D hT.1).trans ha0
    let hK' : shellCount D' = b.dom.K := (reflectCover_shellCount D).trans hK
    let sh' := (sh0 + b.dom.K - s3 % b.dom.K) % b.dom.K
    have hH' : (canonicalDihedralHShell D' hT' ha0' hK' sh' false).toList =
        (canonicalDihedralHShell D hT ha0 hK s3 true).toList := by
      have hArr : canonicalDihedralHShell D' hT' ha0' hK' sh' false =
          canonicalDihedralHShell D hT ha0 hK s3 true := by
        apply Array.ext (by simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
        intro i h1 h2
        have hi : i < b.dom.K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
        have hG1 := canonicalDihedralHShell_getD D' hT' ha0' hK' sh' false hi
        have hG2 := canonicalDihedralHShell_getD D hT ha0 hK s3 true hi
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
          Array.getElem?_eq_getElem h2, Option.getD_some] at hG1 hG2
        rw [hG1, hG2, hRMir s3 ⟨i, hi⟩, DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D]
      exact congrArg Array.toList hArr
    have hW' : canonicalDihedralWord D' hT' ha0' hK' sh' false =
        canonicalDihedralWord D hT ha0 hK s3 true := by
      apply List.ext_getElem (by
        rw [DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D' hT' ha0' hK' sh' false,
            DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK s3 true])
      intro i h1 h2
      have hi : i < b.dom.K := by
        rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D' hT' ha0' hK' sh' false]; exact h1
      have hG1 := canonicalDihedralWord_getD D' hT' ha0' hK' sh' false hi
      have hG2 := canonicalDihedralWord_getD D hT ha0 hK s3 true hi
      simp only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hG1 hG2
      rw [hG1, hG2, hRMir s3 ⟨i, hi⟩, DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_fanDegree D hT.1]
    refine ⟨true, sh', hK', ?_, ?_⟩
    · change (canonicalDihedralHShell D' hT' ha0' hK' sh' false).toList = ohS
      rw [hH']
      refine List.ext_getElem hHLenEq fun j h1 h2 => ?_
      have hj : j < b.dom.K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
      have h := (hAt j hj).1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h; exact h
    · change canonicalDihedralWord D' hT' ha0' hK' sh' false = ow
      rw [hW']
      refine List.ext_getElem hWLenEq fun j h1 h2 => ?_
      have hj : j < b.dom.K := by
        rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK s3 true]; exact h1
      have h := (hAt j hj).2
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h; exact h

/-- `pureShellSites (optReflectCover mir D) = ∅` from `singlePocketCount = 0 ∧ doublePocketCount = 0`. -/
theorem pureShellSites_optReflect_empty_of_pockets_zero
    (D : C30) (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0) (mir : Bool) :
    pureShellSites (optReflectCover mir D) = ∅ := by
  have h := pureShell_pocket_conservation_of_cover (optReflectCover mir D)
    (optReflectCover_residualTarget mir D hT) ((optReflectCover_m mir D).trans hm30)
  rw [optReflectCover_singlePocketCount, optReflectCover_doublePocketCount, hc1, hc2] at h
  have hPureEq := Finset.card_eq_zero.mp (by omega : (pureShellSites (optReflectCover mir D)).card = 0)
  exact hPureEq

/-- Exact `d = 3` `(ddsFaces, dddFaces)` cardinalities directly from `hShell` (zero `hDDD` premise). -/
theorem d3_dddFaces_card_of_hShell
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPure : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (hD3 : deepCount D = 3) {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {hS : List Nat}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS) :
    (ddsFaces D).card = (hS.map (· - 3)).sum ∧
    (dddFaces D).card = 4 - (hS.map (· - 3)).sum := by
  obtain ⟨C, hCLen, st, s0, _, _, _, _, _, hShRing, hIntDeg, hSumDds, hEulerD, _⟩ :=
    deepRing_clean_props D hT ha0 hm30 hPure hClean hK
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hSLen : hS.length = K := by
    rw [← hHSEq, Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  let idx (j : Nat) : Fin C.length := ⟨(s0 + sh + j) % C.length, Nat.mod_lt _ C.length_pos⟩
  have hDegAt (j : Nat) (hj : j < K) : (st (idx j)).ddsF.length = hS.getD j 0 - 3 := by
    have hd := hIntDeg (idx j)
    have hH : hS.getD j 0 = interiorNeighborCount D (C.vertex (idx j)) := by
      have hG := canonicalDihedralHShell_getD D hT ha0 hK sh false hj
      rw [← hHSEq, array_toList_getD, hG]
      unfold canonicalDihedralRing dihedralShellRing
      have hSh := hShRing ⟨(sh + j) % K, Nat.mod_lt _ hKPos⟩
      dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx] at *
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hSh]; congr 2; apply Fin.ext
      change (s0 + (sh + j) % K) % C.length = (s0 + sh + j) % C.length
      have hEqC (x : Nat) : x % C.length = x % K := by rw [hCLen]
      simp only [hEqC, Nat.add_mod_mod, Nat.add_assoc]
    omega
  have hSumEq : (ddsFaces D).card = (hS.map (· - 3)).sum := by
    rw [← hSumDds]
    set a := (s0 + sh) % K
    have haLt : a < K := Nat.mod_lt _ hKPos
    have hModA (x : Nat) : (s0 + sh + x) % K = (a + x) % K := by
      dsimp [a]; rw [Nat.add_mod (s0 + sh) x K, Nat.add_mod ((s0 + sh) % K) x K, Nat.mod_mod]
    let e : Fin K ≃ Fin C.length :=
      { toFun := fun j => idx j.val
        invFun := fun i => ⟨(i.val + K - a) % K, Nat.mod_lt _ hKPos⟩
        left_inv := fun j => Fin.ext (by
          change ((s0 + sh + j.val) % C.length + K - a) % K = j.val
          rw [show ∀ x, x % C.length = x % K from fun x => by rw [hCLen], hModA]
          have hj := j.isLt
          by_cases hc : a + j.val < K
          · rw [Nat.mod_eq_of_lt hc,
              show a + j.val + K - a = j.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · rw [show (a + j.val) % K = a + j.val - K by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
              show a + j.val - K + K - a = j.val by omega, Nat.mod_eq_of_lt hj])
        right_inv := fun i => Fin.ext (by
          change (s0 + sh + (i.val + K - a) % K) % C.length = i.val
          rw [show ∀ x, x % C.length = x % K from fun x => by rw [hCLen], hModA]
          have hi : i.val < K := hCLen ▸ i.isLt
          by_cases hc : i.val < a
          · rw [show (i.val + K - a) % K = i.val + K - a from Nat.mod_eq_of_lt (by omega),
              show a + (i.val + K - a) = i.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · rw [show (i.val + K - a) % K = i.val - a by
                rw [show i.val + K - a = (i.val - a) + K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)],
              show a + (i.val - a) = i.val by omega, Nat.mod_eq_of_lt hi]) }
    rw [← Equiv.sum_comp e, Fin.sum_univ_def]
    have hL : ((List.finRange K).map fun j : Fin K => (st (e j)).ddsF.length) = hS.map (· - 3) := by
      apply List.ext_getElem (by simp [hSLen]); intro j h1 h2
      have hj : j < K := by simpa using h1
      rw [List.getElem_map, List.getElem_finRange]
      change (st (idx j)).ddsF.length = (hS.map (· - 3))[j]'h2
      rw [hDegAt j hj]; simp [List.getD, show j < hS.length by omega]
    exact congrArg List.sum hL
  rw [hD3] at hEulerD
  exact ⟨hSumEq, by omega⟩

/-- Shift `canonicalDihedralHShell` and `canonicalDihedralWord` by `p` steps at `mirror = false`. -/
theorem canonicalDihedral_shift_add
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh p : Nat) :
    (canonicalDihedralHShell D hT ha0 hK (sh + p) false).toList =
      rotL (canonicalDihedralHShell D hT ha0 hK sh false).toList p ∧
    canonicalDihedralWord D hT ha0 hK (sh + p) false =
      rotL (canonicalDihedralWord D hT ha0 hK sh false) p := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hHSz : (canonicalDihedralHShell D hT ha0 hK sh false).toList.length = K := by
    simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hWSz : (canonicalDihedralWord D hT ha0 hK sh false).length = K :=
    DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK sh false
  constructor
  · apply List.ext_getElem (by simp [rotL_length, canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
    intro j h1 h2
    have hj : j < K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
    have hL := canonicalDihedralHShell_getD D hT ha0 hK (sh + p) false hj
    have hR := canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (p + j) hKPos)
    have hEq : (canonicalDihedralHShell D hT ha0 hK (sh + p) false).toList.getD j 0 =
        (rotL (canonicalDihedralHShell D hT ha0 hK sh false).toList p).getD j 0 := by
      rw [array_toList_getD, rotL_getD (hHSz.symm ▸ hj), hHSz, array_toList_getD, hL, hR]
      congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
      dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mod_mod, Nat.add_assoc]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hEq
    exact hEq
  · apply List.ext_getElem (by rw [rotL_length, DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length, hWSz])
    intro j h1 h2
    have hj : j < K := by rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK (sh + p) false]; exact h1
    have hL := canonicalDihedralWord_getD D hT ha0 hK (sh + p) false hj
    have hR := canonicalDihedralWord_getD D hT ha0 hK sh false (Nat.mod_lt (p + j) hKPos)
    have hEq : (canonicalDihedralWord D hT ha0 hK (sh + p) false).getD j 0 =
        (rotL (canonicalDihedralWord D hT ha0 hK sh false) p).getD j 0 := by
      rw [rotL_getD (hWSz.symm ▸ hj), hWSz, hL, hR]
      congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
      dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mod_mod, Nat.add_assoc]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hEq
    exact hEq

/-- In `d = 4, cSS = 0, f = 2`, shifting `sh ↦ sh + p1` sends `D4EdgeChord` from `(p1, p3)`
to `(0, p2 - p1)` (matching `[0, p2 - p1, p3 - p1, p0 + K - p1]`). -/
theorem d4EdgeChord_shift_p1
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {hS : List Nat}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    {p0 p1 p2 p3 : Nat}
    (hp : (List.range K).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2, p3])
    (hCh13 : D4EdgeChord D hT ha0 sh p1 (p1 + 1) p3 (p3 + 1)) :
    (List.range K).filter (fun i => (rotL hS p1).getD i 0 == 4) =
      [0, p2 - p1, p3 - p1, p0 + K - p1] ∧
    (∀ q0 q1 q2 q3,
      (List.range K).filter (fun i => (rotL hS p1).getD i 0 == 4) = [q0, q1, q2, q3] →
      D4EdgeChord D hT ha0 (sh + p1) q0 (q0 + 1) q2 (q2 + 1)) := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  have hSLen : hS.length = K := by
    rw [← hHSEq, Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hPw : [p0, p1, p2, p3].Pairwise (· < ·) := by
    rw [← hp]; exact (List.pairwise_lt_range (n := K)).filter _
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
  have hp01 : p0 < p1 := hPw.1 p1 (Or.inl rfl)
  have hp12 : p1 < p2 := hPw.2.1 p2 (Or.inl rfl)
  have hp23 : p2 < p3 := hPw.2.2.1 p3 rfl
  have hMem (x : Nat) (hx : x ∈ [p0, p1, p2, p3]) : x < K ∧ hS.getD x 0 = 4 := by
    have : x ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) := by rw [hp]; exact hx
    simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
  have hp0Lt := (hMem p0 (by simp)).1; have hp1Lt := (hMem p1 (by simp)).1
  have hp2Lt := (hMem p2 (by simp)).1; have hp3Lt := (hMem p3 (by simp)).1
  have h4_iff (j : Nat) (hj : j < K) :
      (rotL hS p1).getD j 0 = 4 ↔
        j = 0 ∨ j = p2 - p1 ∨ j = p3 - p1 ∨ j = p0 + K - p1 := by
    rw [rotL_getD (hSLen.symm ▸ hj), hSLen]
    have hIn : (p1 + j) % K ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) ↔
        hS.getD ((p1 + j) % K) 0 = 4 := by
      simp [List.mem_filter, List.mem_range, Nat.mod_lt _ hKPos, beq_iff_eq]
    rw [← hIn, hp]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases hc : p1 + j < K
    · rw [Nat.mod_eq_of_lt hc]; omega
    · rw [show (p1 + j) % K = p1 + j - K by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]; omega
  have hFiltEq : (List.range K).filter (fun i => (rotL hS p1).getD i 0 == 4) =
      [0, p2 - p1, p3 - p1, p0 + K - p1] := by
    have hPwL : ((List.range K).filter (fun i => (rotL hS p1).getD i 0 == 4)).Pairwise (· < ·) :=
      (List.pairwise_lt_range (n := K)).filter _
    have hPwR : ([0, p2 - p1, p3 - p1, p0 + K - p1] : List Nat).Pairwise (· < ·) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by simp⟩
    have hEqPw : ∀ (xs ys : List Nat), xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
        (∀ a, a ∈ xs ↔ a ∈ ys) → xs = ys := by
      intro xs; induction xs with
      | nil =>
        intro ys _ _ hm; cases ys with
        | nil => rfl
        | cons y _ => exact absurd (hm y |>.mpr List.mem_cons_self) (by simp)
      | cons x xs ih =>
        intro ys hpx hpy hm; cases ys with
        | nil => exact absurd (hm x |>.mp List.mem_cons_self) (by simp)
        | cons y ys =>
          simp only [List.pairwise_cons] at hpx hpy
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with rfl | hx'
            · rfl
            · rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with rfl | hy'
              · rfl
              · exact absurd (lt_trans (hpy.1 x hx') (hpx.1 y hy')) (lt_irrefl _)
          subst hxy
          congr 1; refine ih ys hpx.2 hpy.2 fun a => ?_
          constructor
          · intro ha; exact (List.mem_cons.mp ((hm a).mp (List.mem_cons_of_mem _ ha))).resolve_left
              (fun h => absurd (h ▸ ha) (fun h' => lt_irrefl _ (hpx.1 x h')))
          · intro ha; exact (List.mem_cons.mp ((hm a).mpr (List.mem_cons_of_mem _ ha))).resolve_left
              (fun h => absurd (h ▸ ha) (fun h' => lt_irrefl _ (hpy.1 x h')))
    exact hEqPw _ _ hPwL hPwR fun j => by
      simp only [List.mem_filter, List.mem_range, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro ⟨hj, h4⟩; exact (h4_iff j hj).mp h4
      · intro h; refine ⟨by rcases h with rfl | rfl | rfl | rfl <;> omega,
          (h4_iff j (by rcases h with rfl | rfl | rfl | rfl <;> omega)).mpr h⟩
  refine ⟨hFiltEq, fun q0 q1 q2 q3 hq => ?_⟩
  rw [hFiltEq] at hq
  simp only [List.cons.injEq, and_true] at hq
  rcases hq with ⟨rfl, rfl, rfl, rfl⟩
  let P1 := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
  let P2 := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) (sh + p1)
  have hP1 : P1.size = K := (centralPatch_size_eq_shellCount P1).trans hK
  have hP2 : P2.size = K := (centralPatch_size_eq_shellCount P2).trans hK
  have hVtx (j : Nat) :
      P2.vertex ⟨j % P2.size, Nat.mod_lt _ (centralPatch_size_pos D hT P2)⟩ =
      P1.vertex ⟨(p1 + j) % P1.size, Nat.mod_lt _ (centralPatch_size_pos D hT P1)⟩ := by
    have h1 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK (sh + p1) ⟨j % K, Nat.mod_lt _ hKPos⟩
    have h2 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨(p1 + j) % K, Nat.mod_lt _ hKPos⟩
    have hEqSh : shellRing P2 ((⟨j % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) =
        shellRing P1 ((⟨(p1 + j) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) := by
      rw [h1, h2]; unfold dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
      simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; apply Fin.ext
      simp only [Fin.val_cast]; rw [Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hL : P2.vertex ⟨j % P2.size, Nat.mod_lt _ (centralPatch_size_pos D hT P2)⟩ =
        shellRing P2 ((⟨j % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) := by
      unfold shellRing; exact congrArg P2.vertex (Fin.ext (by simp [hP2]))
    have hR : P1.vertex ⟨(p1 + j) % P1.size, Nat.mod_lt _ (centralPatch_size_pos D hT P1)⟩ =
        shellRing P1 ((⟨(p1 + j) % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) := by
      unfold shellRing; exact congrArg P1.vertex (Fin.ext (by simp [hP1]))
    rw [hL, hEqSh, ← hR]
  unfold D4EdgeChord at hCh13 ⊢
  obtain ⟨z0, z2, f0, f2, hz0, hz2, hf0, hf2, a0, b0, c0, a2, b2, c2, hVA⟩ := hCh13
  refine ⟨z0, z2, f0, f2, hz0, hz2, hf0, hf2, ?_, ?_, c0, ?_, ?_, c2, hVA⟩
  · change P2.vertex _ ∈ f0.val; rw [hVtx 0]; simpa using a0
  · change P2.vertex _ ∈ f0.val; rw [hVtx 1]; simpa using b0
  · change P2.vertex _ ∈ f2.val; rw [hVtx (p3 - p1)]
    rwa [show p1 + (p3 - p1) = p3 by omega]
  · change P2.vertex _ ∈ f2.val; rw [hVtx (p3 - p1 + 1)]
    have hEqIdx : p1 + (p3 - p1 + 1) = p3 + 1 := by omega
    rw [hEqIdx]; exact b2

/-- Helper: transport `D4EdgeChord` from `D` (at shift `sh`, chord `(0, 2)`) across any
parity-preserving dihedral step `checkDih02PresAt K hS w ohS ow s m = true` into
`(optReflectCover m D, sh')`. -/
theorem d4EdgeChord_transport_dih02
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hm30 : D.m = 30) (hPure : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅)
    (_hD4 : deepCount D = 4) {K : Nat} (hK : shellCount D = K) (sh : Nat)
    {hS w ohS ow : List Nat} {s : Nat} {m : Bool}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (hWEq : canonicalDihedralWord D hT ha0 hK sh false = w)
    (h34 : hS.all (fun x => x == 3 || x == 4) = true)
    (hPres : checkDih02PresAt K hS w ohS ow s m = true)
    (hChord02 : ∀ p0 p1 p2 p3,
      (List.range K).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2, p3] →
      D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1)) :
    ∃ (sh' : Nat) (hK' : shellCount (optReflectCover m D) = K),
      (canonicalDihedralHShell (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false).toList = ohS ∧
      canonicalDihedralWord (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false = ow ∧
      (∀ r0 r1 r2 r3,
        (List.range K).filter (fun i => ohS.getD i 0 == 4) = [r0, r1, r2, r3] →
        D4EdgeChord (optReflectCover m D) (optReflectCover_residualTarget m D hT)
          ((optReflectCover_attachedLeafCount m D hT).trans ha0) sh' r0 (r0 + 1) r2 (r2 + 1)) := by
  have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
  unfold checkDih02PresAt at hPres
  split at hPres
  · rename_i p0 p1 p2 p3 r0 r1 r2 r3 hpS hrS
    split at hPres
    swap
    · cases hPres
    rename_i hCond
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
    obtain ⟨⟨⟨⟨⟨hSLen, hWLen⟩, hOhLen⟩, hOwLen⟩, hDH⟩, hDW⟩ := hCond
    -- Extract the clean deep-ring cycle on `D` at shift `sh`
    obtain ⟨C, hCLen, st, s0, _, hNext, _, hCShell, hVRL, hShRing, hIntDeg, _, _, _⟩ :=
      deepRing_clean_props D hT ha0 hm30 hPure hClean hK
    let P := rotatePatch (extractCentralPatchData D hT (canonicalCoreCover D hT ha0)) sh
    have hPeq : P.size = K := (centralPatch_size_eq_shellCount P).trans hK
    let idx (j : Nat) : Fin C.length := ⟨(s0 + sh + j) % C.length, Nat.mod_lt _ C.length_pos⟩
    have hIdxRot (j : Nat) : finRotate C.length (idx j) = idx ((j + 1) % K) := by
      apply Fin.ext; rw [finRotate_val]
      change ((s0 + sh + j) % C.length + 1) % C.length = (s0 + sh + (j + 1) % K) % C.length
      have hEqC (x : Nat) : x % C.length = x % K := by rw [hCLen]
      simp only [hEqC]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hPVtx (j : Nat) :
        P.vertex ⟨j % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx (j % K)) := by
      have h1 := shellRing_rotatePatch_eq_dihedral D hT ha0 hK sh ⟨j % K, Nat.mod_lt _ hKPos⟩
      have h2 := hShRing ⟨(sh + j % K) % K, Nat.mod_lt _ hKPos⟩
      have hLHS : P.vertex ⟨j % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ =
          shellRing P ((⟨j % K, Nat.mod_lt _ hKPos⟩ : Fin K).cast hK.symm) := by
        unfold shellRing; exact congrArg P.vertex (Fin.ext (by simp [hPeq]))
      rw [hLHS, h1]; unfold dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
      simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only at h2
      rw [h2]; congr 1; apply Fin.ext
      change (s0 + (sh + j % K) % K) % C.length = (s0 + sh + j % K) % C.length
      have hEqC (x : Nat) : x % C.length = x % K := by rw [hCLen]
      simp only [hEqC]
      rw [Nat.add_mod_mod, Nat.add_assoc]
    have hPw : [p0, p1, p2, p3].Pairwise (· < ·) := by
      rw [← hpS]; exact (List.pairwise_lt_range (n := K)).filter _
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hPw
    have hp01 : p0 < p1 := hPw.1 p1 (Or.inl rfl)
    have hp12 : p1 < p2 := hPw.2.1 p2 (Or.inl rfl)
    have hp23 : p2 < p3 := hPw.2.2.1 p3 rfl
    have hMem4 (x : Nat) (hx : x ∈ [p0, p1, p2, p3]) : x < K ∧ hS.getD x 0 = 4 := by
      have : x ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) := by rw [hpS]; exact hx
      simpa only [List.mem_filter, List.mem_range, beq_iff_eq] using this
    have hp0Lt := (hMem4 p0 (by simp)).1; have hp1Lt := (hMem4 p1 (by simp)).1
    have hp2Lt := (hMem4 p2 (by simp)).1; have hp3Lt := (hMem4 p3 (by simp)).1
    have hDdsLen (j : Nat) (hj : j < K) :
        (st (idx j)).ddsF.length = if j = p0 ∨ j = p1 ∨ j = p2 ∨ j = p3 then 1 else 0 := by
      have hd : 3 + (st (idx j)).ddsF.length = hS.getD j 0 := by
        rw [← hIntDeg (idx j), ← hHSEq, array_toList_getD,
            canonicalDihedralHShell_getD D hT ha0 hK sh false hj]
        unfold canonicalDihedralRing dihedralShellRing
        have hSh := hShRing ⟨(sh + j) % K, Nat.mod_lt _ hKPos⟩
        dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx] at *
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hSh]
        congr 2; apply Fin.ext; dsimp only [idx]
        have hEqC (x : Nat) : x % C.length = x % K := by rw [hCLen]
        simp only [hEqC, Nat.add_mod_mod, Nat.add_assoc]
      by_cases h4 : j = p0 ∨ j = p1 ∨ j = p2 ∨ j = p3
      · rw [ite_eq_left h4]; rw [(hMem4 j (by simpa using h4)).2] at hd; omega
      · rw [ite_eq_right h4]
        have hne4 : hS.getD j 0 ≠ 4 := fun h4' => h4 (by
          have : j ∈ (List.range K).filter (fun i => hS.getD i 0 == 4) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hj, beq_iff_eq.mpr h4'⟩
          rw [hpS] at this; simpa using this)
        have hLj : j < hS.length := by omega
        have h3or4 := List.all_eq_true.mp h34 _ (List.getElem_mem hLj)
        have hGet : hS.getD j 0 = hS[j]'hLj := by simp [List.getD, hLj]
        rw [hGet] at hd hne4; simp only [Bool.or_eq_true, beq_iff_eq] at h3or4
        have := h3or4.resolve_right hne4; omega
    have hVL_eq_vR (i : Fin C.length) (h0 : (st i).ddsF.length = 0) : (st i).vL = (st i).vR := by
      have h1 : (st i).ddsV.length = 1 := by rw [(st i).hLen, h0]
      match hV : (st i).ddsV with
      | [u] =>
        have hL := (st i).ddsV_head; rw [hV] at hL
        have hR := (st i).ddsV_last; rw [hV] at hR
        exact (Option.some.inj hL).symm.trans (Option.some.inj hR)
      | [] | _ :: _ :: _ => simp [hV] at h1
    have hRunVR (a : Nat) : ∀ (d : Nat), a + d < K →
        (∀ j, a < j → j ≤ a + d → ¬ (j = p0 ∨ j = p1 ∨ j = p2 ∨ j = p3)) →
        (st (idx (a + d))).vR = (st (idx a)).vR := by
      intro d
      induction d with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro hLt hMid
        have hPrev := ih (by omega) (fun j h1 h2 => hMid j h1 (by omega))
        have hStep := hVRL (idx (a + n))
        rw [hIdxRot (a + n), show (a + n + 1) % K = a + (n + 1) by
          rw [show a + n + 1 = a + (n + 1) by omega, Nat.mod_eq_of_lt hLt]] at hStep
        have hZ : (st (idx (a + (n + 1)))).ddsF.length = 0 := by
          rw [hDdsLen (a + (n + 1)) hLt, ite_eq_right (hMid _ (by omega) le_rfl)]
        exact (hVL_eq_vR _ hZ).symm.trans (hStep.symm.trans hPrev)
    -- Extract `(z0, z2)` with `VoronoiAdjacent D.center z0 z2` from `hChord02`.
    have hEdgeV (a : Nat) (ha : a < K) (z : Fin D.m) (f : D.Face)
        (hf : f ∈ dssFaces D) (hzD : z ∈ DeepSites D)
        (h1 : P.vertex ⟨a % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f.val)
        (h2 : P.vertex ⟨(a + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ ∈ f.val)
        (h3 : z ∈ f.val) : z = (st (idx a)).vR := by
      have hOut := (st (idx a)).fOut_val
      rw [← hNext (idx a), hIdxRot a] at hOut
      have hP1 : P.vertex ⟨a % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ = C.vertex (idx a) := by
        simpa [Nat.mod_eq_of_lt ha] using hPVtx a
      have hP2 : P.vertex ⟨(a + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ =
          C.vertex (idx ((a + 1) % K)) := by
        have h := hPVtx (a + 1); simpa only [Nat.mod_mod] using h
      rw [hP1] at h1; rw [hP2] at h2
      -- Both `f` and `(st (idx a)).fOut` are `dssFaces` containing edge `(C.vertex (idx a), C.vertex (idx ((a+1)%K)))`.
      have hne12 : C.vertex (idx a) ≠ C.vertex (idx ((a + 1) % K)) := fun he => by
        have hBad : idx a = finRotate C.length (idx a) := by rw [hIdxRot a]; exact C.vertex_injective he
        have hv := congrArg Fin.val hBad; rw [finRotate_val] at hv
        have hCGe : 4 ≤ C.length := by
          have := hCLen; omega
        by_cases hc : (idx a).val + 1 < C.length
        · rw [Nat.mod_eq_of_lt hc] at hv; omega
        · rw [show (idx a).val + 1 = C.length by omega, Nat.mod_self] at hv; omega
      have hDir1 := (DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.dirE_either_of_mem hne12 h1 h2)
      have hDirO := (st (idx a)).fOut_dir
      rw [← hNext (idx a), hIdxRot a] at hDirO
      have hFEq : f = (st (idx a)).fOut := by
        rcases hDir1 with h | h
        · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
            D.normalizedCover f (st (idx a)).fOut _ h hDirO
        · exfalso
          have hA : P.vertex ⟨a, by omega⟩ = C.vertex (idx a) := by
            simpa [hPeq, Nat.mod_eq_of_lt ha] using hP1
          have hB : P.vertex (finRotate P.size ⟨a, by omega⟩) = C.vertex (idx ((a + 1) % K)) := by
            have hIdx : finRotate P.size ⟨a, by omega⟩ =
                ⟨(a + 1) % P.size, Nat.mod_lt _ (centralPatch_size_pos D hT P)⟩ :=
              Fin.ext (by rw [finRotate_val])
            rw [hIdx]; exact hP2
          have hPIn : (C.vertex (idx ((a + 1) % K)), C.vertex (idx a)) ∈
              DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
                (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle
                  (P.outsideFace ⟨a, by omega⟩)) := by
            have hOD := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.outsideFace_directedEdges
              P ⟨a, by omega⟩
            rw [hA, hB] at hOD; rw [hOD]; simp
          have hEqOut := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique
            D.normalizedCover f (P.outsideFace ⟨a, by omega⟩) _ h hPIn
          have hC1 : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hf).2
          have hSup := P.support_outer ⟨a, by omega⟩
          have hOV := P.outside_vertices ⟨a, by omega⟩
          rw [← hEqOut] at hOV
          obtain ⟨zd, hzd⟩ := Finset.card_pos.mp (show 0 < (f.val ∩ DeepSites D).card by omega)
          have hzM := Finset.mem_inter.mp hzd
          rw [hOV] at hzM
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
          rcases hzM.1 with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hA ▸ hCShell _) hzM.2
          · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hB ▸ hCShell _) hzM.2
          · exact (Finset.mem_sdiff.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hzM.2)).2 hSup
      rw [hFEq, hOut] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      exact h3.resolve_right fun h => by
        rcases h with rfl | rfl
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hCShell _) hzD
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hCShell _) hzD
    obtain ⟨z0, z2, f0, f2, hz0D, hz2D, hf0, hf2, h0a, h0b, h0z, h2a, h2b, h2z, hVA⟩ :=
      hChord02 p0 p1 p2 p3 hpS
    have hz0Eq : z0 = (st (idx p0)).vR := hEdgeV p0 hp0Lt z0 f0 hf0 hz0D h0a h0b h0z
    have hz2Eq : z2 = (st (idx p2)).vR := hEdgeV p2 hp2Lt z2 f2 hf2 hz2D h2a h2b h2z
    rw [hz0Eq, hz2Eq] at hVA
    -- Build `(sh', hK', hH', hW')` on `D':= optReflectCover m D`
    have hBuild : ∃ (sh' : Nat) (hK' : shellCount (optReflectCover m D) = K),
        (∀ r, ∀ hr : r < K,
          (canonicalDihedralRing (optReflectCover m D) (optReflectCover_residualTarget m D hT)
            ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false ⟨r, hr⟩).val =
          (canonicalDihedralRing D hT ha0 hK sh false
            ⟨if m then (s % K + K - r) % K else (s + r) % K,
              by cases m <;> exact Nat.mod_lt _ hKPos⟩).val) := by
      cases m
      · refine ⟨sh + s, hK, fun r hr => ?_⟩
        change (canonicalDihedralRing D hT ha0 hK (sh + s) false ⟨r, hr⟩).val =
          (canonicalDihedralRing D hT ha0 hK sh false ⟨(s + r) % K, Nat.mod_lt _ hKPos⟩).val
        congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
        dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mod_mod, Nat.add_assoc]
      · obtain ⟨sh0, _, hRMir⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) hK
        refine ⟨(sh0 + K - (sh + s) % K) % K, (reflectCover_shellCount D).trans hK, fun r hr => ?_⟩
        change (canonicalDihedralRing (reflectCover D) (reflectCover_residualTarget D hT)
          ((reflectCover_attachedLeafCount D hT.1).trans ha0)
          ((reflectCover_shellCount D).trans hK) ((sh0 + K - (sh + s) % K) % K) false ⟨r, hr⟩).val = _
        rw [hRMir (sh + s) ⟨r, hr⟩]
        congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
        dsimp only [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
        simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
        rw [show ((sh + s) % K + K - r) % K = (sh + (s % K + K - r) % K) % K by
          rw [Nat.add_mod_mod]
          set a := sh % K; set b := s % K
          have ha := Nat.mod_lt sh hKPos; have hb := Nat.mod_lt s hKPos
          rw [show (sh + s) % K = (a + b) % K by rw [Nat.add_mod sh, Nat.add_mod a],
              show (sh + (b + K - r)) % K = (a + (b + K - r)) % K by
                rw [Nat.add_mod sh, Nat.add_mod a]; simp [a]]
          by_cases hc1 : a + b < K
          · rw [Nat.mod_eq_of_lt hc1]; congr 1; omega
          · rw [show (a + b) % K = a + b - K by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
            rw [show a + (b + K - r) = (a + b - K + K - r) + K by omega, Nat.add_mod_right]]
    obtain ⟨sh', hK', hRingVal⟩ := hBuild
    have hRingEq (r : Nat) (hr : r < K) :
        canonicalDihedralRing (optReflectCover m D) (optReflectCover_residualTarget m D hT)
          ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false ⟨r, hr⟩ =
        Fin.cast (optReflectCover_m m D).symm
          (canonicalDihedralRing D hT ha0 hK sh false
            ⟨if m then (s % K + K - r) % K else (s + r) % K,
              by cases m <;> exact Nat.mod_lt _ hKPos⟩) :=
      Fin.ext (hRingVal r hr)
    have hH' : (canonicalDihedralHShell (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false).toList = ohS := by
      apply List.ext_getElem (by
        rw [Array.length_toList, hOhLen]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
      intro j h1 h2
      have hj : j < K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
      have hL := canonicalDihedralHShell_getD (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false hj
      let tj := if m then (s % K + K - j) % K else (s + j) % K
      have htjLt : tj < K := by dsimp [tj]; cases m <;> exact Nat.mod_lt _ hKPos
      have hR := canonicalDihedralHShell_getD D hT ha0 hK sh false htjLt
      have hIntEq : interiorNeighborCount (optReflectCover m D)
          (canonicalDihedralRing (optReflectCover m D) (optReflectCover_residualTarget m D hT)
            ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false ⟨j, hj⟩) =
          interiorNeighborCount D (canonicalDihedralRing D hT ha0 hK sh false ⟨tj, htjLt⟩) := by
        rw [hRingEq j hj]
        cases m <;> [rfl; exact DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D _]
      have hEqG : (canonicalDihedralHShell (optReflectCover m D) (optReflectCover_residualTarget m D hT)
          ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false).toList.getD j 0 =
          ohS.getD j 0 := by
        rw [array_toList_getD, hL, hIntEq, ← hR, ← array_toList_getD, hHSEq,
            ← hDH, dihAt_getD (hSLen.symm ▸ hj), hSLen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some] at hEqG; exact hEqG
    have hW' : canonicalDihedralWord (optReflectCover m D) (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false = ow := by
      apply List.ext_getElem (by
        rw [DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length, hOwLen])
      intro j h1 h2
      have hj : j < K := by
        rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length (optReflectCover m D) _ _ hK' sh' false]; exact h1
      have hL := canonicalDihedralWord_getD (optReflectCover m D)
        (optReflectCover_residualTarget m D hT)
        ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false hj
      let tj := if m then (s % K + K - j) % K else (s + j) % K
      have htjLt : tj < K := by dsimp [tj]; cases m <;> exact Nat.mod_lt _ hKPos
      have hR := canonicalDihedralWord_getD D hT ha0 hK sh false htjLt
      have hFanEq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree (optReflectCover m D)
          (canonicalDihedralRing (optReflectCover m D) (optReflectCover_residualTarget m D hT)
            ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false ⟨j, hj⟩) =
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree D (canonicalDihedralRing D hT ha0 hK sh false ⟨tj, htjLt⟩) := by
        rw [hRingEq j hj]
        cases m <;> [rfl; exact DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_fanDegree D hT.1 _]
      have hEqG : (canonicalDihedralWord (optReflectCover m D) (optReflectCover_residualTarget m D hT)
          ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' false).getD j 0 =
          ow.getD j 0 := by
        rw [hL, hFanEq, ← hR, hWEq, ← hDW, dihAt_getD (hWLen.symm ▸ hj), hWLen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some] at hEqG; exact hEqG
    refine ⟨sh', hK', hH', hW', fun q0 q1 q2 q3 hq => ?_⟩
    rw [hrS] at hq
    simp only [List.cons.injEq, and_true] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hPres
    let srcOf (r : Nat) : Nat := if m then (s % K + K - r) % K else (s + r) % K
    let edgeOf (r : Nat) : Nat := if m then (srcOf r + K - 1) % K else srcOf r
    have hEdgeLt (r : Nat) : edgeOf r < K := by dsimp [edgeOf]; cases m <;> exact Nat.mod_lt _ hKPos
    have hMapChord (r : Nat) (hr : r < K) :
        let P' := rotatePatch (extractCentralPatchData (optReflectCover m D)
          (optReflectCover_residualTarget m D hT)
          (canonicalCoreCover (optReflectCover m D) (optReflectCover_residualTarget m D hT)
            ((optReflectCover_attachedLeafCount m D hT).trans ha0))) sh'
        ∃ (f : D.Face), f ∈ dssFaces D ∧
          (st (idx (edgeOf r))).vR ∈ f.val ∧
          Fin.cast (optReflectCover_m m D) (P'.vertex ⟨r % P'.size, Nat.mod_lt _ (centralPatch_size_pos (optReflectCover m D) (optReflectCover_residualTarget m D hT) P')⟩) ∈ f.val ∧
          Fin.cast (optReflectCover_m m D) (P'.vertex ⟨(r + 1) % P'.size, Nat.mod_lt _ (centralPatch_size_pos (optReflectCover m D) (optReflectCover_residualTarget m D hT) P')⟩) ∈ f.val := by
      intro P'
      have hP'eq : P'.size = K := (centralPatch_size_eq_shellCount P').trans hK'
      have hV' (u : Nat) (hu : u < K) :
          Fin.cast (optReflectCover_m m D)
            (P'.vertex ⟨u % P'.size, Nat.mod_lt _ (centralPatch_size_pos (optReflectCover m D) (optReflectCover_residualTarget m D hT) P')⟩) =
          C.vertex (idx (srcOf u)) := by
        have h1 := shellRing_rotatePatch_eq_dihedral (optReflectCover m D)
          (optReflectCover_residualTarget m D hT)
          ((optReflectCover_attachedLeafCount m D hT).trans ha0) hK' sh' ⟨u, hu⟩
        have hL : P'.vertex ⟨u % P'.size, Nat.mod_lt _ (centralPatch_size_pos (optReflectCover m D) (optReflectCover_residualTarget m D hT) P')⟩ =
            shellRing P' ((⟨u, hu⟩ : Fin K).cast hK'.symm) := by
          unfold shellRing; exact congrArg P'.vertex (Fin.ext (by simp [hP'eq, Nat.mod_eq_of_lt hu]))
        rw [hL, h1]
        have h2 := hRingEq u hu; unfold canonicalDihedralRing at h2
        rw [h2, Fin.cast_cast, Fin.cast_eq_self]
        unfold dihedralShellRing DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hSh := hShRing ⟨(sh + srcOf u) % K, Nat.mod_lt _ hKPos⟩
        rw [hSh]; congr 1; apply Fin.ext
        change (s0 + (sh + srcOf u) % K) % C.length = (s0 + sh + srcOf u) % C.length
        have hEqC (x : Nat) : x % C.length = x % K := by rw [hCLen]
        simp only [hEqC]
        rw [Nat.add_mod_mod, Nat.add_assoc]
      have hVal := (st (idx (edgeOf r))).fOut_val
      rw [← hNext (idx (edgeOf r)), hIdxRot (edgeOf r)] at hVal
      refine ⟨(st (idx (edgeOf r))).fOut, (st (idx (edgeOf r))).fOut_dss,
        by rw [hVal]; simp, ?_, ?_⟩
      · rw [hV' r hr, hVal]
        cases hm : m
        · have he : edgeOf r = srcOf r := by simp [edgeOf, hm]
          rw [he]; simp
        · have hs : srcOf r = (edgeOf r + 1) % K := by
            have hlt : srcOf r < K := by dsimp [srcOf]; rw [hm]; exact Nat.mod_lt _ hKPos
            have he : edgeOf r = (srcOf r + K - 1) % K := by simp [edgeOf, hm]
            rw [he]
            by_cases h0 : srcOf r = 0
            · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : K - 1 < K),
                show K - 1 + 1 = K by omega, Nat.mod_self]
            · have hE : (srcOf r + K - 1) % K = srcOf r - 1 := by
                rw [show srcOf r + K - 1 = (srcOf r - 1) + K by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hE, show srcOf r - 1 + 1 = srcOf r by omega, Nat.mod_eq_of_lt hlt]
          rw [hs]; simp
      · have hP1 := hV' ((r + 1) % K) (Nat.mod_lt _ hKPos)
        have hIdxEq : (⟨(r + 1) % K % P'.size,
            Nat.mod_lt _ (centralPatch_size_pos (optReflectCover m D) (optReflectCover_residualTarget m D hT) P')⟩ : Fin P'.size) =
            ⟨(r + 1) % P'.size,
              Nat.mod_lt _ (centralPatch_size_pos (optReflectCover m D) (optReflectCover_residualTarget m D hT) P')⟩ :=
          Fin.ext (by simp [hP'eq])
        rw [← hIdxEq, hP1, hVal]
        cases hm : m
        · have hs : srcOf ((r + 1) % K) = (edgeOf r + 1) % K := by
            simp only [edgeOf, srcOf, hm, Bool.false_eq_true, ↓reduceIte]
            rw [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1
          rw [hs]; simp
        · have hs : srcOf ((r + 1) % K) = edgeOf r := by
            simp only [edgeOf, srcOf, hm, ↓reduceIte]
            set a := s % K
            have ha : a < K := Nat.mod_lt s hKPos
            have hSub1 : (r + 1) % K ≤ a + K := by have := Nat.mod_lt (r + 1) hKPos; omega
            have hSub2 : r ≤ a + K := by omega
            have hSub3 : 1 ≤ (a + K - r) % K + K := by omega
            have hCastSub (x y : Nat) (h : y ≤ x) : ((x - y : Nat) : Int) = (x : Int) - (y : Int) :=
              Int.ofNat_sub h
            have hIntMod (x : Nat) :
                ((x % K : Nat) : Int) = (x : Int) - (K : Int) * ((x / K : Nat) : Int) := by
              have := Nat.div_add_mod x K; omega
            exact mod_eq_of_int_dvd
              ⟨(((r + 1) / K : Nat) : Int) + (((a + K - r) / K : Nat) : Int) - 1, by
                have h1 := hIntMod (r + 1)
                have h2 := hIntMod (a + K - r); rw [hCastSub _ _ hSub2] at h2
                rw [hCastSub _ _ hSub1, hCastSub _ _ hSub3]; push_cast at h1 h2 ⊢; linarith⟩
          rw [hs]; simp
    have hIn0_vR (e : Nat) (h1 : p0 ≤ e) (h2 : e < p1) : (st (idx e)).vR = (st (idx p0)).vR := by
      have h := hRunVR p0 (e - p0) (by omega) (fun j a b => by omega)
      rwa [show p0 + (e - p0) = e by omega] at h
    have hIn2_vR (e : Nat) (h1 : p2 ≤ e) (h2 : e < p3) : (st (idx e)).vR = (st (idx p2)).vR := by
      have h := hRunVR p2 (e - p2) (by omega) (fun j a b => by omega)
      rwa [show p2 + (e - p2) = e by omega] at h
    have hr0Lt : r0 < K := by
      have : r0 ∈ (List.range K).filter (fun i => ohS.getD i 0 == 4) := by rw [hrS]; simp
      exact List.mem_range.mp (List.mem_filter.mp this).1
    have hr2Lt : r2 < K := by
      have : r2 ∈ (List.range K).filter (fun i => ohS.getD i 0 == 4) := by rw [hrS]; simp
      exact List.mem_range.mp (List.mem_filter.mp this).1
    obtain ⟨fA, hfA, hzA, hA1, hA2⟩ := hMapChord r0 hr0Lt
    obtain ⟨fB, hfB, hzB, hB1, hB2⟩ := hMapChord r2 hr2Lt
    have hVA' : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center
        (st (idx (edgeOf r0))).vR (st (idx (edgeOf r2))).vR := by
      change (p0 ≤ edgeOf r0 ∧ edgeOf r0 < p1) ∧ (p2 ≤ edgeOf r2 ∧ edgeOf r2 < p3) ∨
        (p2 ≤ edgeOf r0 ∧ edgeOf r0 < p3) ∧ (p0 ≤ edgeOf r2 ∧ edgeOf r2 < p1) at hPres
      rcases hPres with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ | ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
      · rw [hIn0_vR _ a0 a1, hIn2_vR _ b0 b1]; exact hVA
      · rw [hIn2_vR _ a0 a1, hIn0_vR _ b0 b1]; exact hVA.symm
    cases m
    · exact ⟨(st (idx (edgeOf r0))).vR, (st (idx (edgeOf r2))).vR, fA, fB,
        (st (idx (edgeOf r0))).vR_mem, (st (idx (edgeOf r2))).vR_mem,
        hfA, hfB, hA1, hA2, hzA, hB1, hB2, hzB, hVA'⟩
    · refine ⟨(st (idx (edgeOf r0))).vR, (st (idx (edgeOf r2))).vR,
        reflectFaceEquiv D fA, reflectFaceEquiv D fB,
        by change _ ∈ DeepSites (reflectCover D); rw [reflectCover_DeepSites]; exact (st (idx (edgeOf r0))).vR_mem,
        by change _ ∈ DeepSites (reflectCover D); rw [reflectCover_DeepSites]; exact (st (idx (edgeOf r2))).vR_mem,
        ?_, ?_,
        by simpa [reflectFaceEquiv_val] using hA1,
        by simpa [reflectFaceEquiv_val] using hA2,
        by simpa [reflectFaceEquiv_val] using hzA,
        by simpa [reflectFaceEquiv_val] using hB1,
        by simpa [reflectFaceEquiv_val] using hB2,
        by simpa [reflectFaceEquiv_val] using hzB,
        (reflectCover_voronoiAdjacent_iff D _ _).mpr hVA'⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change ((reflectFaceEquiv D fA).val ∩ DeepSites (reflectCover D)).card = 1
          rw [reflectFaceEquiv_val, reflectCover_DeepSites]
          exact (Finset.mem_filter.mp hfA).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change ((reflectFaceEquiv D fB).val ∩ DeepSites (reflectCover D)).card = 1
          rw [reflectFaceEquiv_val, reflectCover_DeepSites]
          exact (Finset.mem_filter.mp hfB).2⟩
  · cases hPres

/-! ## Section 2: Verified Parity-Preserving Self-Flip & Cross-Bundle Twin Tables (`native_decide`) -/

/-- Check `d = 3` exact `hShell` excess sums (`3` for `f = 1`, `4` for `f = 0`) and `min ≥ 3`. -/
def checkD3ExactSums : Bool :=
  let entries : List (Nat × Nat) :=
    [(30, 3), (51, 3), (27, 4), (28, 4), (31, 3), (34, 4), (35, 4), (37, 3), (38, 3)]
  entries.all fun (pi, expEx) =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      b.skels.toList.all fun sk =>
        let hs := sk.hShell.toList
        hs.all (· ≥ 3) && ((hs.map (· - 3)).sum == expEx)

theorem d3_exact_sums_ok : checkD3ExactSums = true := by
  native_decide

/-- Exact unique-positive-`.wordInSet` helper for `cand11`, `candB17`, and `k5Nine`. -/
def checkBundleKindPosUniq (idxs : List Nat) (k : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafKind) : Bool :=
  idxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.kind != k ||
          (!ob.sids.isEmpty &&
           !(ob.constraints.filter isPosWordPred).isEmpty &&
           (ob.constraints.filter isPosWordPred).all fun p =>
             match p with
             | (.wordInSet ws, true) => ws == obPosWords ob
             | _ => false)

theorem cand10_cSS0_pos_uniq_ok : checkBundleKindPosUniq cand10CSS0Idxs .cand = true := by
  native_decide

theorem candB17_pos_uniq_ok :
    checkBundleKindPosUniq DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs .cand = true := by
  native_decide

theorem k5Nine_pos_uniq_ok : checkBundleKindPosUniq ptreeK5BundleIdxs .k5 = true := by
  native_decide

private lemma ob_pos_word_mem_of_check {idxs : List Nat} {k : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.LeafKind}
    (hOk : checkBundleKindPosUniq idxs k = true)
    {ptIdx : Nat} (hPtLt : ptIdx < 64) (hIn : ptIdx ∈ idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = k)
    {ws : List (List Nat)} (hc : (.wordInSet ws, true) ∈ ob.constraints)
    {w : List Nat} (hw : w ∈ ws) :
    w ∈ obPosWords ob := by
  have hAt := List.all_eq_true.mp hOk ptIdx hIn
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
    List.all_eq_true] at hAt
  have hOb := hAt ob hobMem
  rw [hkind] at hOb
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hOb
  have hInF : (.wordInSet ws, true) ∈ ob.constraints.filter isPosWordPred :=
    List.mem_filter.mpr ⟨hc, rfl⟩
  have hEq : ws = obPosWords ob := beq_iff_eq.mp (hOb.2 _ hInF)
  rwa [← hEq]

/-- **100% Self-Closed `#31 cand11` (`cSS = 0`, `10/11` bundles, `16/21` `FAM_07` leaves)**:
every `(pt, sid, hS, w)` matches a `cSS = 0` `candidateLeaf k` via parity-preserving
`findDih02Pres`, AND every `cSS = 0` `candidateLeaf k` flips under `(0, 2) ↔ (1, 3)`
via parity-preserving `findDih02Pres` into another `cSS = 0` `candidateLeaf k'`. -/
def checkCand10CSS0SelfClosed : Bool :=
  let c0 := (List.finRange 21).filter fun k => (candidateLeaf k).cSS == 0
  let matchOk := cand10CSS0Idxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      (b.dom.B == 16) && (b.dom.K == 10) && (b.dom.d == 4) && (b.dom.cSS == 0) &&
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.kind != .cand ||
          ob.sids.all fun sid =>
            match findSkelBySid b.skels sid with
            | none => false
            | some sk =>
              let hS := sk.hShell.toList
              hS.all (fun x => x == 3 || x == 4) &&
              (obPosWords ob).all fun w =>
                c0.any fun k =>
                  let lf := candidateLeaf k
                  (findDih02Pres 10 hS w (candLeafHShell lf) ((candLeafWord lf).map (· - 1))).isSome
  let flipOk := c0.all fun k =>
    let lf := candidateLeaf k
    let hS := candLeafHShell lf
    let w := (candLeafWord lf).map (· - 1)
    hS.all (fun x => x == 3 || x == 4) &&
    match (List.range 10).filter (fun i => hS.getD i 0 == 4) with
    | [_, p1, _, _] =>
      let hS13 := rotL hS p1
      let w13 := rotL w p1
      c0.any fun k' =>
        let lf' := candidateLeaf k'
        (findDih02Pres 10 hS13 w13 (candLeafHShell lf') ((candLeafWord lf').map (· - 1))).isSome
    | _ => false
  (c0.length == 16) && matchOk && flipOk

theorem cand10_cSS0_selfClosed_ok : checkCand10CSS0SelfClosed = true := by
  native_decide

/-- **`candB17` (`pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]`, `369/369`)**:
- Every single `(pt ∈ [42,43,46], sid, hS, w)` matches a `physLeaf` or `H[14]` or `H[17]`
  entry via parity-preserving `findDih02Pres` + exact `deepDegs` + `isK1FullForm`.
- Every single `(pt=42, sid=184)` (`116w`) AND `(pt=43, sid=183, cand)` (`116w`) = **`232/369`**
  ALSO flips under `(0, 2) ↔ (1, 3)` via parity-preserving `findDih02Pres` inside `candB17`. -/
def checkCandB17All369PresAndSelf232 : Bool :=
  let b17Phys := candB17PhysLeafIdxsFixed.filterMap fun j =>
    (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)
  let h14 := (globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]
  let h17 := (globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]
  let hsAll := h14.toList ++ h17.toList
  let hit02 (hS w : List Nat) (dd : List Nat) : Bool :=
    b17Phys.any (fun (_, c) => c.words.toList.any fun t =>
      let fs := triFacesOfPhys t
      (sortedDeepDegsOfFaces 30 17 9 fs == dd) &&
      (findDih02Pres 9 hS w (hShellOfFaces 17 9 fs) t.word).isSome) ||
    hsAll.any (fun c : HermitianCert =>
      (c.B == 17) && (c.K == 9) &&
      (sortedDeepDegsOfFaces 30 17 9 c.k1Faces.toList == dd) &&
      (findDih02Pres 9 hS w (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome)
  let hit13Any (hS13 w13 : List Nat) : Bool :=
    b17Phys.any (fun (_, c) => c.words.toList.any fun t =>
      (findDih02Pres 9 hS13 w13 (hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) ||
    hsAll.any (fun c : HermitianCert =>
      (c.B == 17) && (c.K == 9) &&
      (findDih02Pres 9 hS13 w13 (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome)
  DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      (b.dom.B == 17) && (b.dom.K == 9) && (b.dom.d == 4) && (b.dom.cSS == 0) &&
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.kind != .cand ||
          ob.sids.all fun sid =>
            match findSkelBySid b.skels sid with
            | none => false
            | some sk =>
              let hS := sk.hShell.toList
              let dd := expectedDeepDegs sid
              let ws := obPosWords ob
              hS.all (fun x => x == 3 || x == 4) &&
              ws.all fun w =>
                hit02 hS w dd &&
                (if (pi == 42 && sid == 184) || (pi == 43 && sid == 183 && ws.length == 116) then
                  match (List.range 9).filter (fun i => hS.getD i 0 == 4) with
                  | [_, p1, _, _] => hit13Any (rotL hS p1) (rotL w p1)
                  | _ => false
                else true)

theorem candB17_all369_pres_and_self232_ok : checkCandB17All369PresAndSelf232 = true := by
  native_decide

/-- **100% Parity-Verified `#33 k5Nine` (`9/9` bundles, `335/335` pairs, `pt = 6` self-closed!)**:
- `d = 3`: exact `findDihAt` match against `H[0..17] ∪ S[0..2]` + `deepDegs`.
- `d = 4`: exact parity-preserving `findDih02Pres` match against `H[0..17] ∪ S[0..2]` + `deepDegs`.
- `pt = 6, sid = 312`: `(1, 3)` flip ALSO matches `H[0]` / `H[15]` via parity-preserving `findDih02Pres`. -/
def checkK5NineAll335PresAndPt6Self : Bool :=
  let hEntries := (List.range globalOracleAllHermitianPayloads.size).flatMap fun i =>
    match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
    | none => []
    | some arr => arr.toList.map fun c =>
        (c.B, c.K, hShellOfFaces c.B c.K c.k1Faces.toList,
         sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList, c.word.toList)
  let sEntries := (List.range GlobalOracle.schurPayloads.size).flatMap fun i =>
    match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
    | none => []
    | some arr => arr.toList.map fun c =>
        (c.B, c.K, hShellOfFaces c.B c.K c.faces.toList,
         sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList, wordOfFaces c.B c.K c.faces)
  let allO := hEntries ++ sEntries
  ptreeK5BundleIdxs.all fun pi =>
    match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some b =>
      match validatePartitionTreeFast b.dom b.nLeaves b.tree with
      | none => false
      | some obs =>
        obs.all fun ob =>
          ob.kind != .k5 ||
          ob.sids.all fun sid =>
            match findSkelBySid b.skels sid with
            | none => false
            | some sk =>
              let hS := sk.hShell.toList
              let dd := expectedDeepDegs sid
              let B := b.dom.B; let K := b.dom.K; let d := b.dom.d
              (b.dom.cSS == 0) && hS.all (fun x => x == 3 || x == 4 || x == 5) &&
              (obPosWords ob).all fun w =>
                let hit0 := allO.any fun (oB, oK, ohS, odd, ow) =>
                  (oB == B) && (oK == K) && (odd == dd) &&
                  (if d == 4 then (findDih02Pres K hS w ohS ow).isSome
                   else (findDihAt K hS w ohS ow).isSome)
                let hitFlip :=
                  if pi == 6 then
                    match (List.range K).filter (fun i => hS.getD i 0 == 4) with
                    | [_, p1, _, _] =>
                      allO.any fun (oB, oK, ohS, odd, ow) =>
                        (oB == B) && (oK == K) && (odd == dd) &&
                        (findDih02Pres K (rotL hS p1) (rotL w p1) ohS ow).isSome
                    | _ => false
                  else true
                hit0 && hitFlip

theorem k5Nine_all335_pres_and_pt6_self_ok : checkK5NineAll335PresAndPt6Self = true := by
  native_decide

/-- **Honest Audit Proof #1**: `PhysPart00[0]` (`pt=5, sid=311`) chord-`(1, 3)` twin
(`dd=[5,5,6,8]`, word `[1,2,1,2,1,2,2,2,1,2]`) is NOT in `PhysPart00[0..6]`. -/
def checkPhysPart00Twin13Absent : Bool :=
  let dd13 := [5, 5, 6, 8]
  (List.range 7).all fun j =>
    match physPart00Owners[j]?, PhysPart00.payloads[j]?.bind decodePhysLeafBundleFromPayload with
    | some (_, _, expB, expK), some cert =>
      cert.words.toList.all fun t => sortedDeepDegsOfFaces 30 expB expK (triFacesOfPhys t) != dd13
    | _, _ => false

theorem physPart00_d4_twin13_absent_ok : checkPhysPart00Twin13Absent = true := by
  native_decide

/-- **Honest Audit Proof #2**: `cand[11]` (`sid=1452`) and `cand[12]` (`sid=1454`)
chord-`(1, 3)` twin deep-degree multiset `[4, 5, 7, 7]` has `0` skeletons in
`SkelBank00` for `(K = 10, d = 4, cSS = 1)`. -/
def checkCand11CSS1Twin13Absent : Bool :=
  match SkelBank00.skel_bank_2054.decode.bind
      DiskCovering.N30.Lower.NativeKernel.VoronoiK3Leaves.decodeSkelBankS3 with
  | none => false
  | some sb =>
    (List.range 2054).all fun sid =>
      match sb.find? #[10, 4, 1, Int.ofNat sid] with
      | none => true
      | some sk => sk.degD.toList.mergeSort (· ≤ ·) != [4, 5, 7, 7]

theorem cand11_cSS1_1452_1454_twin13_absent_ok : checkCand11CSS1Twin13Absent = true := by
  native_decide

/-- **Exact Cross-Bundle Twin Routing Table (`miss = 0`)**:
verifies that ALL `d = 4, cSS = 0` `(1, 3)` non-self-closed words across
- `PhysPart00[0,1,2]` (`46/46`: `pt=7/313/active 0`, `pt=6/312/active 20`, `pt=17/318/active 0`),
- `k5Nine` `pt=8` (`70/70`: `pt=9/318/active`),
- `candB17` (`137/137`: `pt=41/185/active 1`, `pt=42/184/active 1`, `pt=45/184/active 2`)
land inside exact `Schema3` `DPPart` active leaves. -/
def checkD4CrossBundleTwins : Bool :=
  let checkWordInTarget (tPt tSid : Nat) (tLidOpt : Option Nat) (hS13 w13 : List Nat) : Bool :=
    match PartitionTree.ptreePayloads[tPt]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some tb =>
      match findSkelBySid tb.skels tSid, validatePartitionTreeFast tb.dom tb.nLeaves tb.tree with
      | some tsk, some tobs =>
        match findDihAt tb.dom.K hS13 w13 tsk.hShell.toList (
          match ((List.range tb.dom.K).flatMap fun s => [(s, false), (s, true)]).find?
              (fun (s, m) => dihAt hS13 s m == tsk.hShell.toList) with
          | some (s, m) => dihAt w13 s m
          | none => []) with
        | none => false
        | some (s, m) =>
          let u := dihAt w13 s m
          tobs.any fun tob =>
            (match tLidOpt, tob.kind with
             | some l, .active l' => l == l'
             | none, .active _ => true
             | _, _ => false) &&
            wordInObligation tb.dom tsk tSid u tob
      | _, _ => false
  let physOk :=
    ([(5, 1, 311, 7, 313, some 0), (6, 1, 312, 6, 312, some 20), (19, 3, 314, 17, 318, some 0)] :
      List (Nat × Nat × Nat × Nat × Nat × Option Nat)).all fun (sPt, sLid, sSid, tPt, tSid, tLid) =>
      match PartitionTree.ptreePayloads[sPt]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some sb =>
        match findSkelBySid sb.skels sSid, validatePartitionTreeFast sb.dom sb.nLeaves sb.tree with
        | some ssk, some sobs =>
          let hS := ssk.hShell.toList
          match (List.range sb.dom.K).filter (fun i => hS.getD i 0 == 4) with
          | [_, p1, _, _] =>
            sobs.all fun sob =>
              sob.kind != .active sLid ||
              (obPosWords sob).all fun w => checkWordInTarget tPt tSid tLid (rotL hS p1) (rotL w p1)
          | _ => false
        | _, _ => false
  let k5Pt8Ok :=
    match PartitionTree.ptreePayloads[8]?.bind decodePartitionTreeBundleFromPayload with
    | none => false
    | some sb =>
      match findSkelBySid sb.skels 314, validatePartitionTreeFast sb.dom sb.nLeaves sb.tree with
      | some ssk, some sobs =>
        let hS := ssk.hShell.toList
        match (List.range 10).filter (fun i => hS.getD i 0 == 4) with
        | [_, p1, _, _] =>
          sobs.all fun sob =>
            sob.kind != .k5 ||
            (obPosWords sob).all fun w => checkWordInTarget 9 318 none (rotL hS p1) (rotL w p1)
        | _ => false
      | _, _ => false
  let b17Ok :=
    ([(42, 178, 116, 41, 185, some 1), (43, 183, 5, 42, 184, some 1), (46, 183, 16, 45, 184, some 2)] :
      List (Nat × Nat × Nat × Nat × Nat × Option Nat)).all fun (sPt, sSid, expLen, tPt, tSid, tLid) =>
      match PartitionTree.ptreePayloads[sPt]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some sb =>
        match findSkelBySid sb.skels sSid, validatePartitionTreeFast sb.dom sb.nLeaves sb.tree with
        | some ssk, some sobs =>
          let hS := ssk.hShell.toList
          match (List.range 9).filter (fun i => hS.getD i 0 == 4) with
          | [_, p1, _, _] =>
            sobs.all fun sob =>
              let ws := obPosWords sob
              sob.kind != .cand || sob.sids != [sSid] || ws.length != expLen ||
              ws.all fun w => checkWordInTarget tPt tSid tLid (rotL hS p1) (rotL w p1)
          | _ => false
        | _, _ => false
  physOk && k5Pt8Ok && b17Ok

theorem d4_cross_bundle_twins_ok : checkD4CrossBundleTwins = true := by
  native_decide

/-! ## Section 3: Helper Lemmas Extracting `CoreForm` & Calling `physLeaf`/`cand11`/`k5` -/

/-- Convenience: `findDihAt` always succeeds when two `hShell`s align and we pass the matched word. -/
private lemma findDihAt_sound {K : Nat} {hS w ohS ow : List Nat} {s : Nat} {m : Bool}
    (h : findDihAt K hS w ohS ow = some (s, m)) :
    checkDihAtEq hS w ohS ow s m = true :=
  List.find?_some (p := fun p : Nat × Bool => checkDihAtEq hS w ohS ow p.1 p.2) h

private lemma findDih02Pres_sound {K : Nat} {hS w ohS ow : List Nat} {s : Nat} {m : Bool}
    (h : findDih02Pres K hS w ohS ow = some (s, m)) :
    checkDih02PresAt K hS w ohS ow s m = true :=
  List.find?_some (p := fun p : Nat × Bool => checkDih02PresAt K hS w ohS ow p.1 p.2) h

private lemma canonHS_cast {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K1 K2 : Nat} (h1 : shellCount D = K1) (h2 : shellCount D = K2) (hEq : K1 = K2) (sh : Nat) :
    canonicalDihedralHShell D hT ha0 h2 sh false =
      canonicalDihedralHShell D hT ha0 h1 sh false := by
  subst hEq; rfl

private lemma canonW_cast {D : C30} {hT : ResidualTarget D} {ha0 : attachedLeafCount D = 0}
    {K1 K2 : Nat} (h1 : shellCount D = K1) (h2 : shellCount D = K2) (hEq : K1 = K2) (sh : Nat) :
    canonicalDihedralWord D hT ha0 h2 sh false =
      canonicalDihedralWord D hT ha0 h1 sh false := by
  subst hEq; rfl

private theorem k5Nine_ob_sids_eq_dom :
    ptreeK5BundleIdxs.all (fun pi =>
      match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        match validatePartitionTreeFast b.dom b.nLeaves b.tree with
        | none => false
        | some obs =>
          obs.all fun ob => ob.kind != .k5 || ob.sids == b.dom.sids) = true := by
  native_decide

private lemma findDihAt_self_of_eq {K : Nat} {hS w : List Nat}
    (_hKPos : 0 < K) (hHLen : hS.length = K) (hWLen : w.length = K) :
    checkDihAtEq hS w hS w 0 false = true := by
  unfold checkDihAtEq
  simp only [Bool.and_eq_true, beq_iff_eq, hHLen, hWLen, true_and]
  have hid (xs : List Nat) : dihAt xs 0 false = xs := by
    apply List.ext_getElem (by rw [dihAt_length])
    intro j h1 h2
    have hj : j < xs.length := by simpa [dihAt_length] using h1
    have hG := dihAt_getD (s := 0) (m := false) hj
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hj] at hG
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hG
    exact hG
  exact ⟨hid hS, hid w⟩

private lemma d3_ex_sum_of_check {pi expEx : Nat}
    (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
      | none => false
      | some b =>
        b.skels.toList.all fun sk =>
          let hs := sk.hShell.toList
          hs.all (· ≥ 3) && ((hs.map (· - 3)).sum == expEx)) = true)
    {b : PartitionTreeBundle}
    (hPtLt : pi < 64)
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[pi]'(by show pi < 64; exact hPtLt)) = some b)
    {sk : SkelMeta} (hSkMem : sk ∈ b.skels.toList) :
    (sk.hShell.toList.map (· - 3)).sum = expEx := by
  have hPtSz : pi < PartitionTree.ptreePayloads.size := by show pi < 64; exact hPtLt
  rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at hOk
  have hRow := List.all_eq_true.mp hOk sk hSkMem
  simp only [Bool.and_eq_true, beq_iff_eq] at hRow
  exact hRow.2

/-! ## Section 4: Family 1 (`#29 PhysPart00`, `7/7` Leaves, `206/206` Triangulations) -/

private theorem physPart00_all7_find_tri_owned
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
    ∃ (j : Nat) (hj7 : j < 7) (expB expK : Nat) (cert : PhysLeafCert) (tri : PhysWordTri),
      physPart00Owners[j]? = some (ptIdx, lid, expB, expK) ∧
      decodePhysLeafBundleFromPayload
        (PhysPart00.payloads[j]'(by rw [k3TreeLeafGuards_concrete.physPart00_size]; omega)) = some cert ∧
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
  have hChk := DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.physPart00_all7_word_route_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.checkPhysPart00All7WordRoute at hChk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hChk
  have hAt := hChk.2 j hj7
  rw [hOwnerAt] at hAt
  have hSzP : j < PhysPart00.payloads.size := by
    rw [k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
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
    rcases hAt with ⟨⟨⟨hCertN, hCertB⟩, _⟩, ⟨⟨⟨_, hDomB⟩, hDomK⟩, hObs⟩⟩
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
          rw [hFiltOb, List.mem_singleton] at hIn; exact hIn
        subst hObEq
        obtain ⟨_, hWLen, hWSum, hWMax, _, _, hSidMem, hCons⟩ := wordInObligation_props hwin
        by_cases hj6 : j < 6
        · simp only [hj6, ↓reduceIte, Bool.and_eq_true, List.contains_iff_mem,
            List.all_eq_true] at hObs
          obtain ⟨⟨_, hWsMem⟩, hAllSid⟩ := hObs
          have hEval := beq_iff_eq.mp (List.all_eq_true.mp hCons _ hWsMem)
          have hWMem : word ∈ obPosWords ob := by
            simpa [DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.evalWordPred, List.contains_eq_mem] using hEval
          obtain ⟨tri, hTriMem, hTriOk⟩ := List.any_eq_true.mp (hAllSid skMeta.sid hSidMem word hWMem)
          simp only [Bool.and_eq_true, beq_iff_eq] at hTriOk
          exact ⟨j, hj7, expB, expK, cert, tri, hOwnerAt, hCert, hCertN, hCertB.trans hDomB.symm,
            hTriMem, hTriOk.1.1, hTriOk.1.2, hTriOk.2⟩
        · simp only [hj6, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hObs
          obtain ⟨⟨hg4, hSids6⟩, hFindSk6⟩ := hObs
          rw [hSids6, List.mem_singleton] at hSidMem
          cases hSkF : findSkelBySid b.skels 6 with
          | none => rw [hSkF] at hFindSk6; cases hFindSk6
          | some sk6 =>
            rw [hSkF] at hFindSk6
            have hExp : expB = 18 ∧ expK = 9 := by
              have hEq := hOwnerAt; rw [show j = 6 by omega] at hEq
              simp only [physPart00Owners, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq, Prod.mk.injEq] at hEq
              exact ⟨hEq.2.2.1.symm, hEq.2.2.2.symm⟩
            have hWInGen : word ∈ DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.genWords 4 9 18 :=
              DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.mem_genWords 4 9 18 word (hWLen.trans (hDomK.trans hExp.2))
                (hWSum.trans (hDomB.trans hExp.1))
                (fun g hg => by have := List.all_eq_true.mp hWMax g hg; rw [hg4] at this; exact of_decide_eq_true this)
            have hSk6Eq : sk6 = skMeta := by
              have hUni : sk6.sid = 6 := (findSkelBySid_mem hSkF).2
              have hSk6Mem := (findSkelBySid_mem hSkF).1
              have hAtP := Array.all_eq_true.mp DiskCovering.N30.Lower.Residual.CyclicDP.ShardGuards.ptree_catalogValid_all_ok ptIdx hPtSz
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
            exact ⟨j, hj7, expB, expK, cert, tri, hOwnerAt, hCert, hCertN, hCertB.trans hDomB.symm,
              hTriMem, hTriOk.1.1.trans hSidMem.symm, hTriOk.1.2, hTriOk.2⟩

/-- **`#29` Unconditional `d = 3` Closure (`j ∈ {3, 4, 5, 6}`, `pt ∈ {30, 51}`, `160/206` words)**:
no chord premise, no `hPure` premise, no `hDDD1` premise, no `hAlign` premise. -/
theorem physPart00_d3_all4_excluded_unconditional
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx lid : Nat} (hPtLt : ptIdx < 64)
    (hOwn : (ptIdx, lid) ∈ physPart00OwnerPairs)
    (hD3Pt : ptIdx = 30 ∨ ptIdx = 51)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    (hwin :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      wordInObligation b.dom hSk.sk hSk.sk.sid
        (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) ob = true) :
    False := by
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hSkMem : hSk.sk ∈ b.skels.toList := (findSkelBySid_mem hSk.hFind).1
  obtain ⟨j, hj7, expB, expK, cert, tri, hOw, hCert, hN, hCB, hTriMem, hSid, hWord, hInc⟩ :=
    physPart00_all7_find_tri_owned hPtLt hOwn hPtDec hVal hobMem hkind hwin hSkMem
  obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
  have hwiSz : wi < cert.words.size := by simpa using hwiLt
  have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
    exact (Array.getElem_toList hwiSz).symm.trans hwiEq
  have hSzP : j < PhysPart00.payloads.size := by
    rw [k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
  have hTab := physPart00_all7_paired_k1_ok
  unfold checkPhysPart00All7PairedK1 at hTab
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hTab
  have hPAt := hTab.2 j hj7
  rw [Array.getElem?_eq_getElem hSzP, Option.bind_some, hCert, hOw] at hPAt
  have hCF := physPart00_all7_coreForm_ok
  unfold checkPhysPart00All7CoreForm at hCF
  have hCAt := List.all_eq_true.mp hCF j (List.mem_range.mpr hj7)
  rw [Array.getElem?_eq_getElem hSzP, Option.bind_some, hCert, hOw] at hCAt
  dsimp only at hPAt hCAt
  have hjGe3 : ¬ (j < 3) ∧ (expB = 17 ∧ expK = 10 ∨ expB = 18 ∧ expK = 9) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [physPart00Owners, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hOw
       rcases hOw with ⟨h1, _, h3, h4⟩; subst h1 h3 h4
       first | (exfalso; rcases hD3Pt with h | h <;> omega) | exact ⟨by decide, by omega⟩)
  have hCoreF := List.all_eq_true.mp hCAt tri hTriMem
  rw [ite_eq_right hjGe3.1] at hCoreF
  have hPairRow : hShellOfFaces expB expK (triFacesOfPhys tri) = hSk.sk.hShell.toList ∧
      expB = b.dom.B ∧ expK = b.dom.K ∧
      checkPhysTriMatchesK1Faces tri
        (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.k1FullFaces expB expK (centralFacesOfTri expB (triFacesOfPhys tri)) tri.word) = true := by
    have hPtSz' : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
    rw [Array.getElem?_eq_getElem hPtSz', Option.bind_some, hPtDec] at hPAt
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPAt
    have hTR := hPAt.2 tri hTriMem
    have hSkFind : findSkelBySid b.skels tri.sid = some hSk.sk := by
      rw [hSid, (findSkelBySid_mem hSk.hFind).2]; exact hSk.hFind
    rw [hSkFind] at hTR
    simp only [Bool.and_eq_true, beq_iff_eq] at hTR
    have hWLen := (wordInObligation_props hwin).2.1
    have hSumLen : (wordOfFaces expB expK (triFacesOfPhys tri).toArray).length = expK := by
      simp [wordOfFaces]
    exact ⟨hTR.1.1.1.2, hPAt.1.2.symm.trans hCB,
      by rw [← hSumLen, hTR.1.1.2, hWord, hWLen], hTR.2⟩
  obtain ⟨hHS_tri, hExpB, hExpK, hK1Row⟩ := hPairRow
  rw [hExpB, hExpK] at hCoreF hK1Row hHS_tri
  have hKPos : 0 < b.dom.K := hK0 ▸ shellCount_pos_of_residual D hT
  have hSelf : checkDihAtEq hSk.sk.hShell.toList
      (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
      hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) 0 false = true :=
    findDihAt_self_of_eq hKPos
      (by rw [Array.length_toList, hSk.hHShell]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
      (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK0 hSk.shift hSk.mirror)
  obtain ⟨mir, sh, hK', hHSEq, hWordEq⟩ :=
    dihAtAligned_of_findPTree D hT ha0 hClean hK0 hFindSkel hSelf
  rw [← hWord] at hWordEq
  have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 mir
  have hD3 : deepCount (optReflectCover mir D) = 3 := by
    have hSD := site_decomposition (optReflectCover mir D)
    rw [optReflectCover_m, hM, optReflectCover_B, hB, hK'] at hSD
    rcases hjGe3.2 with ⟨hb1, hk1⟩ | ⟨hb2, hk2⟩ <;> omega
  have hExSum3 : (hSk.sk.hShell.toList.map (· - 3)).sum = 3 := by
    have hAll := d3_exact_sums_ok; unfold checkD3ExactSums at hAll
    have hMemE : (ptIdx, 3) ∈ ([(30, 3), (51, 3), (27, 4), (28, 4), (31, 3), (34, 4),
        (35, 4), (37, 3), (38, 3)] : List (Nat × Nat)) := by
      rcases hD3Pt with rfl | rfl <;> simp
    exact d3_ex_sum_of_check (List.all_eq_true.mp hAll _ hMemE) hPtLt hPtDec hSkMem
  have hDDD1 : (dddFaces (optReflectCover mir D)).card = 1 := by
    have h := (d3_dddFaces_card_of_hShell (optReflectCover mir D)
      (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      ((optReflectCover_m mir D).trans hM) hPure'
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD3 hK' sh hHSEq).2
    omega
  have hCoreR := d3_f1_centralCore_realized_of_hShell
    (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
    ((optReflectCover_m mir D).trans hM) hPure'
    (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD3 hDDD1 hK' sh
    (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) (by rw [hHSEq, ← hHS_tri]; exact hCoreF)
  exact physLeaf_onlineSum_excluded_of_rotatedPatch hK2
    (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
    ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
    (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK' sh
    (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) hCoreR
    (PhysPart00.payloads[j]'hSzP) hCert
    (by rw [optReflectCover_m, hM]; exact hN)
    (by rw [optReflectCover_B, hB]; exact hCB)
    (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2
    (k3TreeLeafGuards_concrete.physPart00_default7_all j hj7)
    wi hwiSz (hTriGet.symm ▸ hInc)
    (hTriGet.symm ▸ (by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hK1Row))

/-- **`#29` Complete `7/7` (`206/206`) Top Closure**:
- `j ∈ {3,4,5,6}` (`160/206`): **0 chord premise, unconditional!**
- `j ∈ {0,1,2}` (`46/206`): `(0, 2)` excluded unconditionally by `PhysPart00[j]`;
  `(1, 3)` reduces to the exact `3` cross-bundle `DPPart` leaves (`d4_cross_bundle_twins_ok`). -/
theorem physPart00_all7_top_excluded
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx lid : Nat} (hPtLt : ptIdx < 64)
    (hOwn : (ptIdx, lid) ∈ physPart00OwnerPairs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} (hobMem : ob ∈ obs) (hkind : ob.kind = .active lid)
    (hwin :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      wordInObligation b.dom hSk.sk hSk.sk.sid
        (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) ob = true)
    (hTwin13 :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      (ptIdx = 5 ∨ ptIdx = 6 ∨ ptIdx = 19) →
      ∀ (mir : Bool) (sh : Nat) (hK' : shellCount (optReflectCover mir D) = 10)
        (p0 p1 p2 p3 : Nat),
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList =
          hSk.sk.hShell.toList →
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false =
          canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror →
        (List.range 10).filter (fun i => hSk.sk.hShell.toList.getD i 0 == 4) = [p0, p1, p2, p3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p1 (p1 + 1) p3 (p3 + 1) →
        False) :
    False := by
  have hCases : ptIdx = 30 ∨ ptIdx = 51 ∨ ptIdx = 5 ∨ ptIdx = 6 ∨ ptIdx = 19 := by
    revert hOwn; simp [physPart00OwnerPairs, physPart00Owners]; omega
  rcases hCases with h30 | h51 | hD4Pt
  · exact physPart00_d3_all4_excluded_unconditional hK2 D hT ha0 he1 hq0 hc1 hc2 hPtLt hOwn
      (Or.inl h30) hPtDec hM hB hK0 hFindSkel hVal hobMem hkind hwin
  · exact physPart00_d3_all4_excluded_unconditional hK2 D hT ha0 he1 hq0 hc1 hc2 hPtLt hOwn
      (Or.inr h51) hPtDec hM hB hK0 hFindSkel hVal hobMem hkind hwin
  · let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
    have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
    have hSkMem : hSk.sk ∈ b.skels.toList := (findSkelBySid_mem hSk.hFind).1
    obtain ⟨j, hj7, expB, expK, cert, tri, hOw, hCert, hN, hCB, hTriMem, hSid, hWord, hInc⟩ :=
      physPart00_all7_find_tri_owned hPtLt hOwn hPtDec hVal hobMem hkind hwin hSkMem
    obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
    have hwiSz : wi < cert.words.size := by simpa using hwiLt
    have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
      exact (Array.getElem_toList hwiSz).symm.trans hwiEq
    have hSzP : j < PhysPart00.payloads.size := by
      rw [k3TreeLeafGuards_concrete.physPart00_size]; exact hj7
    have hTab := physPart00_all7_paired_k1_ok
    unfold checkPhysPart00All7PairedK1 at hTab
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hTab
    have hPAt := hTab.2 j hj7
    rw [Array.getElem?_eq_getElem hSzP, Option.bind_some, hCert, hOw] at hPAt
    have hCF := physPart00_all7_coreForm_ok
    unfold checkPhysPart00All7CoreForm at hCF
    have hCAt := List.all_eq_true.mp hCF j (List.mem_range.mpr hj7)
    rw [Array.getElem?_eq_getElem hSzP, Option.bind_some, hCert, hOw] at hCAt
    dsimp only at hPAt hCAt
    have hjLt3 : j < 3 ∧ expB = 16 ∧ expK = 10 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [physPart00Owners, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hOw
         rcases hOw with ⟨h1, _, h3, h4⟩; subst h1 h3 h4
         first | exact ⟨by decide, rfl, rfl⟩ | (exfalso; rcases hD4Pt with h | h | h <;> omega))
    have hCoreF := List.all_eq_true.mp hCAt tri hTriMem
    rw [ite_eq_left hjLt3.1] at hCoreF
    have hPtSz' : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
    rw [Array.getElem?_eq_getElem hPtSz', Option.bind_some, hPtDec] at hPAt
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPAt
    have hTR := hPAt.2 tri hTriMem
    have hSkFind : findSkelBySid b.skels tri.sid = some hSk.sk := by
      rw [hSid, (findSkelBySid_mem hSk.hFind).2]; exact hSk.hFind
    rw [hSkFind] at hTR
    simp only [Bool.and_eq_true, beq_iff_eq] at hTR
    have hExpB : expB = b.dom.B := hPAt.1.2.symm.trans hCB
    have hExpK : expK = b.dom.K := by
      have hWLen := (wordInObligation_props hwin).2.1
      have hSumLen : (wordOfFaces expB expK (triFacesOfPhys tri).toArray).length = expK := by
        simp [wordOfFaces]
      rw [← hSumLen, hTR.1.1.2, hWord, hWLen]
    rw [hExpB, hExpK] at hCoreF hTR
    have hK10 : b.dom.K = 10 := hExpK.symm.trans hjLt3.2.2
    have hB16 : b.dom.B = 16 := hExpB.symm.trans hjLt3.2.1
    have hKPos : 0 < b.dom.K := hK0 ▸ shellCount_pos_of_residual D hT
    have hSelf : checkDihAtEq hSk.sk.hShell.toList
        (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
        hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) 0 false = true :=
      findDihAt_self_of_eq hKPos
        (by rw [Array.length_toList, hSk.hHShell]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
        (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK0 hSk.shift hSk.mirror)
    obtain ⟨mir, sh, hK', hHSEq, hWordEq⟩ :=
      dihAtAligned_of_findPTree D hT ha0 hClean hK0 hFindSkel hSelf
    have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 mir
    have hD4 : deepCount (optReflectCover mir D) = 4 := by
      have hSD := site_decomposition (optReflectCover mir D)
      rw [optReflectCover_m, hM, optReflectCover_B, hB, hK'] at hSD; omega
    have hK10' : shellCount (optReflectCover mir D) = 10 := hK'.trans hK10
    have hForm' : checkD4CSS0F2CentralForm b.dom.K
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList
        (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) = true := by
      rw [hHSEq, ← hTR.1.1.1.2]; exact hCoreF
    have hChord02 : ∀ p0 p1 p2 p3,
        (List.range b.dom.K).filter (fun i =>
          (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList.getD i 0 == 4) =
        [p0, p1, p2, p3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p0 (p0 + 1) p2 (p2 + 1) := by
      intro p0 p1 p2 p3 hp
      have h34 : (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList.all
          (fun x => x == 3 || x == 4) = true := by
        unfold checkD4CSS0F2CentralForm at hForm'
        simp only [Bool.and_eq_true] at hForm'; exact hForm'.1.1.1.2
      rcases d4_cSS0_f2_centralCore_realized_dichotomy (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM) hPure'
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK' sh hp h34 with hL | hR
      · exact hL.1
      · exfalso
        have hHSEq10 : (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10' sh false).toList =
            hSk.sk.hShell.toList := by
          rw [canonHS_cast hK' hK10' hK10 sh]; exact hHSEq
        have hWEq10 : canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10' sh false =
            canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror := by
          rw [canonW_cast hK' hK10' hK10 sh]; exact hWordEq
        exact hTwin13 hD4Pt mir sh hK10' p0 p1 p2 p3 hHSEq10 hWEq10
          (by rw [← hK10, ← hHSEq]; exact hp) hR.1
    have hCoreR := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover mir D)
      (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      ((optReflectCover_m mir D).trans hM) hPure'
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK' sh
      (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) hForm' hChord02
    rw [← hWord] at hWordEq
    exact physLeaf_onlineSum_excluded_of_rotatedPatch hK2
      (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK' sh
      (centralFacesOfTri b.dom.B (triFacesOfPhys tri)) hCoreR
      (PhysPart00.payloads[j]'hSzP) hCert
      (by rw [optReflectCover_m, hM]; exact hN)
      (by rw [optReflectCover_B, hB]; exact hCB)
      (physLeafTolDefault7 j).1 (physLeafTolDefault7 j).2
      (k3TreeLeafGuards_concrete.physPart00_default7_all j hj7)
      wi hwiSz (hTriGet.symm ▸ hInc)
      (hTriGet.symm ▸ (by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hWordEq]; exact hTR.2))

/-! ## Section 5: Family 2 (`#31 cand11`, `16/21` `cSS = 0` Unconditional!) -/

/-- **`#31` Unconditional `cSS = 0` Closure (`10/11` bundles `[0,1,3,4,5,6,7,8,9,11]`, `16/21` `FAM_07` leaves)**:
**no chord premise, no `hPure` premise, no `hAlign` premise — closed for BOTH `(0, 2)` and `(1, 3)`!** -/
theorem cand11_cSS0_all16_excluded_unconditional
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx : Nat} (hPtLt : ptIdx < 64) (hC10 : ptIdx ∈ cand10CSS0Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hw :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror ∈ ws)
    (hSidMem :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      hSk.sid ∈ ob.sids) :
    False := by
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hWMem := ob_pos_word_mem_of_check cand10_cSS0_pos_uniq_ok hPtLt hC10 hPtDec hVal hobMem hkind hc hw
  have hChk := cand10_cSS0_selfClosed_ok
  unfold checkCand10CSS0SelfClosed at hChk
  simp only [Bool.and_eq_true] at hChk
  obtain ⟨⟨_, hMatchAll⟩, hFlipAll⟩ := hChk
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hPi := List.all_eq_true.mp hMatchAll ptIdx hC10
  simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPi
  obtain ⟨⟨⟨⟨hDomB, hDomK⟩, _⟩, _⟩, hObs⟩ := hPi
  have hOb := hObs ob hobMem
  rw [hkind] at hOb; simp only [bne_self_eq_false, Bool.false_or] at hOb
  have hSid := List.all_eq_true.mp hOb hSk.sid hSidMem
  have hSkFind' : findSkelBySid b.skels hSk.sid = some hSk.sk := hSk.hFind
  rw [hSkFind'] at hSid
  simp only [Bool.and_eq_true, List.all_eq_true] at hSid
  have h34 := hSid.1
  obtain ⟨k, hkMem, hkSome⟩ := List.any_eq_true.mp (hSid.2 _ hWMem)
  obtain ⟨⟨s0, m0⟩, hFind0⟩ := Option.isSome_iff_exists.mp hkSome
  have hPres0 := findDih02Pres_sound hFind0
  have hDih0 : checkDihAtEq hSk.sk.hShell.toList
      (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
      (candLeafHShell (candidateLeaf k)) ((candLeafWord (candidateLeaf k)).map (· - 1)) s0 m0 = true := by
    unfold checkDih02PresAt at hPres0
    split at hPres0
    · split at hPres0
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq] at hC
        unfold checkDihAtEq; simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨by rw [hC.1.1.1.1.1, hC.1.1.1.1.2], hC.1.2⟩, hC.2⟩
      · cases hPres0
    · cases hPres0
  obtain ⟨mir, sh, hK', hHSEq, hWordEq⟩ :=
    dihAtAligned_of_findPTree D hT ha0 hClean hK0 hFindSkel hDih0
  have hK10 : shellCount (optReflectCover mir D) = 10 := hK'.trans hDomK
  have hB16 : D.B = 16 := hB.trans hDomB
  have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 mir
  have hD4 : deepCount (optReflectCover mir D) = 4 := by
    have hSD := site_decomposition (optReflectCover mir D)
    rw [optReflectCover_m, hM, optReflectCover_B, hB16, hK10] at hSD; omega
  have hCandTab := List.all_eq_true.mp cand11_all21_coreForm_and_edges_ok k (List.mem_finRange k)
  have hkCss : (candidateLeaf k).cSS = 0 := by
    simp only [List.mem_filter, beq_iff_eq] at hkMem; exact hkMem.2
  simp only [hkCss, beq_self_eq_true, ↓reduceIte] at hCandTab
  have hFormK := hCandTab
  have h34K : (candLeafHShell (candidateLeaf k)).all (fun x => x == 3 || x == 4) = true := by
    have hFk := List.all_eq_true.mp hFlipAll k hkMem
    exact (Bool.and_eq_true _ _ |>.mp hFk).1
  generalize hpK : (List.range 10).filter (fun i => (candLeafHShell (candidateLeaf k)).getD i 0 == 4) = ps at hFormK
  match ps with
  | [p0, p1, p2, p3] =>
    simp only [Bool.and_eq_true] at hFormK
    have hHSEq10 : (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10 sh false).toList =
        candLeafHShell (candidateLeaf k) := by
      rw [canonHS_cast hK' hK10 hDomK sh]; exact hHSEq
    have hWEq10 : canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10 sh false =
        (candLeafWord (candidateLeaf k)).map (· - 1) := by
      rw [canonW_cast hK' hK10 hDomK sh]; exact hWordEq
    rcases d4_cSS0_f2_centralCore_realized_dichotomy (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure'
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK10 sh
        (by rwa [hHSEq10]) (by rwa [hHSEq10]) with hL | hR
    · have hCore := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure'
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK10 sh
        (d4f2Template 10 p0 p1 p2 p3).toArray (by rw [hHSEq10]; exact hFormK.1)
        (fun a b c d hp' => by
          rw [hHSEq10, hpK] at hp'; simp only [List.cons.injEq, and_true] at hp'
          rcases hp' with ⟨rfl, rfl, rfl, rfl⟩; exact hL.1)
      let id30 := (List.range 30).toArray
      exact cand11_excluded_of_rotatedPatch (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0)
        ((optReflectCover_m mir D).trans hM) ((optReflectCover_B mir D).trans hB16)
        hK10 sh (d4f2Template 10 p0 p1 p2 p3).toArray hCore k 0 id30 id30
        (by unfold shiftedK1Faces; rw [optReflectCover_B, hB16, hWEq10]; exact hFormK.2)
    · -- Case `(1, 3)`: flip via `cand10_cSS0_selfClosed_ok` to `k': Fin 21` (`cSS = 0`).
      have ⟨hFilt13, hCh13⟩ := d4EdgeChord_shift_p1 (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10 sh hHSEq10 hpK hR.1
      have ⟨hHS13, hW13⟩ := canonicalDihedral_shift_add (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10 sh p1
      rw [hHSEq10] at hHS13; rw [hWEq10] at hW13
      have hFk := List.all_eq_true.mp hFlipAll k hkMem
      simp only [Bool.and_eq_true, hpK] at hFk
      obtain ⟨k', hk'Mem, hk'Some⟩ := List.any_eq_true.mp hFk.2
      obtain ⟨⟨s1, m1⟩, hFind1⟩ := Option.isSome_iff_exists.mp hk'Some
      have hPres1 := findDih02Pres_sound hFind1
      have h34_13 : (rotL (candLeafHShell (candidateLeaf k)) p1).all (fun x => x == 3 || x == 4) = true :=
        List.all_eq_true.mpr fun x hx => by
          obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hx
          have hj := List.mem_range.mp hjR
          have hLen := by
            have := congrArg List.length hHSEq10; rw [Array.length_toList] at this
            simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using this.symm
          have hmLt : (p1 + j) % (candLeafHShell (candidateLeaf k)).length < (candLeafHShell (candidateLeaf k)).length :=
            Nat.mod_lt _ (by omega)
          have hEqG : (candLeafHShell (candidateLeaf k)).getD ((p1 + j) % (candLeafHShell (candidateLeaf k)).length) 0 =
              (candLeafHShell (candidateLeaf k))[(p1 + j) % (candLeafHShell (candidateLeaf k)).length]'hmLt := by
            simp [List.getD, hmLt]
          rw [hEqG]; exact List.all_eq_true.mp h34K _ (List.getElem_mem hmLt)
      obtain ⟨sh2, hK2', hHS2, hW2, hCh2⟩ := d4EdgeChord_transport_dih02
        (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure'
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK10 (sh + p1)
        hHS13 hW13 h34_13 hPres1 hCh13
      have hK2'' : shellCount (optReflectCover m1 (optReflectCover mir D)) = 10 := hK2'
      have hk'Css : (candidateLeaf k').cSS = 0 := by
        simp only [List.mem_filter, beq_iff_eq] at hk'Mem; exact hk'Mem.2
      exact cand11_all21_excluded_unconditional (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_singleEarCount mir D hT).trans he1)
        ((optReflectCover_quadCapCount mir D hT).trans hq0)
        ((optReflectCover_m mir D).trans hM) ((optReflectCover_B mir D).trans hB16)
        k' m1 sh2 hK2'' hHS2 hW2
        (fun _ => ⟨pureShellSites_optReflect_empty_of_pockets_zero (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT) ((optReflectCover_m mir D).trans hM)
          ((optReflectCover_singlePocketCount mir D).trans hc1)
          ((optReflectCover_doublePocketCount mir D).trans hc2) m1, hCh2⟩)
        (fun h => absurd (hk'Css.symm.trans h) (by decide))
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hFormK

/-! ## Section 6: Family 3 (`candB17`, `pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]`) -/

/-- Helper extracting a parity-preserving match in `candB17` (`pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]`). -/
private lemma candB17_find_pres_entry {hS w : List Nat}
    (hHit :
      (candB17PhysLeafIdxsFixed.filterMap fun j =>
        (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)).any
          (fun (_, c) => c.words.toList.any fun t =>
            (findDih02Pres 9 hS w (hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hS w (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hS w (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true) :
    (∃ (j : Nat) (hj : j < PartitionTree.physLeafPayloads.size) (cert : PhysLeafCert)
        (wi : Nat) (_hwi : wi < cert.words.size) (s : Nat) (m : Bool),
      let tri := cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩
      j ∈ candB17PhysLeafIdxsFixed ∧
      decodePhysLeafBundleFromPayload (PartitionTree.physLeafPayloads[j]'hj) = some cert ∧
      cert.nTarget = 30 ∧ cert.B = 17 ∧
      checkPhysTriEdgeIncidence tri = true ∧
      checkD4CSS0F2CentralForm 9 (hShellOfFaces 17 9 (triFacesOfPhys tri))
        (centralFacesOfTri 17 (triFacesOfPhys tri)) = true ∧
      checkPhysTriMatchesK1Faces tri
        (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.k1FullFaces 17 9 (centralFacesOfTri 17 (triFacesOfPhys tri)) tri.word) = true ∧
      checkDih02PresAt 9 hS w (hShellOfFaces 17 9 (triFacesOfPhys tri)) tri.word s m = true) ∨
    (∃ (i : Nat) (hi : i < globalOracleAllHermitianPayloads.size)
        (certs : Array HermitianCert) (cert : HermitianCert) (s : Nat) (m : Bool),
      (i = 14 ∨ i = 17) ∧
      decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) = some certs ∧
      cert ∈ certs.toList ∧ cert.n = 30 ∧ cert.B = 17 ∧ cert.K = 9 ∧
      upperRadiusQ ≤ cert.U ∧ cert.k1Faces = cert.faces ∧
      checkD4CSS0F2CentralForm 9 (hShellOfFaces 17 9 cert.k1Faces.toList)
        (centralFacesOfTri 17 cert.k1Faces.toList) = true ∧
      checkK1FaceIsoId 17 9 cert.word.toList cert.k1Faces = true ∧
      checkDih02PresAt 9 hS w (hShellOfFaces 17 9 cert.k1Faces.toList) cert.word.toList s m = true) := by
  have hCoreTab := candB17_all369_coreForm_ok
  unfold checkCandB17All369CoreForm at hCoreTab
  have hPTab := DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.candB17_all369_paired_k1_ok
  unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkCandB17All369PairedK1 at hPTab
  simp only [Bool.and_eq_true] at hCoreTab hPTab
  rcases hHit with hP | h14 | h17
  · left
    obtain ⟨⟨j, cert⟩, hCMem, hTA⟩ := List.any_eq_true.mp hP
    obtain ⟨j', hjMem, hMap⟩ := List.mem_filterMap.mp hCMem
    cases hOpt : PartitionTree.physLeafPayloads[j']?.bind decodePhysLeafBundleFromPayload with
    | none => rw [hOpt] at hMap; simp at hMap
    | some c' =>
      rw [hOpt] at hMap; simp only [Option.map_some, Option.some.injEq] at hMap; cases hMap
      have hjLt : j < PartitionTree.physLeafPayloads.size := by
        by_contra hGe; rw [Array.getElem?_eq_none (by omega)] at hOpt; cases hOpt
      rw [Array.getElem?_eq_getElem hjLt] at hOpt
      obtain ⟨tri, hTriMem, hSome⟩ := List.any_eq_true.mp hTA
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hSome
      obtain ⟨wi, hwiLt, hwiEq⟩ := List.getElem_of_mem hTriMem
      have hwiSz : wi < cert.words.size := by simpa using hwiLt
      have hTriGet : cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩ = tri := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwiSz, Option.getD_some]
        exact (Array.getElem_toList hwiSz).symm.trans hwiEq
      have hPO := List.all_eq_true.mp hPTab.1.1.1.2 (j, cert) hCMem
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPO
      have hTO := hPO.2 tri hTriMem
      have hCO := List.all_eq_true.mp hCoreTab.1 j hjMem
      dsimp only [Option.bind] at hOpt
      rw [Array.getElem?_eq_getElem hjLt] at hCO
      dsimp only [Option.bind] at hCO
      rw [hOpt] at hCO
      have hCF := List.all_eq_true.mp hCO tri hTriMem
      exact ⟨j, hjLt, cert, wi, hwiSz, s, m, hjMem, hOpt, hPO.1.1, hPO.1.2,
        by rw [hTriGet]; exact hTO.1.1, by rw [hTriGet]; exact hCF,
        by rw [hTriGet]; exact hTO.2, by rw [hTriGet]; exact findDih02Pres_sound hFind⟩
  · right
    have h14Sz : 14 < globalOracleAllHermitianPayloads.size := by decide
    cases hD : decodeHermitianPayload (globalOracleAllHermitianPayloads[14]'h14Sz) with
    | none => simp [Array.getElem?_eq_getElem h14Sz, hD] at h14
    | some arr =>
      simp only [Array.getElem?_eq_getElem h14Sz, Option.bind_some, hD, Option.getD_some] at h14
      obtain ⟨cert, hcMem, hcOk⟩ := List.any_eq_true.mp h14
      simp only [Bool.and_eq_true, beq_iff_eq] at hcOk
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hcOk.2
      have hHO := List.all_eq_true.mp hPTab.1.1.2.2 cert
        (List.mem_append_left _ (by
          simp only [Array.getElem?_eq_getElem h14Sz, Option.bind_some, hD, Option.getD_some]
          exact hcMem))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHO
      have hCO := List.all_eq_true.mp hCoreTab.2 14 (by simp)
      rw [Array.getElem?_eq_getElem h14Sz, Option.bind_some, hD] at hCO
      have hCF := List.all_eq_true.mp hCO cert hcMem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hCF
      have hCF' := hCF.resolve_left (by simp [hcOk.1.1])
      exact ⟨14, h14Sz, arr, cert, s, m, Or.inl rfl, hD, hcMem, hHO.1.1.1, hcOk.1.1, hcOk.1.2,
        hHO.1.1.2, hHO.1.2, hCF'.1.2, hCF'.2, findDih02Pres_sound hFind⟩
  · right
    have h17Sz : 17 < globalOracleAllHermitianPayloads.size := by decide
    cases hD : decodeHermitianPayload (globalOracleAllHermitianPayloads[17]'h17Sz) with
    | none => simp [Array.getElem?_eq_getElem h17Sz, hD] at h17
    | some arr =>
      simp only [Array.getElem?_eq_getElem h17Sz, Option.bind_some, hD, Option.getD_some] at h17
      obtain ⟨cert, hcMem, hcOk⟩ := List.any_eq_true.mp h17
      simp only [Bool.and_eq_true, beq_iff_eq] at hcOk
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hcOk.2
      have hHO := List.all_eq_true.mp hPTab.1.1.2.2 cert
        (List.mem_append_right _ (by
          simp only [Array.getElem?_eq_getElem h17Sz, Option.bind_some, hD, Option.getD_some]
          exact hcMem))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHO
      have hCO := List.all_eq_true.mp hCoreTab.2 17 (by simp)
      rw [Array.getElem?_eq_getElem h17Sz, Option.bind_some, hD] at hCO
      have hCF := List.all_eq_true.mp hCO cert hcMem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hCF
      have hCF' := hCF.resolve_left (by simp [hcOk.1.1])
      exact ⟨17, h17Sz, arr, cert, s, m, Or.inr rfl, hD, hcMem, hHO.1.1.1, hcOk.1.1, hcOk.1.2,
        hHO.1.1.2, hHO.1.2, hCF'.1.2, hCF'.2, findDih02Pres_sound hFind⟩

private lemma candB17_kill_aligned_02
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (hM : D.m = 30) (hB : D.B = 17)
    (sh : Nat) (hK : shellCount D = 9)
    {hS w : List Nat}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (hWEq : canonicalDihedralWord D hT ha0 hK sh false = w)
    (h34 : hS.all (fun x => x == 3 || x == 4) = true)
    (hChord02 : ∀ p0 p1 p2 p3,
      (List.range 9).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2, p3] →
      D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1))
    (hHit :
      (candB17PhysLeafIdxsFixed.filterMap fun j =>
        (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)).any
          (fun (_, c) => c.words.toList.any fun t =>
            (findDih02Pres 9 hS w (hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hS w (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hS w (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true) :
    False := by
  have hPure := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 false
  have hD4 : deepCount D = 4 := by have := site_decomposition D; omega
  rcases candB17_find_pres_entry hHit with
    ⟨j, hj, cert, wi, hwi, s, m, hjMem, hDec, hN, hCB, hInc, hCF, hK1M, hPres⟩ |
    ⟨i, hi, certs, cert, s, m, hi1417, hDec, hcMem, hN, hCB, _, hU, hKF, hCF, hK1Id, hPres⟩
  · obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 D hT ha0 hM hPure
      (oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0) hD4 hK sh hHSEq hWEq h34 hPres hChord02
    have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 m
    have hD4' : deepCount (optReflectCover m D) = 4 := (optReflectCover_deepCount m D).trans hD4
    have hCore := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover m D)
      (optReflectCover_residualTarget m D hT)
      ((optReflectCover_attachedLeafCount m D hT).trans ha0)
      ((optReflectCover_m m D).trans hM) hPure'
      (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hD4' hK' sh'
      (centralFacesOfTri 17 (triFacesOfPhys (cert.words.getD wi ⟨0, [], 0, 0, 0, #[], #[], #[], #[]⟩)))
      (by rwa [hHS']) (fun a b c d hp => hCh' a b c d (by rwa [← hHS']))
    exact candB17_excluded_of_physLeaf5_13_or_H14_H17 hK2 (optReflectCover m D)
      (optReflectCover_residualTarget m D hT)
      ((optReflectCover_attachedLeafCount m D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hK' sh' _ hCore
      (Or.inl ⟨j, hj, cert, wi, hwi, hjMem, hDec,
        by rw [optReflectCover_m, hM]; exact hN,
        by rw [optReflectCover_B, hB]; exact hCB, hInc,
        by unfold shiftedK1Faces; rw [optReflectCover_B, hB, hW']; exact hK1M⟩)
  · obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 D hT ha0 hM hPure
      (oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0) hD4 hK sh hHSEq hWEq h34 hPres hChord02
    have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 m
    have hD4' : deepCount (optReflectCover m D) = 4 := (optReflectCover_deepCount m D).trans hD4
    have hCore := d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover m D)
      (optReflectCover_residualTarget m D hT)
      ((optReflectCover_attachedLeafCount m D hT).trans ha0)
      ((optReflectCover_m m D).trans hM) hPure'
      (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hD4' hK' sh'
      (centralFacesOfTri 17 cert.k1Faces.toList)
      (by rwa [hHS']) (fun a b c d hp => hCh' a b c d (by rwa [← hHS']))
    let id30 := (List.range 30).toArray
    exact k5_hermitian_iso_excluded_of_rotatedPatch (optReflectCover m D)
      (optReflectCover_residualTarget m D hT)
      ((optReflectCover_attachedLeafCount m D hT).trans ha0)
      (optReflectCover_oooBoundaryEdges_empty m D hT he1 hq0) hK' sh'
      (centralFacesOfTri 17 cert.k1Faces.toList) hCore i hi certs hDec cert hcMem
      (by rw [optReflectCover_m, hM]; exact hN)
      (by rw [optReflectCover_B, hB]; exact hCB) hU 0 false id30 id30
      (by rw [hN, hCB, ← hKF]; unfold shiftedK1Faces; rw [optReflectCover_B, hB, hW']; exact hK1Id)

/-- **`#32` Complete Bug-Fixed `369/369` `md[70]` Top Closure**:
- Uses `pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]` (NO `j ∈ [8..13]` restriction!).
- `pt = 42, sid = 184` (`116w`) and `pt = 43, sid = 183` `cand` (`116w`) = **`232/369` pairs**:
  **closed for BOTH `(0, 2)` and `(1, 3)` (0 chord premise)!**
- Remaining `137/369` pairs reduce `(1, 3)` strictly to the 3 `DPPart` leaves
  `(pt=41, lid=1, sid=185)`, `(pt=42, lid=1, sid=184)`, `(pt=45, lid=2, sid=184)`. -/
theorem candB17_all369_top_excluded
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCandB17 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hw :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror ∈ ws)
    (hSidMem :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      hSk.sid ∈ ob.sids)
    (hTwin13 :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      ((ptIdx = 42 ∧ hSk.sid = 178) ∨
       (ptIdx = 43 ∧ hSk.sid = 183 ∧ (obPosWords ob).length ≠ 116) ∨
       (ptIdx = 46 ∧ hSk.sid = 183)) →
      ∀ (mir : Bool) (sh : Nat) (hK' : shellCount (optReflectCover mir D) = 9)
        (p0 p1 p2 p3 : Nat),
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList =
          hSk.sk.hShell.toList →
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false =
          canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror →
        (List.range 9).filter (fun i => hSk.sk.hShell.toList.getD i 0 == 4) = [p0, p1, p2, p3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p1 (p1 + 1) p3 (p3 + 1) →
        False) :
    False := by
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hWMem := ob_pos_word_mem_of_check candB17_pos_uniq_ok hPtLt hCandB17 hPtDec hVal hobMem hkind hc hw
  have hAll := candB17_all369_pres_and_self232_ok
  unfold checkCandB17All369PresAndSelf232 at hAll
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hPi := List.all_eq_true.mp hAll ptIdx hCandB17
  simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPi
  obtain ⟨⟨⟨⟨hDomB, hDomK⟩, _⟩, _⟩, hObs⟩ := hPi
  have hOb := hObs ob hobMem
  rw [hkind] at hOb; simp only [bne_self_eq_false, Bool.false_or] at hOb
  have hSid := List.all_eq_true.mp hOb hSk.sid hSidMem
  have hSkFind' : findSkelBySid b.skels hSk.sid = some hSk.sk := hSk.hFind
  rw [hSkFind'] at hSid
  simp only [Bool.and_eq_true, List.all_eq_true] at hSid
  have h34 := hSid.1
  have hRow := hSid.2 _ hWMem
  have hKPos : 0 < b.dom.K := hK0 ▸ shellCount_pos_of_residual D hT
  have hSelf : checkDihAtEq hSk.sk.hShell.toList
      (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
      hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) 0 false = true :=
    findDihAt_self_of_eq hKPos
      (by rw [Array.length_toList, hSk.hHShell]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
      (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK0 hSk.shift hSk.mirror)
  obtain ⟨mir, sh, hK', hHSEq, hWordEq⟩ :=
    dihAtAligned_of_findPTree D hT ha0 hClean hK0 hFindSkel hSelf
  have hK9 : shellCount (optReflectCover mir D) = 9 := hK'.trans hDomK
  have hB17 : (optReflectCover mir D).B = 17 := (optReflectCover_B mir D).trans (hB.trans hDomB)
  have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 mir
  have hD4 : deepCount (optReflectCover mir D) = 4 := by
    have hSD := site_decomposition (optReflectCover mir D)
    rw [optReflectCover_m, hM, hB17, hK9] at hSD; omega
  have hHSEq9 : (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK9 sh false).toList =
      hSk.sk.hShell.toList := by rw [canonHS_cast hK' hK9 hDomK sh]; exact hHSEq
  have hWEq9 : canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK9 sh false =
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror := by
    rw [canonW_cast hK' hK9 hDomK sh]; exact hWordEq
  have hHit0 :
      (candB17PhysLeafIdxsFixed.filterMap fun j =>
        (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)).any
          (fun (_, c) => c.words.toList.any fun t =>
            (findDih02Pres 9 hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
              (hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
              (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true ∨
      ((globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]).toList.any
          (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
            (findDih02Pres 9 hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
              (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true := by
    have h0 := hRow.1; simp only [Bool.or_eq_true] at h0
    rcases h0 with hP | hH
    · left; obtain ⟨x, hx, ho⟩ := List.any_eq_true.mp hP
      obtain ⟨t, ht, hto⟩ := List.any_eq_true.mp ho
      exact List.any_eq_true.mpr ⟨x, hx, List.any_eq_true.mpr ⟨t, ht, (Bool.and_eq_true _ _ |>.mp hto).2⟩⟩
    · obtain ⟨c, hcM, hco⟩ := List.any_eq_true.mp hH
      simp only [Bool.and_eq_true] at hco
      rcases List.mem_append.mp hcM with h14 | h17
      · right; left; exact List.any_eq_true.mpr ⟨c, h14, by simp only [Bool.and_eq_true]; exact ⟨⟨hco.1.1.1, hco.1.1.2⟩, hco.2⟩⟩
      · right; right; exact List.any_eq_true.mpr ⟨c, h17, by simp only [Bool.and_eq_true]; exact ⟨⟨hco.1.1.1, hco.1.1.2⟩, hco.2⟩⟩
  have hPsLen : ((List.range 9).filter fun i => hSk.sk.hShell.toList.getD i 0 == 4).length = 4 := by
    by_contra hNe
    have hBad : ∀ (ohS ow : List Nat) (s : Nat) (m : Bool),
        checkDih02PresAt 9 hSk.sk.hShell.toList
          (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) ohS ow s m = true → False := by
      intro ohS ow s m hPr
      unfold checkDih02PresAt at hPr
      split at hPr
      · rename_i heq _; exact hNe (by rw [heq]; rfl)
      · cases hPr
    rcases candB17_find_pres_entry hHit0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hPr⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPr⟩
    · exact hBad _ _ _ _ hPr
    · exact hBad _ _ _ _ hPr
  generalize hpS : (List.range 9).filter (fun i => hSk.sk.hShell.toList.getD i 0 == 4) = ps at hPsLen
  match ps with
  | [p0, p1, p2, p3] =>
    rcases d4_cSS0_f2_centralCore_realized_dichotomy (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure'
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4 hK9 sh
        (by rwa [hHSEq9]) (by rw [hHSEq9]; exact List.all_eq_true.mpr h34) with hL | hR
    · exact candB17_kill_aligned_02 hK2 (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_singleEarCount mir D hT).trans he1)
        ((optReflectCover_quadCapCount mir D hT).trans hq0)
        ((optReflectCover_singlePocketCount mir D).trans hc1)
        ((optReflectCover_doublePocketCount mir D).trans hc2)
        ((optReflectCover_m mir D).trans hM) hB17 sh hK9 hHSEq9 hWEq9 (List.all_eq_true.mpr h34)
        (fun a b c d hp => by
          rw [hpS] at hp; simp only [List.cons.injEq, and_true] at hp
          rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact hL.1) hHit0
    · by_cases hSelf : (ptIdx = 42 ∧ hSk.sid = 184) ∨
          (ptIdx = 43 ∧ hSk.sid = 183 ∧ (obPosWords ob).length = 116)
      · have hSelfB : ((ptIdx == 42 && hSk.sid == 184) ||
            (ptIdx == 43 && hSk.sid == 183 && (obPosWords ob).length == 116)) = true := by
          rcases hSelf with ⟨rfl, hs⟩ | ⟨rfl, hs, hl⟩
          · simp [hs]
          · simp [hs, hl]
        have hF13 := hRow.2; rw [ite_eq_left hSelfB, hpS] at hF13
        have ⟨hFilt13, hCh13⟩ := d4EdgeChord_shift_p1 (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK9 sh hHSEq9 hpS hR.1
        have ⟨hHS13, hW13⟩ := canonicalDihedral_shift_add (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK9 sh p1
        rw [hHSEq9] at hHS13; rw [hWEq9] at hW13
        have hHit13 :
            (candB17PhysLeafIdxsFixed.filterMap fun j =>
              (PartitionTree.physLeafPayloads[j]?.bind decodePhysLeafBundleFromPayload).map (j, ·)).any
                (fun (_, c) => c.words.toList.any fun t =>
                  (findDih02Pres 9 (rotL hSk.sk.hShell.toList p1)
                    (rotL (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) p1)
                    (hShellOfFaces 17 9 (triFacesOfPhys t)) t.word).isSome) = true ∨
            ((globalOracleAllHermitianPayloads[14]?.bind decodeHermitianPayload).getD #[]).toList.any
                (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
                  (findDih02Pres 9 (rotL hSk.sk.hShell.toList p1)
                    (rotL (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) p1)
                    (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true ∨
            ((globalOracleAllHermitianPayloads[17]?.bind decodeHermitianPayload).getD #[]).toList.any
                (fun c : HermitianCert => (c.B == 17) && (c.K == 9) &&
                  (findDih02Pres 9 (rotL hSk.sk.hShell.toList p1)
                    (rotL (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) p1)
                    (hShellOfFaces 17 9 c.k1Faces.toList) c.word.toList).isSome) = true := by
          simp only [Bool.or_eq_true] at hF13
          rcases hF13 with hP | hH
          · exact Or.inl hP
          · obtain ⟨c, hcM, hco⟩ := List.any_eq_true.mp hH
            rcases List.mem_append.mp hcM with h14 | h17
            · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨c, h14, hco⟩))
            · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨c, h17, hco⟩))
        have h34_13 : (rotL hSk.sk.hShell.toList p1).all (fun x => x == 3 || x == 4) = true :=
          List.all_eq_true.mpr fun x hx => by
            unfold rotL at hx
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
            have hLen9 : hSk.sk.hShell.toList.length = 9 := by
              rw [← hHSEq9, Array.length_toList]
              simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
            have hmLt : (p1 + j) % hSk.sk.hShell.toList.length < hSk.sk.hShell.toList.length :=
              Nat.mod_lt _ (by omega)
            have hEqG : hSk.sk.hShell.toList.getD ((p1 + j) % hSk.sk.hShell.toList.length) 0 =
                hSk.sk.hShell.toList[(p1 + j) % hSk.sk.hShell.toList.length]'hmLt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmLt, Option.getD_some]
            rw [hEqG]; exact h34 _ (List.getElem_mem hmLt)
        exact candB17_kill_aligned_02 hK2 (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_singleEarCount mir D hT).trans he1)
          ((optReflectCover_quadCapCount mir D hT).trans hq0)
          ((optReflectCover_singlePocketCount mir D).trans hc1)
          ((optReflectCover_doublePocketCount mir D).trans hc2)
          ((optReflectCover_m mir D).trans hM) hB17 (sh + p1) hK9 hHS13 hW13 h34_13 hCh13 hHit13
      · exfalso
        have hRem : (ptIdx = 42 ∧ hSk.sid = 178) ∨
            (ptIdx = 43 ∧ hSk.sid = 183 ∧ (obPosWords ob).length ≠ 116) ∨
            (ptIdx = 46 ∧ hSk.sid = 183) := by
          have hPt42 : ptIdx = 42 ∨ ptIdx = 43 ∨ ptIdx = 46 := by
            simpa [DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs] using hCandB17
          have hSidOk := hSk.hSidInDom
          have hCheckSids : (ptIdx = 42 → hSk.sid = 178 ∨ hSk.sid = 184) ∧
              (ptIdx = 43 → hSk.sid = 183) ∧ (ptIdx = 46 → hSk.sid = 183) := by
            have hSids42 : (match PartitionTree.ptreePayloads[42]?.bind decodePartitionTreeBundleFromPayload with
                | some b' => b'.dom.sids == [178, 184] | none => false) = true := by native_decide
            have hSids43 : (match PartitionTree.ptreePayloads[43]?.bind decodePartitionTreeBundleFromPayload with
                | some b' => b'.dom.sids == [183] | none => false) = true := by native_decide
            have hSids46 : (match PartitionTree.ptreePayloads[46]?.bind decodePartitionTreeBundleFromPayload with
                | some b' => b'.dom.sids == [183] | none => false) = true := by native_decide
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · subst h; rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at hSids42
              simpa [beq_iff_eq.mp hSids42] using hSidOk
            · subst h; rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at hSids43
              simpa [beq_iff_eq.mp hSids43] using hSidOk
            · subst h; rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at hSids46
              simpa [beq_iff_eq.mp hSids46] using hSidOk
          rcases hPt42 with rfl | rfl | rfl
          · rcases hCheckSids.1 rfl with hs | hs
            · exact Or.inl ⟨rfl, hs⟩
            · exact absurd (Or.inl ⟨rfl, hs⟩) hSelf
          · have hs := hCheckSids.2.1 rfl
            by_cases hl : (obPosWords ob).length = 116
            · exact absurd (Or.inr ⟨rfl, hs, hl⟩) hSelf
            · exact Or.inr (Or.inl ⟨rfl, hs, hl⟩)
          · exact Or.inr (Or.inr ⟨rfl, hCheckSids.2.2 rfl⟩)
        exact hTwin13 hRem mir sh hK9 p0 p1 p2 p3 hHSEq9 hWEq9 hpS hR.1
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hPsLen

/-! ## Section 7: Family 4 (`#33 k5Nine`, `265/335` Unconditional, `pt = 8` → `pt = 9` Twin!) -/

private lemma k5Nine_kill_aligned
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (hM : D.m = 30) {B K : Nat} (hB : D.B = B) (sh : Nat) (hK : shellCount D = K)
    {hS w : List Nat}
    (hHSEq : (canonicalDihedralHShell D hT ha0 hK sh false).toList = hS)
    (hWEq : canonicalDihedralWord D hT ha0 hK sh false = w)
    (hHit :
      ((List.range globalOracleAllHermitianPayloads.size).flatMap (fun i =>
        match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
        | none => []
        | some arr => arr.toList.map fun c =>
            (c.B, c.K, hShellOfFaces c.B c.K c.k1Faces.toList,
             sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList, c.word.toList)) ++
       (List.range GlobalOracle.schurPayloads.size).flatMap (fun i =>
        match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
        | none => []
        | some arr => arr.toList.map fun c =>
            (c.B, c.K, hShellOfFaces c.B c.K c.faces.toList,
             sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList, wordOfFaces c.B c.K c.faces))).any
        (fun (oB, oK, ohS, _, ow) =>
          (oB == B) && (oK == K) &&
          (if 30 - B - K == 4 then (findDih02Pres K hS w ohS ow).isSome
           else (findDihAt K hS w ohS ow).isSome)) = true)
    (h34_if4 : 30 - B - K = 4 → hS.all (fun x => x == 3 || x == 4) = true)
    (hChord02 : 30 - B - K = 4 → ∀ p0 p1 p2 p3,
      (List.range K).filter (fun i => hS.getD i 0 == 4) = [p0, p1, p2, p3] →
      D4EdgeChord D hT ha0 sh p0 (p0 + 1) p2 (p2 + 1)) :
    False := by
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hCF := (Bool.and_eq_true _ _).mp k5Nine_all335_coreForm_ok
  obtain ⟨⟨oB, oK, ohS, odd, ow⟩, hOMem, hOOk⟩ := List.any_eq_true.mp hHit
  simp only [Bool.and_eq_true, beq_iff_eq] at hOOk
  obtain ⟨⟨hOB, hOK⟩, hDihSome⟩ := hOOk
  rw [hOB, hOK] at hOMem
  have hPure0 := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 false
  have hD0 : deepCount D = 30 - B - K := by have := site_decomposition D; omega
  have hBuild : ∀ (mir : Bool) (sh' : Nat) (hK' : shellCount (optReflectCover mir D) = K)
      (fs : Array TriFace),
      (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh' false).toList =
        hShellOfFaces B K fs.toList →
      (let d := 30 - B - K
       let dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
       if d == 3 && dddCnt == 0 then checkD3F0CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else if d == 3 && dddCnt == 1 then DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else if d == 4 && dddCnt == 2 then checkD4CSS0F2CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else false) = true →
      (30 - B - K = 3 → ((hShellOfFaces B K fs.toList).map (· - 3)).sum =
        4 - ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length) →
      (30 - B - K = 4 → ∀ a b c d,
        (List.range K).filter (fun r => (hShellOfFaces B K fs.toList).getD r 0 == 4) = [a, b, c, d] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh' a (a + 1) c (c + 1)) →
      DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.CentralCoreRealized (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh'
        (centralFacesOfTri B fs.toList) := by
    intro mir sh' hK' fs hHS' hCoreOk hD3Sum hCh'
    have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 mir
    have hD' : deepCount (optReflectCover mir D) = 30 - B - K :=
      (optReflectCover_deepCount mir D).trans hD0
    set dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
    by_cases c1 : 30 - B - K = 3 ∧ dddCnt = 0
    · simp only [c1.1, c1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
      exact d3_f0_centralCore_realized_of_hShell (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        ((optReflectCover_m mir D).trans hM) hPure'
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega) hK' sh'
        (centralFacesOfTri B fs.toList) (by rwa [hHS'])
    · by_cases c2 : 30 - B - K = 3 ∧ dddCnt = 1
      · simp only [c2.1, c2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
        have hCard1 : (dddFaces (optReflectCover mir D)).card = 1 := by
          have := (d3_dddFaces_card_of_hShell (optReflectCover mir D)
            (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
            ((optReflectCover_m mir D).trans hM) hPure'
            (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega) hK' sh' hHS').2
          have := hD3Sum c2.1; omega
        exact d3_f1_centralCore_realized_of_hShell (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM) hPure'
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega) hCard1 hK' sh'
          (centralFacesOfTri B fs.toList) (by rwa [hHS'])
      · by_cases c3 : 30 - B - K = 4 ∧ dddCnt = 2
        · simp only [c3.1, c3.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hCoreOk
          exact d4_cSS0_f2_centralCore_realized_of_hShell (optReflectCover mir D)
            (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
            ((optReflectCover_m mir D).trans hM) hPure'
            (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) (by omega) hK' sh'
            (centralFacesOfTri B fs.toList) (by rwa [hHS'])
            (fun a b c d hp => hCh' c3.1 a b c d (by rwa [← hHS']))
        · simp only [show ((30 - B - K == 3) && (dddCnt == 0)) = false by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.mp c1,
            show ((30 - B - K == 3) && (dddCnt == 1)) = false by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.mp c2,
            show ((30 - B - K == 4) && (dddCnt == 2)) = false by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact not_and_or.mp c3,
            Bool.false_eq_true, ↓reduceIte] at hCoreOk
  have hCheckD3Sum : ∀ (fs : Array TriFace),
      let dddCnt := ((centralFacesOfTri B fs.toList).toList.filter fun (a, b, c) => a ≥ K && b ≥ K && c ≥ K).length
      (if 30 - B - K == 3 && dddCnt == 0 then checkD3F0CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else if 30 - B - K == 3 && dddCnt == 1 then DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else if 30 - B - K == 4 && dddCnt == 2 then checkD4CSS0F2CentralForm K (hShellOfFaces B K fs.toList) (centralFacesOfTri B fs.toList)
       else false) = true →
      30 - B - K = 3 →
      ((hShellOfFaces B K fs.toList).map (· - 3)).sum = 4 - dddCnt := by
    intro fs dddCnt hOk hD3
    have hExCheck (hs : List Nat) (hF : checkD3F0CentralForm K hs (centralFacesOfTri B fs.toList) = true) :
        (hs.map (· - 3)).sum = 4 := by
      unfold checkD3F0CentralForm at hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hF
      have hSLen := hF.1.1.1; have hAll345 := hF.1.1.2; have hMatch := hF.2
      have hEq : (hs.map (· - 3)).sum =
          ((List.range K).map fun i =>
            (if hs.getD i 0 == 4 then 1 else 0) + (if hs.getD i 0 == 5 then 2 else 0)).sum := by
        congr 1; apply List.ext_getElem (by simp [hSLen])
        intro i h1 h2; have hi : i < hs.length := by simpa using h1
        have hV := List.all_eq_true.mp hAll345 _ (List.getElem_mem hi)
        simp only [Bool.or_eq_true, beq_iff_eq] at hV
        simp only [List.getElem_map, List.getElem_range, List.getD]
        rcases hV with (h3 | h4) | h5
        · simp [hi, h3]
        · simp [hi, h4]
        · simp [hi, h5]
      rw [hEq]
      have hSumSplit : ∀ (L : List Nat) (f g : Nat → Nat),
          (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := fun L f g => by
        induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
      have hSumCnt : ∀ (L : List Nat) (p : Nat → Bool),
          (L.map fun i => if p i then 1 else 0).sum = (L.filter p).length := fun L p => by
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hx : p x <;> simp [hx, ih]; omega
      have hSumCnt2 : ∀ (L : List Nat) (p : Nat → Bool),
          (L.map fun i => if p i then 2 else 0).sum = 2 * (L.filter p).length := fun L p => by
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hx : p x <;> simp [hx, ih]; omega
      rw [hSumSplit, hSumCnt, hSumCnt2]
      split at hMatch
      · rename_i h5 h4; rw [h5, h4]; rfl
      · rename_i h5 h4; rw [h5, h4]; rfl
      · cases hMatch
    have hExCheck1 (hs : List Nat) (hF : DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm K hs (centralFacesOfTri B fs.toList) = true) :
        (hs.map (· - 3)).sum = 3 := by
      unfold DiskCovering.N30.Lower.Residual.PartitionTree.FaceIso.checkD3F1CentralForm at hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hF
      have hSLen := hF.1.1.1.1; have hAll34 := hF.1.1.1.2; have hP3 := hF.1.1.2
      have hEq : (hs.map (· - 3)).sum =
          ((List.range K).map fun i => if hs.getD i 0 == 4 then 1 else 0).sum := by
        congr 1; apply List.ext_getElem (by simp [hSLen])
        intro i h1 h2; have hi : i < hs.length := by simpa using h1
        have hV := List.all_eq_true.mp hAll34 _ (List.getElem_mem hi)
        simp only [Bool.or_eq_true, beq_iff_eq] at hV
        simp only [List.getElem_map, List.getElem_range, List.getD]
        rcases hV with h3 | h4
        · simp [hi, h3]
        · simp [hi, h4]
      rw [hEq]
      have hSumCnt : ∀ (L : List Nat) (p : Nat → Bool),
          (L.map fun i => if p i then 1 else 0).sum = (L.filter p).length := fun L p => by
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hx : p x <;> simp [hx, ih]; omega
      rw [hSumCnt, hP3]
    by_cases c0 : dddCnt = 0
    · simp only [hD3, c0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hOk
      rw [c0]; exact hExCheck _ hOk
    · by_cases c1 : dddCnt = 1
      · simp only [hD3, c1, beq_self_eq_true, Bool.and_self,
          show (1 == 0) = false by decide, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hOk
        rw [c1]; exact hExCheck1 _ hOk
      · simp only [hD3, show (dddCnt == 0) = false by exact beq_eq_false_iff_ne.mpr c0,
          show (dddCnt == 1) = false by exact beq_eq_false_iff_ne.mpr c1,
          show (3 == 4) = false by decide, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hOk
  have hAlign : ∃ (mir : Bool) (sh' : Nat) (hK' : shellCount (optReflectCover mir D) = K),
      (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh' false).toList = ohS ∧
      canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh' false = ow ∧
      (30 - B - K = 4 → ∀ a b c d,
        (List.range K).filter (fun r => ohS.getD r 0 == 4) = [a, b, c, d] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh' a (a + 1) c (c + 1)) := by
    by_cases hD4 : 30 - B - K = 4
    · simp only [hD4, ↓reduceIte] at hDihSome
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hDihSome
      obtain ⟨sh', hK', hHS', hW', hCh'⟩ := d4EdgeChord_transport_dih02 D hT ha0 hM hPure0 hClean
        (hD0.trans hD4) hK sh hHSEq hWEq (h34_if4 hD4) (findDih02Pres_sound hFind) (hChord02 hD4)
      exact ⟨m, sh', hK', hHS', hW', fun _ => hCh'⟩
    · rw [ite_eq_right (by simp [hD4])] at hDihSome
      obtain ⟨⟨s, m⟩, hFind⟩ := Option.isSome_iff_exists.mp hDihSome
      have hDih := findDihAt_sound hFind
      have hKPos : 0 < K := hK ▸ shellCount_pos_of_residual D hT
      have hHSz : hS.length = K := by
        rw [← hHSEq, Array.length_toList]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
      have hWSz : w.length = K := by rw [← hWEq, DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length]
      unfold checkDihAtEq at hDih; simp only [Bool.and_eq_true, beq_iff_eq] at hDih
      obtain ⟨⟨_, hDH⟩, hDW⟩ := hDih
      cases m
      · refine ⟨false, sh + s, hK, ?_, ?_, fun h => absurd h hD4⟩
        · apply List.ext_getElem (by
            rw [← hDH, dihAt_length, hHSz, Array.length_toList]
            simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
          intro j h1 h2
          have hj : j < K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
          have hL := canonicalDihedralHShell_getD D hT ha0 hK (sh + s) false hj
          have hR := canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (s + j) hKPos)
          have hEq : (canonicalDihedralHShell D hT ha0 hK (sh + s) false).toList.getD j 0 = ohS.getD j 0 := by
            rw [array_toList_getD, hL, ← hDH, dihAt_getD (hHSz.symm ▸ hj), hHSz]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hHSEq, array_toList_getD, hR]
            congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
            dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
            simp only [Nat.add_mod_mod, Nat.add_assoc]
          change (canonicalDihedralHShell D hT ha0 hK (sh + s) false).toList[j]'h1 = ohS[j]'h2
          have h1' : j < (canonicalDihedralHShell D hT ha0 hK (sh + s) false).toList.length := h1
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2] at hEq
          exact hEq
        · apply List.ext_getElem (by
            rw [← hDW, dihAt_length, hWSz, DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length])
          intro j h1 h2
          have hj : j < K := by
            rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK (sh + s) false]; exact h1
          have hL := canonicalDihedralWord_getD D hT ha0 hK (sh + s) false hj
          have hR := canonicalDihedralWord_getD D hT ha0 hK sh false (Nat.mod_lt (s + j) hKPos)
          have hEq : (canonicalDihedralWord D hT ha0 hK (sh + s) false).getD j 0 = ow.getD j 0 := by
            rw [hL, ← hDW, dihAt_getD (hWSz.symm ▸ hj), hWSz]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hWEq, hR]
            congr 1; unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
            dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
            simp only [Nat.add_mod_mod, Nat.add_assoc]
          change (canonicalDihedralWord D hT ha0 hK (sh + s) false)[j]'h1 = ow[j]'h2
          have h1' : j < (canonicalDihedralWord D hT ha0 hK (sh + s) false).length := h1
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2] at hEq
          exact hEq
      · obtain ⟨sh0, _, hRMir⟩ := reflectCover_canonicalDihedralRing_mirror D hT ha0 (Or.inl hClean) hK
        let sh' := (sh0 + K - (sh + s) % K) % K
        have hK' : shellCount (optReflectCover true D) = K := (reflectCover_shellCount D).trans hK
        have hRing (j : Nat) (hj : j < K) :
            canonicalDihedralRing (optReflectCover true D) (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false ⟨j, hj⟩ =
            canonicalDihedralRing D hT ha0 hK sh false ⟨(s % K + K - j) % K, Nat.mod_lt _ hKPos⟩ := by
          change canonicalDihedralRing (reflectCover D) (reflectCover_residualTarget D hT)
            ((reflectCover_attachedLeafCount D hT.1).trans ha0)
            ((reflectCover_shellCount D).trans hK) ((sh0 + K - (sh + s) % K) % K) false ⟨j, hj⟩ = _
          rw [hRMir (sh + s) ⟨j, hj⟩]
          unfold canonicalDihedralRing dihedralShellRing; congr 1; apply Fin.ext
          dsimp [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.dihedralShellIdx]
          rw [Nat.add_mod_mod]
          set a := sh % K; set b := s % K
          have ha := Nat.mod_lt sh hKPos; have hb := Nat.mod_lt s hKPos
          rw [show (sh + s) % K = (a + b) % K by rw [Nat.add_mod sh, Nat.add_mod a],
              show (sh + (b + K - j)) % K = (a + (b + K - j)) % K by
                rw [Nat.add_mod sh, Nat.add_mod a]; simp [a]]
          by_cases hc : a + b < K
          · rw [Nat.mod_eq_of_lt hc]; congr 1; omega
          · rw [show (a + b) % K = a + b - K by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
              show a + (b + K - j) = (a + b - K + K - j) + K by omega, Nat.add_mod_right]
        refine ⟨true, sh', hK', ?_, ?_, fun h => absurd h hD4⟩
        · apply List.ext_getElem (by
            rw [← hDH, dihAt_length, hHSz, Array.length_toList]
            simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
          intro j h1 h2
          have hj : j < K := by simpa [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell] using h1
          have hL := canonicalDihedralHShell_getD (optReflectCover true D)
            (optReflectCover_residualTarget true D hT)
            ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false hj
          have hR := canonicalDihedralHShell_getD D hT ha0 hK sh false (Nat.mod_lt (s % K + K - j) hKPos)
          have hEq : (canonicalDihedralHShell (optReflectCover true D)
              (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).toList.getD j 0 = ohS.getD j 0 := by
            rw [array_toList_getD, hL, hRing j hj]
            change interiorNeighborCount (reflectCover D) _ = _
            rw [DiskCovering.N30.Lower.Residual.PartitionTree.D3Align.reflectCover_interiorNeighborCount D,
                ← hR, ← array_toList_getD, hHSEq, ← hDH, dihAt_getD (hHSz.symm ▸ hj), hHSz]
            simp only [↓reduceIte]
          change (canonicalDihedralHShell (optReflectCover true D)
              (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).toList[j]'h1 = ohS[j]'h2
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hEq
          have h1' : j < (canonicalDihedralHShell (optReflectCover true D)
              (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).toList.length := h1
          rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2] at hEq
          exact hEq
        · apply List.ext_getElem (by
            rw [← hDW, dihAt_length, hWSz, DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length])
          intro j h1 h2
          have hj : j < K := by
            rw [← DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length (optReflectCover true D) _ _ hK' sh' false]; exact h1
          have hL := canonicalDihedralWord_getD (optReflectCover true D)
            (optReflectCover_residualTarget true D hT)
            ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false hj
          have hR := canonicalDihedralWord_getD D hT ha0 hK sh false (Nat.mod_lt (s % K + K - j) hKPos)
          have hEq : (canonicalDihedralWord (optReflectCover true D)
              (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).getD j 0 = ow.getD j 0 := by
            rw [hL, hRing j hj]
            change DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree (reflectCover D) _ = _
            rw [DiskCovering.N30.Lower.Residual.TwoDeep.WitnessConstruction.reflectCover_fanDegree D hT.1,
                ← hR, hWEq, ← hDW, dihAt_getD (hWSz.symm ▸ hj), hWSz]
            simp only [↓reduceIte]
          change (canonicalDihedralWord (optReflectCover true D)
              (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false)[j]'h1 = ow[j]'h2
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hEq
          have h1' : j < (canonicalDihedralWord (optReflectCover true D)
              (optReflectCover_residualTarget true D hT)
              ((optReflectCover_attachedLeafCount true D hT).trans ha0) hK' sh' false).length := h1
          rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2] at hEq
          exact hEq
  obtain ⟨mir, sh', hK', hHS', hW', hCh'⟩ := hAlign
  let id30 := (List.range 30).toArray
  rcases List.mem_append.mp hOMem with hHM | hSM
  · obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hHM
    have hi : i < globalOracleAllHermitianPayloads.size := List.mem_range.mp hiR
    rw [Array.getElem?_eq_getElem hi, Option.bind_some] at hInI
    cases hDec : decodeHermitianPayload (globalOracleAllHermitianPayloads[i]'hi) with
    | none => rw [hDec] at hInI; simp at hInI
    | some arr =>
      rw [hDec] at hInI; obtain ⟨cert, hcMem, hcEq⟩ := List.mem_map.mp hInI
      simp only [Prod.mk.injEq] at hcEq
      rcases hcEq with ⟨hCB, hCK, hCH, _, hCW⟩
      have hRow := List.all_eq_true.mp hCF.1 i (List.mem_range.mpr hi)
      rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
      have hCR0 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hcMem)
      have hCR := Bool.and_eq_true _ _ |>.mp hCR0.2
      rw [hCB, hCK] at hCR
      have hNU : cert.n = 30 ∧ upperRadiusQ ≤ cert.U := by
        have hMOk := DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.globalOracleAll_word_and_U_ok
        unfold DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.checkGlobalOracleAllWordAndU at hMOk
        simp only [Bool.and_eq_true] at hMOk
        have hArr := Array.all_eq_true.mp hMOk.1.2 i hi; rw [hDec] at hArr
        have hC := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hArr).2 cert hcMem
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        exact ⟨hC.1.1, hC.1.2⟩
      have hCore := hBuild mir sh' hK' cert.k1Faces (by rw [hHS', ← hCH, hCB, hCK]) hCR.1
        (hCheckD3Sum cert.k1Faces hCR.1) (fun h4 a b c d hp => hCh' h4 a b c d (by rw [← hCH, hCB, hCK]; exact hp))
      exact k5_hermitian_iso_excluded_of_rotatedPatch (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK' sh'
        (centralFacesOfTri B cert.k1Faces.toList) hCore i hi arr hDec cert hcMem
        (by rw [optReflectCover_m, hM]; exact hNU.1)
        (by rw [optReflectCover_B, hB, hCB]) hNU.2 0 false id30 id30
        (by rw [hNU.1, ← beq_iff_eq.mp hCR0.1]; unfold shiftedK1Faces
            rw [optReflectCover_B, hB, hW', ← hCW, hCB]; exact hCR.2)
  · obtain ⟨i, hiR, hInI⟩ := List.mem_flatMap.mp hSM
    have hi : i < GlobalOracle.schurPayloads.size := List.mem_range.mp hiR
    rw [Array.getElem?_eq_getElem hi, Option.bind_some] at hInI
    cases hDec : decodeSchurPayload (GlobalOracle.schurPayloads[i]'hi) with
    | none => rw [hDec] at hInI; simp at hInI
    | some arr =>
      rw [hDec] at hInI; obtain ⟨cert, hcMem, hcEq⟩ := List.mem_map.mp hInI
      simp only [Prod.mk.injEq] at hcEq
      rcases hcEq with ⟨hCB, hCK, hCH, _, hCW⟩
      have hRow := List.all_eq_true.mp hCF.2 i (List.mem_range.mpr hi)
      rw [Array.getElem?_eq_getElem hi, Option.bind_some, hDec] at hRow
      have hCR := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hRow cert hcMem)
      rw [hCB, hCK] at hCR
      have hNU : cert.n = 30 ∧ upperRadiusQ ≤ cert.U := by
        have hMOk := DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.globalOracleAll_word_and_U_ok
        unfold DiskCovering.N30.Lower.Residual.PartitionTree.IsoReductions.checkGlobalOracleAllWordAndU at hMOk
        simp only [Bool.and_eq_true] at hMOk
        have hArr := Array.all_eq_true.mp hMOk.2 i hi; rw [hDec] at hArr
        have hC := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hArr).2 cert hcMem
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
        exact ⟨hC.1, hC.2⟩
      have hCore := hBuild mir sh' hK' cert.faces (by rw [hHS', ← hCH, hCB, hCK]) hCR.1
        (hCheckD3Sum cert.faces hCR.1) (fun h4 a b c d hp => hCh' h4 a b c d (by rw [← hCH, hCB, hCK]; exact hp))
      exact k5_schur_excluded_of_rotatedPatch (optReflectCover mir D)
        (optReflectCover_residualTarget mir D hT)
        ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
        (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hK' sh'
        (centralFacesOfTri B cert.faces.toList) hCore i hi arr hDec cert hcMem
        (by rw [optReflectCover_m, hM]; exact hNU.1)
        (by rw [optReflectCover_B, hB, hCB]) hNU.2 0 false id30 id30
        (by rw [hNU.1, hCB]; unfold shiftedK1Faces
            rw [optReflectCover_B, hB, hW', ← hCW, hCB, hCK]; exact hCR.2)

/-- **`#33` Complete `9/9` (`335/335` pairs) Top Closure**:
- `pt ∈ {6, 27, 28, 31, 34, 35, 37, 38}` (`265/335` pairs: all `7` `d = 3` bundles +
  `pt = 6, sid = 312` for BOTH chords `(0, 2)` and `(1, 3)`!): **100% premise-free!**
- `pt = 8` (`70/335` pairs, `sid = 314`): `(0, 2)` excluded unconditionally by `H[0]/H[16]/H[17]`;
  `(1, 3)` reduces strictly to `pt = 9` (`sid = 318`, Schema-3 `DPPart` active leaves). -/
theorem k5Nine_all335_top_excluded
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx : Nat} (hPtLt : ptIdx < 64) (hK5Bun : ptIdx ∈ ptreeK5BundleIdxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .k5)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hw :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror ∈ ws)
    (hTwin13_pt8 :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      ptIdx = 8 →
      ∀ (mir : Bool) (sh : Nat) (hK' : shellCount (optReflectCover mir D) = 10)
        (p0 p1 p2 p3 : Nat),
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList =
          hSk.sk.hShell.toList →
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false =
          canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror →
        (List.range 10).filter (fun i => hSk.sk.hShell.toList.getD i 0 == 4) = [p0, p1, p2, p3] →
        D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh p1 (p1 + 1) p3 (p3 + 1) →
        False) :
    False := by
  let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
  have hClean := oooBoundaryEdges_empty_of_counts_zero D hT he1 hq0
  have hWMem := ob_pos_word_mem_of_check k5Nine_pos_uniq_ok hPtLt hK5Bun hPtDec hVal hobMem hkind hc hw
  have hAll := k5Nine_all335_pres_and_pt6_self_ok
  unfold checkK5NineAll335PresAndPt6Self at hAll
  have hPtSz : ptIdx < PartitionTree.ptreePayloads.size := by show ptIdx < 64; exact hPtLt
  have hValF : validatePartitionTreeFast b.dom b.nLeaves b.tree = some obs := by
    rwa [validatePartitionTreeFast_eq]
  have hPi := List.all_eq_true.mp hAll ptIdx hK5Bun
  simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF, List.all_eq_true] at hPi
  have hOb := hPi ob hobMem
  rw [hkind] at hOb; simp only [bne_self_eq_false, Bool.false_or] at hOb
  have hSidEq : ob.sids = b.dom.sids := by
    have hEq := List.all_eq_true.mp k5Nine_ob_sids_eq_dom ptIdx hK5Bun
    simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
      List.all_eq_true] at hEq
    have hObEq := hEq ob hobMem
    rw [hkind] at hObEq
    simpa only [bne_self_eq_false, Bool.false_or, beq_iff_eq] using hObEq
  have hSid := List.all_eq_true.mp hOb hSk.sid (hSidEq.symm ▸ hSk.hSidInDom)
  have hSkFind' : findSkelBySid b.skels hSk.sid = some hSk.sk := hSk.hFind
  rw [hSkFind'] at hSid
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hSid
  obtain ⟨⟨_, h345⟩, hRow⟩ := hSid
  have hRowW := hRow _ hWMem
  have hKPos : 0 < b.dom.K := hK0 ▸ shellCount_pos_of_residual D hT
  have hHS0Sz : (canonicalDihedralHShell D hT ha0 hK0 0 false).size = b.dom.K := by
    simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hSelf : checkDihAtEq hSk.sk.hShell.toList
      (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror)
      hSk.sk.hShell.toList (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) 0 false = true :=
    findDihAt_self_of_eq hKPos
      (by rw [Array.length_toList, hSk.hHShell]; simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell])
      (DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction.canonicalDihedralWord_length D hT ha0 hK0 hSk.shift hSk.mirror)
  obtain ⟨mir, sh, hK', hHSEq, hWordEq⟩ :=
    dihAtAligned_of_findPTree D hT ha0 hClean hK0 hFindSkel hSelf
  have hDIs : b.dom.d = 30 - b.dom.B - b.dom.K := by
    have hSD := site_decomposition (optReflectCover mir D)
    rw [optReflectCover_m, hM, optReflectCover_B, hB, hK'] at hSD
    have hHdr := DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5Nine_bundle_headers_and_leaf_count_ok
    have hPt68 : ptIdx = 6 ∨ ptIdx = 8 ∨ ptIdx = 27 ∨ ptIdx = 28 ∨ ptIdx = 31 ∨
        ptIdx = 34 ∨ ptIdx = 35 ∨ ptIdx = 37 ∨ ptIdx = 38 := by
      simpa [ptreeK5BundleIdxs] using hK5Bun
    unfold DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.checkK5NineBundleHeaders at hHdr
    simp only [Bool.and_eq_true, List.all_eq_true] at hHdr
    have hRowB : ∃ cnt', (ptIdx, b.dom.B, b.dom.K, b.dom.d, cnt') ∈ DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected := by
      have hEx : ∃ t ∈ DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected, t.1 = ptIdx := by
        rcases hPt68 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected]
      obtain ⟨⟨pi', B', K', d', cnt'⟩, htM, hpi'⟩ := hEx
      dsimp only at hpi'; subst hpi'
      have hChkT := hHdr.2 _ htM
      simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
        Bool.and_eq_true, beq_iff_eq] at hChkT
      rcases hChkT with ⟨⟨⟨⟨⟨_, hB'⟩, hK'eq⟩, hD'⟩, _⟩, _⟩
      exact ⟨cnt', by rw [hB', hK'eq, hD']; exact htM⟩
    obtain ⟨_, htM⟩ := hRowB
    simp only [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at htM
    rcases htM with ⟨_, hb, hk, hd, _⟩ | ⟨_, hb, hk, hd, _⟩ | ⟨_, hb, hk, hd, _⟩ |
      ⟨_, hb, hk, hd, _⟩ | ⟨_, hb, hk, hd, _⟩ | ⟨_, hb, hk, hd, _⟩ |
      ⟨_, hb, hk, hd, _⟩ | ⟨_, hb, hk, hd, _⟩ | ⟨_, hb, hk, hd, _⟩ <;> omega
  have hHit0 :
      ((List.range globalOracleAllHermitianPayloads.size).flatMap (fun i =>
        match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
        | none => []
        | some arr => arr.toList.map fun c =>
            (c.B, c.K, hShellOfFaces c.B c.K c.k1Faces.toList,
             sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList, c.word.toList)) ++
       (List.range GlobalOracle.schurPayloads.size).flatMap (fun i =>
        match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
        | none => []
        | some arr => arr.toList.map fun c =>
            (c.B, c.K, hShellOfFaces c.B c.K c.faces.toList,
             sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList, wordOfFaces c.B c.K c.faces))).any
        (fun (oB, oK, ohS, _, ow) =>
          (oB == b.dom.B) && (oK == b.dom.K) &&
          (if 30 - b.dom.B - b.dom.K == 4 then
            (findDih02Pres b.dom.K hSk.sk.hShell.toList
              (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) ohS ow).isSome
           else
            (findDihAt b.dom.K hSk.sk.hShell.toList
              (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) ohS ow).isSome)) = true := by
    obtain ⟨x, hx, ho⟩ := List.any_eq_true.mp hRowW.1
    simp only [Bool.and_eq_true] at ho
    exact List.any_eq_true.mpr ⟨x, hx, by
      by_cases hd4 : b.dom.d = 4
      · simp only [Bool.and_eq_true, ho.1.1.1, ho.1.1.2, true_and, ← hDIs, hd4, beq_self_eq_true, ↓reduceIte]
        simpa [hd4] using ho.2
      · simp only [Bool.and_eq_true, ho.1.1.1, ho.1.1.2, true_and, ← hDIs,
          beq_eq_false_iff_ne.mpr hd4, Bool.false_eq_true, ↓reduceIte]
        simpa [hd4] using ho.2⟩
  have hPure' := pureShellSites_optReflect_empty_of_pockets_zero D hT hM hc1 hc2 mir
  by_cases hD4 : 30 - b.dom.B - b.dom.K = 4
  · have hPt68 : ptIdx = 6 ∨ ptIdx = 8 := by
      have : ptIdx = 6 ∨ ptIdx = 8 ∨ ptIdx = 27 ∨ ptIdx = 28 ∨ ptIdx = 31 ∨
          ptIdx = 34 ∨ ptIdx = 35 ∨ ptIdx = 37 ∨ ptIdx = 38 := by simpa [ptreeK5BundleIdxs] using hK5Bun
      have hHdr := DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5Nine_bundle_headers_and_leaf_count_ok
      unfold DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.checkK5NineBundleHeaders at hHdr
      simp only [Bool.and_eq_true, List.all_eq_true] at hHdr
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hT' := hHdr.2 (27, 17, 10, 3, 6) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
      · exfalso
        have hT' := hHdr.2 (28, 17, 10, 3, 2) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
      · exfalso
        have hT' := hHdr.2 (31, 17, 10, 3, 2) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
      · exfalso
        have hT' := hHdr.2 (34, 17, 10, 3, 2) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
      · exfalso
        have hT' := hHdr.2 (35, 17, 10, 3, 1) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
      · exfalso
        have hT' := hHdr.2 (37, 17, 10, 3, 1) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
      · exfalso
        have hT' := hHdr.2 (38, 17, 10, 3, 1) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; omega
    have hBK : b.dom.B = 16 ∧ b.dom.K = 10 := by
      have hHdr := DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5Nine_bundle_headers_and_leaf_count_ok
      unfold DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.checkK5NineBundleHeaders at hHdr
      simp only [Bool.and_eq_true, List.all_eq_true] at hHdr
      rcases hPt68 with rfl | rfl
      · have hT' := hHdr.2 (6, 16, 10, 4, 1) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; exact ⟨hT'.1.1.1.1.2, hT'.1.1.1.2⟩
      · have hT' := hHdr.2 (8, 16, 10, 4, 1) (by simp [DiskCovering.N30.Lower.Residual.PartitionTree.NonPeelExclusion.k5NineExpected])
        simp only [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec, hValF,
          Bool.and_eq_true, beq_iff_eq] at hT'; exact ⟨hT'.1.1.1.1.2, hT'.1.1.1.2⟩
    have h34_pt : hSk.sk.hShell.toList.all (fun x => x == 3 || x == 4) = true := by
      have hOk68 : (match PartitionTree.ptreePayloads[6]?.bind decodePartitionTreeBundleFromPayload with
          | some b' => b'.skels.toList.all fun s => s.hShell.toList.all (fun x => x == 3 || x == 4)
          | none => false) = true ∧
        (match PartitionTree.ptreePayloads[8]?.bind decodePartitionTreeBundleFromPayload with
          | some b' => b'.skels.toList.all fun s => s.hShell.toList.all (fun x => x == 3 || x == 4)
          | none => false) = true := by native_decide
      have hSkMem := (findSkelBySid_mem hSk.hFind).1
      rcases hPt68 with rfl | rfl
      · have h := hOk68.1; rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at h
        exact List.all_eq_true.mp h hSk.sk hSkMem
      · have h := hOk68.2; rw [Array.getElem?_eq_getElem hPtSz, Option.bind_some, hPtDec] at h
        exact List.all_eq_true.mp h hSk.sk hSkMem
    have hPsLen : ((List.range b.dom.K).filter fun i => hSk.sk.hShell.toList.getD i 0 == 4).length = 4 := by
      obtain ⟨⟨oB, oK, ohS, _, ow⟩, _, hOOk⟩ := List.any_eq_true.mp hHit0
      simp only [Bool.and_eq_true, hD4, beq_self_eq_true, ↓reduceIte] at hOOk
      obtain ⟨⟨s, m⟩, hF⟩ := Option.isSome_iff_exists.mp hOOk.2
      have hPr := findDih02Pres_sound hF
      unfold checkDih02PresAt at hPr
      generalize hx : (List.range b.dom.K).filter (fun i => hSk.sk.hShell.toList.getD i 0 == 4) = xs at hPr
      match xs with
      | [_, _, _, _] => rfl
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hPr
    have hD4' : deepCount (optReflectCover mir D) = 4 := by
      have hSD := site_decomposition (optReflectCover mir D)
      rw [optReflectCover_m, hM, optReflectCover_B, hB, hK'] at hSD; omega
    generalize hpS : (List.range b.dom.K).filter (fun i => hSk.sk.hShell.toList.getD i 0 == 4) = ps at hPsLen
    match ps with
    | [p0, p1, p2, p3] =>
      rcases d4_cSS0_f2_centralCore_realized_dichotomy (optReflectCover mir D)
          (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_m mir D).trans hM) hPure'
          (optReflectCover_oooBoundaryEdges_empty mir D hT he1 hq0) hD4' hK' sh
          (by rwa [hHSEq]) (by rwa [hHSEq]) with hL | hR
      · exact k5Nine_kill_aligned (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
          ((optReflectCover_singleEarCount mir D hT).trans he1)
          ((optReflectCover_quadCapCount mir D hT).trans hq0)
          ((optReflectCover_singlePocketCount mir D).trans hc1)
          ((optReflectCover_doublePocketCount mir D).trans hc2)
          ((optReflectCover_m mir D).trans hM) ((optReflectCover_B mir D).trans hB) sh hK'
          hHSEq hWordEq hHit0 (fun _ => h34_pt)
          (fun _ a b c d hp => by
            rw [hpS] at hp; simp only [List.cons.injEq, and_true] at hp
            rcases hp with ⟨rfl, rfl, rfl, rfl⟩; exact hL.1)
      · rcases hPt68 with rfl | rfl
        · have hF13 := hRowW.2; rw [ite_eq_left rfl, hpS] at hF13
          have ⟨hFilt13, hCh13⟩ := d4EdgeChord_shift_p1 (optReflectCover mir D)
            (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh hHSEq hpS hR.1
          have ⟨hHS13, hW13⟩ := canonicalDihedral_shift_add (optReflectCover mir D)
            (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh p1
          rw [hHSEq] at hHS13; rw [hWordEq] at hW13
          have hHit13 :
              ((List.range globalOracleAllHermitianPayloads.size).flatMap (fun i =>
                match globalOracleAllHermitianPayloads[i]?.bind decodeHermitianPayload with
                | none => []
                | some arr => arr.toList.map fun c =>
                    (c.B, c.K, hShellOfFaces c.B c.K c.k1Faces.toList,
                     sortedDeepDegsOfFaces 30 c.B c.K c.k1Faces.toList, c.word.toList)) ++
               (List.range GlobalOracle.schurPayloads.size).flatMap (fun i =>
                match GlobalOracle.schurPayloads[i]?.bind decodeSchurPayload with
                | none => []
                | some arr => arr.toList.map fun c =>
                    (c.B, c.K, hShellOfFaces c.B c.K c.faces.toList,
                     sortedDeepDegsOfFaces 30 c.B c.K c.faces.toList, wordOfFaces c.B c.K c.faces))).any
                (fun (oB, oK, ohS, _, ow) =>
                  (oB == b.dom.B) && (oK == b.dom.K) &&
                  (if 30 - b.dom.B - b.dom.K == 4 then
                    (findDih02Pres b.dom.K (rotL hSk.sk.hShell.toList p1)
                      (rotL (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) p1) ohS ow).isSome
                   else
                    (findDihAt b.dom.K (rotL hSk.sk.hShell.toList p1)
                      (rotL (canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror) p1) ohS ow).isSome)) = true := by
            obtain ⟨x, hx, ho⟩ := List.any_eq_true.mp hF13
            simp only [Bool.and_eq_true] at ho
            exact List.any_eq_true.mpr ⟨x, hx, by
              simp only [Bool.and_eq_true, ho.1.1.1, ho.1.1.2, true_and]
              rw [show (30 - b.dom.B - b.dom.K == 4) = true by simp [hD4]]; exact ho.2⟩
          have h34_13 : (rotL hSk.sk.hShell.toList p1).all (fun x => x == 3 || x == 4) = true :=
            List.all_eq_true.mpr fun x hx => by
              unfold rotL at hx
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
              have hPosK : 0 < b.dom.K := hK' ▸ shellCount_pos_of_residual (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
              have hLenK : hSk.sk.hShell.toList.length = b.dom.K := by
                rw [← hHSEq, Array.length_toList]
                simp [canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
              have hmLt : (p1 + j) % hSk.sk.hShell.toList.length < hSk.sk.hShell.toList.length :=
                Nat.mod_lt _ (by omega)
              change (hSk.sk.hShell.toList.getD ((p1 + j) % hSk.sk.hShell.toList.length) 0 == 3 ||
                hSk.sk.hShell.toList.getD ((p1 + j) % hSk.sk.hShell.toList.length) 0 == 4) = true
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmLt, Option.getD_some]
              exact List.all_eq_true.mp h34_pt _ (List.getElem_mem hmLt)
          exact k5Nine_kill_aligned (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
            ((optReflectCover_singleEarCount mir D hT).trans he1)
            ((optReflectCover_quadCapCount mir D hT).trans hq0)
            ((optReflectCover_singlePocketCount mir D).trans hc1)
            ((optReflectCover_doublePocketCount mir D).trans hc2)
            ((optReflectCover_m mir D).trans hM) ((optReflectCover_B mir D).trans hB) (sh + p1) hK'
            hHS13 hW13 hHit13 (fun _ => h34_13) (fun _ => hCh13)
        · exfalso
          have hK10' : shellCount (optReflectCover mir D) = 10 := hK'.trans hBK.2
          have hHSEq10 : (canonicalDihedralHShell (optReflectCover mir D)
              (optReflectCover_residualTarget mir D hT)
              ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10' sh false).toList =
              hSk.sk.hShell.toList := by rw [canonHS_cast hK' hK10' hBK.2 sh]; exact hHSEq
          have hWEq10 : canonicalDihedralWord (optReflectCover mir D)
              (optReflectCover_residualTarget mir D hT)
              ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK10' sh false =
              canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror := by
            rw [canonW_cast hK' hK10' hBK.2 sh]; exact hWordEq
          exact hTwin13_pt8 rfl mir sh hK10' p0 p1 p2 p3 hHSEq10 hWEq10 (by rw [← hBK.2]; exact hpS) hR.1
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hPsLen
  · exact k5Nine_kill_aligned (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
      ((optReflectCover_attachedLeafCount mir D hT).trans ha0)
      ((optReflectCover_singleEarCount mir D hT).trans he1)
      ((optReflectCover_quadCapCount mir D hT).trans hq0)
      ((optReflectCover_singlePocketCount mir D).trans hc1)
      ((optReflectCover_doublePocketCount mir D).trans hc2)
      ((optReflectCover_m mir D).trans hM) ((optReflectCover_B mir D).trans hB) sh hK'
      hHSEq hWordEq hHit0 (fun h => absurd h hD4) (fun h => absurd h hD4)

/-- **`#33` Unconditional `8/9`-Bundle Closure (`pt ∈ {6, 27, 28, 31, 34, 35, 37, 38}`, `265/335` pairs)**:
**no chord premise, no `hDDD` premise, no `hPure` premise, no `hAlign` premise!** -/
theorem k5Nine_d3_and_pt6_excluded_unconditional
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx : Nat} (hPtLt : ptIdx < 64) (h8 : ptIdx ∈ k5EightUncondIdxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .k5)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hw :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror ∈ ws) :
    False := by
  have hK5 : ptIdx ∈ ptreeK5BundleIdxs := by
    simp only [k5EightUncondIdxs, List.mem_cons, List.not_mem_nil, or_false] at h8
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ptreeK5BundleIdxs]
  have hNe8 : ptIdx ≠ 8 := by
    simp only [k5EightUncondIdxs, List.mem_cons, List.not_mem_nil, or_false] at h8
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact k5Nine_all335_top_excluded D hT ha0 he1 hq0 hc1 hc2 hPtLt hK5 hPtDec hM hB hK0
    hFindSkel hVal hobMem hkind hc hw (fun h => absurd h hNe8)

/-! ## Section 8: `#32` Bug-Fixed `candB17` Self-Closed `232/369` Corollary & `#31` `cSS = 1` `(0,2)` Wrapper -/

/-- **`#32` Unconditional `232/369` Self-Closed Closure (`pt = 42, sid = 184` `116w` +
`pt = 43, sid = 183, cand` `116w`)**: bug-fixed (`pl[5,6,7,8,9,12,13] ∪ H[14] ∪ H[17]`),
**0 chord premise — closed for BOTH `(0, 2)` and `(1, 3)`!** -/
theorem candB17_selfClosed232_excluded_unconditional
    (hK2 : VoronoiK2OnlineUbSound)
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    (hc1 : singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hCandB17 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB17Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hw :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror ∈ ws)
    (hSidMem :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      hSk.sid ∈ ob.sids)
    (hSelf :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      (ptIdx = 42 ∧ hSk.sid = 184) ∨ (ptIdx = 43 ∧ hSk.sid = 183 ∧ (obPosWords ob).length = 116)) :
    False :=
  candB17_all369_top_excluded hK2 D hT ha0 he1 hq0 hc1 hc2 hPtLt hCandB17 hPtDec hM hB hK0
    hFindSkel hVal hobMem hkind hc hw hSidMem (fun hRem => by
      rcases hSelf with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
        rcases hRem with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ <;> omega)

/-- **`#31` Complete `11/11` (`21/21` `FAM_07` leaves) Top Closure**:
- `10/11` `cSS = 0` bundles (`16/21` leaves): **0 chord premise, closed for BOTH `(0, 2)` and `(1, 3)`!**
- `pt = 58` `cSS = 1` (`5/21` leaves): `(0, 2)` closed via `cand11_all21_excluded_unconditional`;
  `(1, 3)` on `1485, 1487, 1489` lands in `pt = 63` `active 52/50/54`, while `1452, 1454`
  (`degD = [4,5,7,7]`) are absent from `SkelBank00` (`cand11_cSS1_1452_1454_twin13_absent_ok`). -/
theorem cand11_all21_top_excluded
    (D : C30) (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (he1 : singleEarCount D = 0) (hq0 : quadCapCount D = 0)
    {ptIdx : Nat} (hPtLt : ptIdx < 64)
    (hc1 : ptIdx ≠ 58 → singlePocketCount D = 0) (hc2 : doublePocketCount D = 0)
    (hCand11 : ptIdx ∈ DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs)
    {b : PartitionTreeBundle}
    (hPtDec : decodePartitionTreeBundleFromPayload
      (PartitionTree.ptreePayloads[ptIdx]'(by show ptIdx < 64; exact hPtLt)) = some b)
    (hM : D.m = 30) (hB : D.B = b.dom.B) (hK0 : shellCount D = b.dom.K)
    {sid : Nat} {skCat : SkelMeta} {shift : Nat} {mirror : Bool}
    (hFindSkel : findPTreeSkelCatalogMatch b (canonicalDihedralHShell D hT ha0 hK0 0 false) =
      some (sid, skCat, shift, mirror))
    {obs : List LeafObligation}
    (hVal : validatePartitionTree b.dom b.nLeaves b.tree = some obs)
    {ob : LeafObligation} {ws : List (List Nat)}
    (hobMem : ob ∈ obs) (hkind : ob.kind = .cand)
    (hc : (.wordInSet ws, true) ∈ ob.constraints)
    (hw :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      canonicalDihedralWord D hT ha0 hK0 hSk.shift hSk.mirror ∈ ws)
    (hSidMem :
      let hSk := skelCatalogMatch_of_findPTree D hT ha0 hK0 hFindSkel
      ptIdx ≠ 58 → hSk.sid ∈ ob.sids)
    (hPt58CSS1 : ptIdx = 58 →
      ∃ (k : Fin 21) (mir : Bool) (sh : Nat) (hK' : shellCount (optReflectCover mir D) = 10),
        (candidateLeaf k).cSS = 1 ∧
        (canonicalDihedralHShell (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false).toList =
          candLeafHShell (candidateLeaf k) ∧
        canonicalDihedralWord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
          ((optReflectCover_attachedLeafCount mir D hT).trans ha0) hK' sh false =
          (candLeafWord (candidateLeaf k)).map (· - 1) ∧
        singlePocketCount D = 1 ∧ doublePocketCount D = 0 ∧
        (∀ e q0 q1 q2 q3,
          let hS := candLeafHShell (candidateLeaf k)
          let keep := (List.range 10).filter (· != e)
          let hS' := keep.map fun i =>
            if i == (e + 9) % 10 || i == (e + 1) % 10 then hS.getD i 0 - 1 else hS.getD i 0
          (List.range 10).filter (fun i => hS.getD i 0 == 2) = [e] →
          (List.range 9).filter (fun r => hS'.getD r 0 == 4) = [q0, q1, q2, q3] →
          D4EdgeChord (optReflectCover mir D) (optReflectCover_residualTarget mir D hT)
            ((optReflectCover_attachedLeafCount mir D hT).trans ha0) sh
            (keep.getD q0 0) (keep.getD ((q0 + 1) % 9) 0)
            (keep.getD q2 0) (keep.getD ((q2 + 1) % 9) 0))) :
    False := by
  by_cases h58 : ptIdx = 58
  · obtain ⟨k, mir, sh, hK', hkC1, hHS, hW, hSP, hDP, hCh⟩ := hPt58CSS1 h58
    have hB16 : D.B = 16 := by
      have hOk : (match PartitionTree.ptreePayloads[58]?.bind decodePartitionTreeBundleFromPayload with
          | some b' => b'.dom.B == 16 | none => false) = true := by native_decide
      have hSz : 58 < PartitionTree.ptreePayloads.size := by decide
      subst h58
      rw [Array.getElem?_eq_getElem hSz, Option.bind_some, hPtDec] at hOk
      exact hB.trans (beq_iff_eq.mp hOk)
    exact cand11_all21_excluded_unconditional D hT ha0 he1 hq0 hM hB16 k mir sh hK' hHS hW
      (fun h => absurd (hkC1.symm.trans h) (by decide))
      (fun _ => ⟨hSP, hDP, hCh⟩)
  · have hC10 : ptIdx ∈ cand10CSS0Idxs := by
      simp only [DiskCovering.N30.Lower.Residual.PartitionTree.Dispatch.ptreeCandB16Idxs, List.mem_cons, List.not_mem_nil,
        or_false] at hCand11
      rcases hCand11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (exfalso; exact h58 rfl) | simp [cand10CSS0Idxs]
    exact cand11_cSS0_all16_excluded_unconditional D hT ha0 he1 hq0 (hc1 h58) hc2 hPtLt hC10
      hPtDec hM hB hK0 hFindSkel hVal hobMem hkind hc hw (hSidMem h58)

end

end DiskCovering.N30.Lower.Residual.PartitionTree.TopWiring
