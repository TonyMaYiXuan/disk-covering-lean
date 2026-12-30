module

public import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
public meta import DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
Higher-`d` (`d = 4, 5`) `k3Tree` skeleton-catalog alignment layer on top of
`PartitionTree.SkeletonExtract`:

1. **Exact Non-Crossing Outerplanar Walk Classification (`d = 4, 5`) & Enumerators**:
   - `searchNCWalks`, `isRotRelabelOfSome`, kernel-verified (`decide +kernel`) completeness
     for ALL `d = 4` (`f ∈ {0, 1, 2}`, `4` walks) and `d = 5` (`f ∈ {0, 1, 2, 3}`, `9` walks,
     `10` graph-diagonals) non-crossing outerplanar boundary walks.
   - `enumD4Clean`, `enumD4F1Clean`, `enumD4F2Clean`, `enumD5Clean` with exact `ddsV`
     `Nodup`, cyclic shell-neighbor counts, `noAdj44` (`lemma_2B`), and `no477` filters.
   - `9` single-pass `native_decide` catalog checks covering `md[25]` (`bh`/`z`), `md[70]`
     (`bh`/`z`), `md[28]` (`bh`/`z`), `md[26]` (`f = 1`, `f = 2`), and `md[71]` (`f = 2`)
     with `0` missing canonical `hShell` profiles.
2. **Unconditional `D → (W, pos, g)` Walk Extraction & `ZMod 2` Non-Crossing Proof**:
   - Proves `ddsV_nodup`, `ddsF_dir_eq` (CW deep-edge orientation matching `directed_edge_unique`),
     `cycle_walk_noncrossing` (via `exists_filling_of_simple_cycle` +
     `interior_cycle_filling_no_untouched_shell`, zero Jordan curve!), and exact `deepDddCount`
     classification for `f = 0, 1, 2, 3` (`d = 4, 5`).
   - Proves `d4_clean_hShell_mem_enumD4`, `d5_clean_hShell_mem_enumD5`, and general-`d`
     `d4_ear1_hShell_mem_addOneEar` (contracting the unique `c1 = 1` pure-shell ear vertex).
3. **Disambiguation-Safe Full-Catalog `sid` Witness & `k3TreeHigherDCatalog_of_earDegBounds`**:
   - Exports `matchingSidsByHShell` (sound & complete: returns ALL `(sid, sk, sh, mir)` with
     `sid ∈ b.dom.sids` matching `hPhys` up to dihedral symmetry, avoiding any `canonHShell`
     collision ambiguity on `d = 4, 5`!) and `ptreeFullSidWitness_of_canon_mem`.
   - Unconditionally discharges `md[25]`, `md[70]`, and `md[28]` (`3/5` higher-`d` cells,
     `6/11` sub-boxes; making `8/10` `k3Tree` cells unconditional together with
     `PartitionTree.SkeletonExtract`!).
   - Parameterizes ONLY the genuine `FlowDuality`-slice degree bounds `K3HigherDEarDegBounds`
     (`md[26]` `f = 1`: `d ∈ [5, 6]` from `fd[129]`; `md[26]` `f = 2`: `d ∈ [4, 7] ∧ ¬(4,7,7)`
     from `fd[133,161]`; `md[71]` `f = 2`: `d ∈ [4, 6]` from `fd[132]`), exporting
     `k3TreeHigherDCatalog_of_earDegBounds` and `k3TreeCatalogAlignment_full`.
-/

namespace DiskCovering.N30.Lower.Residual.PartitionTree.HigherDCatalog

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle directedEdges directed_edge_unique directed_edge_owners)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
  (SimpleCycle exists_simpleCycle finRotate_val outgoing incoming)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (positive_no_reverse)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessTables
open DiskCovering.N30.Lower.Residual.CyclicDP.GeometryAdapter
open DiskCovering.N30.Lower.Residual.PartitionTree.SkeletonExtract
open DiskCovering.N30.Lower.Residual.Bridges.AuxNative
  (PartitionTreeBundle decodePartitionTreeBundleFromPayload)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount adjacent_of_face interior_degree_ge_four interior_edge_second_face_of_mem)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (ShellSites DeepSites BoundarySites incidentFaces siteDegree deepDegree
   shellNeighborDegree deepShellSites pureShellSites singlePocketCount doublePocketCount
   singleEarCount quadCapCount attachedLeafCount oooBoundaryEdges
   disjoint_shell_deep disjoint_boundary_shell ShellSites_subset_interior DeepSites_subset_interior
   ShellSites_card DeepSites_card deep_site_degree_split)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization (ddsFaces dssFaces)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (deepDdsCount deepDddCount deepBranchCount deep_dss_run_n2_n3_on_cover
   deepVoronoiEdges deep_edge_face_double_count dddFaces_card_eq_dddFaceCount)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
  (DeepGraphConnected deep_euler_of_connected deepRingEdges deepRingEdges_mem_iff
   DeepRingStarData deepRingEdges_star_data deepRingEdges_balanced_nonempty
   deepRingEdges_cycle_covers_all)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (exists_filling_of_simple_cycle interior_cycle_filling_no_untouched_shell)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (extractCentralPatchData shellRing centralFaces centralFaces_card_eq
   ssoFaces clean_face_partition)
open DiskCovering.N30.Lower.Residual.Frontend.Realization (unconditional_b16_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (deepGraphConnected_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover)
open DiskCovering.N30.Lower.Residual.CyclicDP.WitnessConstruction
  (checkHShellDihedralEq domainPoint_mem_props findSkelBySid)
open DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring
  (attachedLeafCount_zero_of_domainBox oooBoundaryEdges_empty_of_counts_zero)
open DiskCovering.N30.Lower.Residual.CyclicDP.SkeletonMatch (checkPTreeCatalogCoversHShell)

@[expose] public section

/-! ### Section 1: Non-Crossing Outerplanar Walk Classification & Higher-`d` Enumerators -/

/-- Exact crossing predicate on a cyclic sequence `W`: `∃ t1 < t2 < t3 < t4` with
`W[t1] = W[t3] ≠ W[t2] = W[t4]`. -/
def hasCrossingList (W : List Nat) : Bool :=
  let s := W.length
  (List.range s).any fun t1 =>
    let a := W.getD t1 0
    (List.range s).any fun t2 =>
      t1 < t2 && W.getD t2 0 != a &&
      (List.range s).any fun t3 =>
        t2 < t3 && W.getD t3 0 == a &&
        (List.range s).any fun t4 =>
          t3 < t4 && W.getD t4 0 == W.getD t2 0

/-- Directed edge list `[(W[t], W[(t+1)%s])]` of a closed walk `W`. -/
def walkDirEdges (W : List Nat) : List (Nat × Nat) :=
  let s := W.length
  (List.range s).map fun t => (W.getD t 0, W.getD ((t + 1) % s) 0)

/-- Number of one-way directed edges `(u, v)` in `W` whose reverse `(v, u)` is absent. -/
def onewayCount (W : List Nat) : Nat :=
  let es := walkDirEdges W
  (es.filter fun (u, v) => !es.contains (v, u)).length

/-- Necessary one-way-edge count condition for `f` `ddd` faces on a closed walk. -/
def validOnewayForF (f : Nat) (W : List Nat) : Bool :=
  let ow := onewayCount W
  if f == 0 then ow == 0 else decide (3 ≤ ow)

/-- First-appearance relabeling DFS enumerating ALL normalized non-crossing closed walks
of length `s` on `d` vertices with distinct directed edges and no self-loops. -/
def searchNCWalksAux (d s : Nat) : Nat → Nat → List (Nat × Nat) → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | fuel + 1, maxV, used, W =>
    if W.length == s then
      let u := W.getD (s - 1) 0
      if u != 0 && !used.contains (u, 0) && maxV + 1 == d && !hasCrossingList W then
        [W]
      else []
    else
      let u := W.getD (W.length - 1) 0
      let lim := min d (maxV + 2)
      (List.range lim).flatMap fun v =>
        if v != u && !used.contains (u, v) then
          let W' := W ++ [v]
          if !hasCrossingList W' then
            searchNCWalksAux d s fuel (max maxV v) ((u, v) :: used) W'
          else []
        else []

def searchNCWalks (d s : Nat) : List (List Nat) :=
  if s == 0 then [] else searchNCWalksAux d s s 0 [] [0]

/-- Relabel a list of vertices in `{0..d-1}` by first appearance. -/
def firstAppearMapAux : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc =>
    if acc.contains x then firstAppearMapAux xs acc else firstAppearMapAux xs (acc ++ [x])

/-- Check whether `W` (shifted cyclically by `sh` and relabeled by first appearance) equals `T`. -/
def isRotRelabelMatch (W T : List Nat) (sh : Nat) : Bool :=
  let rot := W.drop sh ++ W.take sh
  let mp := firstAppearMapAux rot []
  let rel := rot.map fun x => mp.idxOf x
  rel == T

def isRotRelabelOfSome (W : List Nat) (ts : List (List Nat)) : Bool :=
  (List.range W.length).any fun sh => ts.any fun T => isRotRelabelMatch W T sh

/-- Canonical non-crossing boundary walk templates for `d = 4` (`f = 0, 1, 2`). -/
def d4WalkTemplates : Nat → List (List Nat)
  | 0 => [[0, 1, 0, 2, 0, 3], [0, 1, 0, 2, 3, 2]]
  | 1 => [[0, 1, 0, 2, 3]]
  | 2 => [[0, 1, 2, 3]]
  | _ => []

/-- Canonical non-crossing boundary walk templates for `d = 5` (`f = 0, 1, 2, 3`). -/
def d5WalkTemplates : Nat → List (List Nat)
  | 0 => [[0, 1, 0, 2, 0, 3, 0, 4], [0, 1, 0, 2, 0, 3, 4, 3], [0, 1, 0, 2, 3, 4, 3, 2]]
  | 1 => [[0, 1, 0, 2, 0, 3, 4], [0, 1, 0, 2, 3, 2, 4], [0, 1, 0, 2, 3, 4, 2]]
  | 2 => [[0, 1, 0, 2, 3, 4], [0, 1, 2, 0, 3, 4]]
  | 3 => [[0, 1, 2, 3, 4]]
  | _ => []

theorem d4_ncwalks_f0_ok :
    (searchNCWalks 4 6).all (fun W => !validOnewayForF 0 W || isRotRelabelOfSome W (d4WalkTemplates 0)) = true := by
  decide +kernel

theorem d4_ncwalks_f1_ok :
    (searchNCWalks 4 5).all (fun W => !validOnewayForF 1 W || isRotRelabelOfSome W (d4WalkTemplates 1)) = true := by
  decide +kernel

theorem d4_ncwalks_f2_ok :
    (searchNCWalks 4 4).all (fun W => !validOnewayForF 2 W || isRotRelabelOfSome W (d4WalkTemplates 2)) = true := by
  decide +kernel

theorem d5_ncwalks_f0_ok :
    (searchNCWalks 5 8).all (fun W => !validOnewayForF 0 W || isRotRelabelOfSome W (d5WalkTemplates 0)) = true := by
  decide +kernel

theorem d5_ncwalks_f1_ok :
    (searchNCWalks 5 7).all (fun W => !validOnewayForF 1 W || isRotRelabelOfSome W (d5WalkTemplates 1)) = true := by
  decide +kernel

theorem d5_ncwalks_f2_ok :
    (searchNCWalks 5 6).all (fun W => !validOnewayForF 2 W || isRotRelabelOfSome W (d5WalkTemplates 2)) = true := by
  decide +kernel

theorem d5_ncwalks_f3_ok :
    (searchNCWalks 5 5).all (fun W => !validOnewayForF 3 W || isRotRelabelOfSome W (d5WalkTemplates 3)) = true := by
  decide +kernel

/-- Pure functional position array for a composition `g` modulo `K`. -/
def compPos (g : List Nat) (K t : Nat) : Nat := (g.take t).sum % K

/-- Pure functional cyclic run-`Nodup` check: for every maximal contiguous run of `0`-gaps
between positive gaps, the vertices visited in that run are pairwise distinct. -/
def compRunNodup (W g : List Nat) (t0 : Nat) : Bool :=
  let s := W.length
  ((List.range s).foldl (fun (st : Bool × List Nat) off =>
    let t := (t0 + off) % s
    let v := W.getD ((t + 1) % s) 0
    let ok := st.1 && !st.2.contains v
    let run := if 0 < g.getD t 0 && off + 1 < s then [v] else v :: st.2
    (ok, run)) (true, [W.getD t0 0])).1

/-- Pure functional shell-neighbor predicate: shell index `i < K` sees deep vertex `z`
iff some step `t` has `pos[t] = i` with `z ∈ {W[t], W[(t+1)%s]}`, or `i` lies strictly
between `pos[t]` and `pos[t] + g[t]` with `W[(t+1)%s] = z`. -/
def compShellSees (W g : List Nat) (K z i : Nat) : Bool :=
  let s := W.length
  (List.range s).any fun t =>
    let pt := compPos g K t
    let gt := g.getD t 0
    let u := W.getD t 0
    let v := W.getD ((t + 1) % s) 0
    (pt == i && (u == z || v == z)) ||
    (v == z && (List.range gt).any fun step => 0 < step && (pt + step) % K == i)

/-- Pure functional `hShell` array for a composition `g` modulo `K`. -/
def compHArray (g : List Nat) (K : Nat) : Array Nat :=
  (List.range g.length).foldl (fun a t =>
    let i := compPos g K t
    a.set! i (a.getD i 0 + 1)) (Array.replicate K 3)

/-- Evaluate one `(W, g)` composition of `K` into `W.length` non-negative gaps:
checks cyclic run-`Nodup` on `ddsV`, exact shell-neighbor degree bounds `[dMin, dMax]`,
optional `noAdj44` (`lemma_2B`), and optional `no477` (`md[26] f = 2`), returning
`some (canonHShell hShell)` when valid. -/
def evalWalkComp (d : Nat) (W dInt : List Nat) (edges : List (Nat × Nat))
    (K dMin dMax : Nat) (noAdj44 no477 : Bool) (g : List Nat) : Option (List Nat) :=
  let s := W.length
  match (List.range s).find? fun t => 0 < g.getD ((t + s - 1) % s) 0 with
  | none => none
  | some t0 =>
    if !compRunNodup W g t0 then none
    else
      let degs : List Nat := (List.range d).map fun z =>
        dInt.getD z 0 + ((List.range K).filter (compShellSees W g K z)).length
      if !degs.all (fun dg => decide (dMin ≤ dg ∧ dg ≤ dMax)) then none
      else if noAdj44 && edges.any (fun (u, v) => degs.getD u 0 == 4 && degs.getD v 0 == 4) then none
      else if no477 && (degs.count 4 ≥ 1 && degs.count 7 ≥ 2) then none
      else some (canonHShell (compHArray g K))

/-- Enumerate all compositions of `rem` into `k` non-negative integers. -/
def compositions : Nat → Nat → List (List Nat)
  | 0, _ => []
  | 1, rem => [[rem]]
  | k + 1, rem =>
    (List.range (rem + 1)).flatMap fun x =>
      (compositions k (rem - x)).map fun rest => x :: rest

/-- Enumerate all canonical `hShell` profiles for one graph specification
`(W, dInt, edges)`. -/
def enumWalkHShells (d : Nat) (W dInt : List Nat) (edges : List (Nat × Nat))
    (K dMin dMax : Nat) (noAdj44 no477 : Bool) : List (List Nat) :=
  ((compositions W.length K).filterMap (evalWalkComp d W dInt edges K dMin dMax noAdj44 no477)).eraseDups

/-- `(W, dInt, edges)` specifications for ALL `d = 4` graphs (`f = 0, 1, 2`). -/
def d4Specs (f : Nat) : List (List Nat × List Nat × List (Nat × Nat)) :=
  match f with
  | 0 => [
      ([0, 1, 0, 2, 0, 3], [3, 1, 1, 1], [(0, 1), (0, 2), (0, 3)]),
      ([0, 1, 0, 2, 3, 2], [2, 1, 2, 1], [(0, 1), (0, 2), (2, 3)])
    ]
  | 1 => [([0, 1, 0, 2, 3], [3, 1, 2, 2], [(0, 1), (0, 2), (0, 3), (2, 3)])]
  | 2 => [([0, 1, 2, 3], [3, 2, 3, 2], [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)])]
  | _ => []

/-- `(W, dInt, edges)` specifications for ALL `d = 5` graphs (`f = 0, 1, 2, 3`). -/
def d5Specs (f : Nat) : List (List Nat × List Nat × List (Nat × Nat)) :=
  match f with
  | 0 => [
      ([0, 1, 0, 2, 0, 3, 0, 4], [4, 1, 1, 1, 1], [(0, 1), (0, 2), (0, 3), (0, 4)]),
      ([0, 1, 0, 2, 0, 3, 4, 3], [3, 1, 1, 2, 1], [(0, 1), (0, 2), (0, 3), (3, 4)]),
      ([0, 1, 0, 2, 3, 4, 3, 2], [2, 1, 2, 2, 1], [(0, 1), (0, 2), (2, 3), (3, 4)])
    ]
  | 1 => [
      ([0, 1, 0, 2, 0, 3, 4], [4, 1, 1, 2, 2], [(0, 1), (0, 2), (0, 3), (0, 4), (3, 4)]),
      ([0, 1, 0, 2, 3, 2, 4], [3, 1, 3, 1, 2], [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4)]),
      ([0, 1, 0, 2, 3, 4, 2], [3, 1, 3, 2, 2], [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4)])
    ]
  | 2 => [
      ([0, 1, 0, 2, 3, 4], [4, 1, 2, 3, 2], [(0, 1), (0, 2), (0, 3), (0, 4), (2, 3), (3, 4)]),
      ([0, 1, 0, 2, 3, 4], [3, 1, 3, 2, 3], [(0, 1), (0, 2), (0, 4), (2, 3), (2, 4), (3, 4)]),
      ([0, 1, 2, 0, 3, 4], [4, 2, 2, 2, 2], [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])
    ]
  | 3 => [
      ([0, 1, 2, 3, 4], [4, 2, 3, 3, 2], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)])
    ]
  | _ => []

def enumD4ByF (f K dMin dMax : Nat) (noAdj44 no477 : Bool := false) : List (List Nat) :=
  ((d4Specs f).flatMap fun (W, dInt, es) =>
    enumWalkHShells 4 W dInt es K dMin dMax noAdj44 no477).eraseDups

def enumD4Clean (K dMin dMax : Nat) : List (List Nat) :=
  (enumD4ByF 0 K dMin dMax ++ enumD4ByF 1 K dMin dMax ++ enumD4ByF 2 K dMin dMax).eraseDups

def enumD5ByF (f K dMin dMax : Nat) (noAdj44 : Bool := true) : List (List Nat) :=
  ((d5Specs f).flatMap fun (W, dInt, es) =>
    enumWalkHShells 5 W dInt es K dMin dMax noAdj44 false).eraseDups

def enumD5Clean (K dMin dMax : Nat) (noAdj44 : Bool := true) : List (List Nat) :=
  (enumD5ByF 0 K dMin dMax noAdj44 ++ enumD5ByF 1 K dMin dMax noAdj44 ++
   enumD5ByF 2 K dMin dMax noAdj44 ++ enumD5ByF 3 K dMin dMax noAdj44).eraseDups

/-! #### Verified Single-Pass Real-Catalog Exactness Checks (`9` checks, `0` missing!) -/

theorem md25_bh_catalog_covers_enumD4_ok :
    checkPTreeGroupCoversCanonList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      (enumD4Clean 10 4 9) = true := by native_decide

theorem md25_z_catalog_covers_enumD4_ok :
    checkPTreeGroupCoversCanonList [12, 13, 14, 15, 16, 17, 18, 19]
      (enumD4Clean 10 4 9) = true := by native_decide

theorem md70_bh_catalog_covers_enumD4_ok :
    checkPTreeGroupCoversCanonList [39, 40, 41, 42, 43]
      (enumD4Clean 9 4 9) = true := by native_decide

theorem md70_z_catalog_covers_enumD4_ok :
    checkPTreeGroupCoversCanonList [44, 45, 46]
      (enumD4Clean 9 4 9) = true := by native_decide

theorem md28_bh_catalog_covers_enumD5_ok :
    checkPTreeGroupCoversCanonList [24] (enumD5Clean 9 4 9 true) = true := by native_decide

theorem md28_z_catalog_covers_enumD5_ok :
    checkPTreeGroupCoversCanonList [25] (enumD5Clean 9 4 9 true) = true := by native_decide

theorem md26_f1_catalog_covers_enumD4F1Ear_ok :
    checkPTreeGroupCoversCanonList [57]
      (addOneEarHShell (enumD4ByF 1 9 5 6 false false)) = true := by native_decide

theorem md26_f2_catalog_covers_enumD4F2Ear_ok :
    checkPTreeGroupCoversCanonList [63, 58]
      (addOneEarHShell (enumD4ByF 2 9 4 7 false true)) = true := by native_decide

theorem md71_f2_catalog_covers_enumD4F2Ear_ok :
    checkPTreeGroupCoversCanonList [59, 60]
      (addOneEarHShell (enumD4ByF 2 8 4 6 false false)) = true := by native_decide

/-! ### Section 2: Walk Completeness & `D → (W, pos, g)` Cycle Extraction -/

private theorem getD_eq_getElem_of_lt {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  simp [List.getD, hi]

private theorem getD0_eq {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = xs[i]'hi := by
  simp [List.getD, hi]

private theorem searchNCWalksAux_complete {d s : Nat} (hd : 0 < d) :
    ∀ (fuel maxV : Nat) (used : List (Nat × Nat)) (W : List Nat),
      W.length ≤ s → s - W.length < fuel → 0 < W.length →
      W.getD 0 0 = 0 →
      (∀ x ∈ W, x < d) →
      (∃ i < W.length, W.getD i 0 = maxV) →
      (∀ i < W.length, W.getD i 0 ≤ maxV) →
      (∀ i, i + 1 < W.length → W.getD i 0 ≠ W.getD (i + 1) 0) →
      (∀ i, i + 1 < W.length → (W.getD i 0, W.getD (i + 1) 0) ∈ used) →
      (∀ e ∈ used, ∃ i, i + 1 < W.length ∧ e = (W.getD i 0, W.getD (i + 1) 0)) →
      ∀ (tail : List Nat),
        let full := W ++ tail
        full.length = s →
        (∀ x ∈ full, x < d) →
        (∀ v < d, v ∈ full) →
        (∀ i, i + 1 < s → full.getD i 0 ≠ full.getD (i + 1) 0) →
        full.getD (s - 1) 0 ≠ 0 →
        (walkDirEdges full).Nodup →
        hasCrossingList full = false →
        (∀ i < tail.length, tail.getD i 0 ≤ max maxV ((tail.take i).foldl max 0) + 1) →
        (∀ i < tail.length, (full.getD (W.length + i - 1) 0, tail.getD i 0) ∉ used) →
        full ∈ searchNCWalksAux d s fuel maxV used W := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro maxV used W hLe hFuel hPos hW0 hWLt hWMaxEx hWMax hWNe hWUsed hUsedSub tail full hLen hFullLt hSurj hNe hLastNe hDirNd hNoCross hFirstApp hFresh
    cases tail with
    | nil =>
      have hWL : W.length = s := by simpa [full] using hLen
      have hEq : full = W := by simp [full]
      rw [hEq] at hSurj hLastNe hDirNd hNoCross
      have hMaxEq : maxV + 1 = d := by
        obtain ⟨im, him, hEqm⟩ := hWMaxEx
        have hlt : maxV < d := hEqm ▸ hWLt (W.getD im 0) (by
          rw [getD0_eq him]; exact List.getElem_mem him)
        obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem (hSurj (d - 1) (by omega))
        have h1 := hWMax j hj
        have h2 : W.getD j 0 = d - 1 := by rw [getD0_eq hj, hjEq]
        omega
      have hNotIn : !used.contains (W.getD (s - 1) 0, 0) = true := by
        have hNM : (W.getD (s - 1) 0, 0) ∉ used := fun hM => by
          obtain ⟨i, hi, hEi⟩ := hUsedSub _ hM
          have hiL : i < (walkDirEdges W).length := by simp [walkDirEdges, hWL]; omega
          have hsL : s - 1 < (walkDirEdges W).length := by simp [walkDirEdges, hWL]; omega
          have hE1 : (walkDirEdges W)[i]'hiL = (W.getD i 0, W.getD (i + 1) 0) := by
            simp [walkDirEdges, List.getD, hWL, Nat.mod_eq_of_lt (by omega : i + 1 < s)]
          have hE2 : (walkDirEdges W)[s - 1]'hsL = (W.getD (s - 1) 0, 0) := by
            have hmod : (s - 1 + 1) % s = 0 := by rw [show s - 1 + 1 = s by omega, Nat.mod_self]
            have h0' : W[0]?.getD 0 = 0 := by simpa [List.getD] using hW0
            simp [walkDirEdges, List.getD, hWL, hmod, h0']
          have hF : (⟨i, hiL⟩ : Fin (walkDirEdges W).length) = ⟨s - 1, hsL⟩ :=
            List.nodup_iff_injective_getElem.mp hDirNd (a₁ := ⟨i, hiL⟩) (a₂ := ⟨s - 1, hsL⟩)
              (hE1.trans (hEi.symm.trans hE2.symm))
          have := congrArg Fin.val hF; dsimp at this; omega
        rw [Bool.not_eq_true', Bool.eq_false_iff]; intro h; exact hNM (List.contains_iff_mem.mp h)
      have hB1 : (W.getD (s - 1) 0 != 0) = true := by rw [bne_iff_ne]; exact hLastNe
      have hB3 : (maxV + 1 == d) = true := by rw [beq_iff_eq]; exact hMaxEq
      have hB4 : (!hasCrossingList W) = true := by rw [hNoCross]; rfl
      rw [hEq]
      simp only [searchNCWalksAux, hWL, beq_self_eq_true, ↓reduceIte, hB1, hB3, hB4,
        Bool.true_and, Bool.and_true]
      rw [ite_eq_left (by exact hNotIn)]
      simp
    | cons v rest =>
      simp only [searchNCWalksAux]
      have hWltS : W.length < s := by
        have : W.length + (v :: rest).length = s := by simpa [full, List.length_append] using hLen
        simp at this; omega
      rw [beq_false_of_ne (Nat.ne_of_lt hWltS)]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr (by
        have h1 := hFullLt v (by simp [full]); have h2 := hFirstApp 0 (by simp); simp at h2; omega), ?_⟩
      have hltW : W.length - 1 < W.length := by omega
      have huEq : W.getD (W.length - 1) 0 = full.getD (W.length - 1) 0 := by
        rw [getD0_eq hltW, getD0_eq (by omega)]
        simp [full, List.getElem_append_left hltW]
      have hfv : full.getD (W.length - 1 + 1) 0 = v := by
        rw [show W.length - 1 + 1 = W.length by omega, getD0_eq (by omega)]; simp [full]
      have hneUV : v ≠ W.getD (W.length - 1) 0 := by
        rw [huEq]; exact (hfv ▸ hNe (W.length - 1) (by omega)).symm
      have hnotU : (!used.contains (W.getD (W.length - 1) 0, v)) = true := by
        have hf := hFresh 0 (by simp); simp only [Nat.add_zero, List.getD_cons_zero] at hf
        rw [huEq, Bool.not_eq_true', Bool.eq_false_iff]; intro h; exact hf (List.contains_iff_mem.mp h)
      have hNoCr' : !hasCrossingList (W ++ [v]) = true := by
        cases hCr : hasCrossingList (W ++ [v]) with
        | false => rfl
        | true =>
          exfalso
          unfold hasCrossingList at hCr
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hCr
          obtain ⟨t1, ht1, t2, ht2, ⟨h12, hne21⟩, t3, ht3, ⟨h23, h31⟩, t4, ht4, h34, h42⟩ := hCr
          have hG (t : Nat) (ht : t < (W ++ [v]).length) : (W ++ [v]).getD t 0 = full.getD t 0 := by
            have hfl : t < full.length := by rw [List.length_append, List.length_singleton] at ht; dsimp [full]; rw [List.length_append]; simp; omega
            rw [getD0_eq ht, getD0_eq hfl]
            by_cases hw : t < W.length
            · rw [List.getElem_append_left hw, List.getElem_append_left hw]
            · have heq : t = W.length := by rw [List.length_append, List.length_singleton] at ht; omega
              subst heq; simp [full]
          have hCrF : hasCrossingList full = true := by
            unfold hasCrossingList; rw [hLen]
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
            have hWLv : (W ++ [v]).length ≤ s := by rw [← hLen]; simp [full]
            exact ⟨t1, by omega, t2, by omega, ⟨h12, by rwa [← hG t2 ht2, ← hG t1 ht1]⟩,
              t3, by omega, ⟨h23, by rwa [← hG t3 ht3, ← hG t1 ht1]⟩,
              t4, by omega, h34, by rwa [← hG t4 ht4, ← hG t2 ht2]⟩
          rw [hCrF] at hNoCross; cases hNoCross
      have hcond1 : ((v != W.getD (W.length - 1) 0) && !used.contains (W.getD (W.length - 1) 0, v)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hneUV, hnotU⟩
      have hcond2 : (!hasCrossingList (W ++ [v])) = true := hNoCr'
      rw [ite_eq_left hcond1]
      rw [ite_eq_left (by simpa only [Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq] using hcond2)]
      have hAssoc : full = (W ++ [v]) ++ rest := by simp [full, List.append_assoc]
      have hGpre (i : Nat) (hi : i < W.length) : (W ++ [v]).getD i 0 = W.getD i 0 := by
        rw [getD0_eq (by simp; omega), getD0_eq hi, List.getElem_append_left hi]
      have hGlst : (W ++ [v]).getD W.length 0 = v := by
        rw [getD0_eq (by simp)]; simp
      rw [hAssoc]
      refine ih (max maxV v) ((W.getD (W.length - 1) 0, v) :: used) (W ++ [v])
        (by simp; omega) (by simp at hFuel ⊢; omega) (by simp)
        (by rw [hGpre 0 hPos]; exact hW0)
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hWLt x h
          · simp at h; subst h; exact hFullLt x (by simp [full]))
        (by by_cases hmv : maxV ≤ v
            · exact ⟨W.length, by simp, by rw [max_eq_right hmv, hGlst]⟩
            · obtain ⟨im, him, hEqm⟩ := hWMaxEx; exact ⟨im, by simp; omega, by rw [max_eq_left (by omega), hGpre im him, hEqm]⟩)
        (fun i hi => by
          by_cases h1 : i < W.length
          · rw [hGpre i h1]; exact (hWMax i h1).trans (le_max_left _ _)
          · have heq : i = W.length := by simp at hi; omega
            rw [heq, hGlst]; exact le_max_right _ _)
        (fun i hi => by
          by_cases h1 : i + 1 < W.length
          · rw [hGpre i (by omega), hGpre (i + 1) h1]; exact hWNe i h1
          · have heq : i = W.length - 1 := by simp at hi; omega
            rw [heq, hGpre _ hltW, show W.length - 1 + 1 = W.length by omega, hGlst]; exact hneUV.symm)
        (fun i hi => by
          simp only [List.mem_cons]
          by_cases h1 : i + 1 < W.length
          · right; rw [hGpre i (by omega), hGpre (i + 1) h1]; exact hWUsed i h1
          · left; have heq : i = W.length - 1 := by simp at hi; omega
            rw [heq, hGpre _ hltW, show W.length - 1 + 1 = W.length by omega, hGlst])
        (fun e he => by
          rcases List.mem_cons.mp he with rfl | hM
          · exact ⟨W.length - 1, by simp; omega, by rw [hGpre _ hltW, show W.length - 1 + 1 = W.length by omega, hGlst]⟩
          · obtain ⟨i, hi, rfl⟩ := hUsedSub e hM
            exact ⟨i, by simp; omega, by rw [hGpre i (by omega), hGpre (i + 1) hi]⟩)
        rest (by simpa [hAssoc] using hLen) (by simpa [hAssoc] using hFullLt)
        (by simpa [hAssoc] using hSurj) (by simpa [hAssoc] using hNe)
        (by simpa [hAssoc] using hLastNe) (by simpa [hAssoc] using hDirNd)
        (by simpa [hAssoc] using hNoCross)
        (fun i hi => by
          have h1 := hFirstApp (i + 1) (by simp; omega)
          simp only [List.getD_cons_succ, List.take_succ_cons, List.foldl_cons, Nat.zero_max] at h1
          have hfm : ∀ (xs : List Nat) (a b : Nat), xs.foldl max (max a b) ≤ max a (xs.foldl max b) := by
            intro xs; induction xs with
            | nil => intro _ _; exact le_rfl
            | cons y ys ihy => intro a b; simp only [List.foldl_cons]; rw [max_assoc]; exact ihy a (max b y)
          have h2 := hfm (rest.take i) v 0
          rw [Nat.max_zero] at h2
          have h3 : (rest.take i).foldl max v ≤ max (max maxV v) ((rest.take i).foldl max 0) :=
            h2.trans (max_le_max_right _ (le_max_right maxV v))
          omega)
        (fun i hi => by
          simp only [List.mem_cons, not_or]
          have hLenSum : W.length + (rest.length + 1) = s := by
            simpa [full, List.length_append] using hLen
          have hIdxEq : (W ++ [v]).length + i - 1 = W.length + (i + 1) - 1 := by simp
          constructor
          · intro hEq
            have hE1 : (walkDirEdges full)[W.length - 1]'(by simp [walkDirEdges, hLen]; omega) =
                (W.getD (W.length - 1) 0, v) := by
              simp only [walkDirEdges, List.getElem_map, List.getElem_range, hLen,
                Nat.mod_eq_of_lt (by omega : W.length - 1 + 1 < s)]
              exact Prod.ext huEq.symm hfv
            have hE2 : (walkDirEdges full)[W.length + i]'(by simp [walkDirEdges, hLen]; omega) =
                (((W ++ [v]) ++ rest).getD ((W ++ [v]).length + i - 1) 0, rest.getD i 0) := by
              simp only [walkDirEdges, List.getElem_map, List.getElem_range, hLen,
                Nat.mod_eq_of_lt (by omega : W.length + i + 1 < s)]
              have h2 : full.getD (W.length + i + 1) 0 = rest.getD i 0 := by
                rw [hAssoc, getD0_eq (by rw [← hAssoc, hLen]; omega),
                  List.getElem_append_right (by simp), getD0_eq hi]
                congr 1; simp
              have h3 : full.getD (W.length + i) 0 =
                  ((W ++ [v]) ++ rest).getD ((W ++ [v]).length + i - 1) 0 := by
                rw [← hAssoc, show (W ++ [v]).length + i - 1 = W.length + i by simp]
              exact Prod.ext h3 h2
            have hInj := List.nodup_iff_injective_getElem.mp hDirNd
              (a₁ := ⟨W.length + i, by simp [walkDirEdges, hLen]; omega⟩)
              (a₂ := ⟨W.length - 1, by simp [walkDirEdges, hLen]; omega⟩)
              (hE2.trans (hEq.trans hE1.symm))
            have := congrArg Fin.val hInj; dsimp at this; omega
          · have hf := hFresh (i + 1) (by simp; omega)
            simp only [List.getD_cons_succ] at hf
            rw [hAssoc] at hf
            rwa [hIdxEq])

/-- Complete `searchNCWalks` theorem: every first-appearance-normalized non-crossing closed
walk of length `s` on `{0..d-1}` with no self-loops and distinct directed edges belongs to
`searchNCWalks d s`. -/
theorem mem_searchNCWalks {d s : Nat} (hd : 0 < d) (hs : 1 ≤ s) {W : List Nat}
    (hLen : W.length = s) (h0 : W.getD 0 0 = 0) (hLt : ∀ x ∈ W, x < d) (hSurj : ∀ v < d, v ∈ W)
    (hNe : ∀ i, i + 1 < s → W.getD i 0 ≠ W.getD (i + 1) 0)
    (hLastNe : W.getD (s - 1) 0 ≠ 0) (hDirNd : (walkDirEdges W).Nodup)
    (hNoCross : hasCrossingList W = false)
    (hFirstApp : ∀ i < s, W.getD i 0 ≤ (W.take i).foldl max 0 + 1) :
    W ∈ searchNCWalks d s := by
  unfold searchNCWalks; rw [beq_false_of_ne (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hSplit : W = [0] ++ W.drop 1 := by
    cases W with | nil => simp at hLen; omega | cons a rest => simp at h0; subst h0; rfl
  rw [hSplit]
  exact searchNCWalksAux_complete hd s 0 [] [0] (by simp; omega) (by simp; omega) (by simp)
    (by simp) (by simp [hd]) ⟨0, by simp, by simp⟩
    (fun i hi => by simp only [List.length_singleton] at hi; rw [Nat.lt_one_iff.mp hi]; simp [List.getD])
    (fun _ hi => by simp at hi) (fun _ hi => by simp at hi) (fun _ h => nomatch h)
    (W.drop 1) (by rw [← hSplit]; exact hLen) (by rw [← hSplit]; exact hLt)
    (by rw [← hSplit]; exact hSurj) (by rw [← hSplit]; exact hNe)
    (by rw [← hSplit]; exact hLastNe) (by rw [← hSplit]; exact hDirNd)
    (by rw [← hSplit]; exact hNoCross)
    (fun i hi => by
      have hi1 : i + 1 < s := by rw [List.length_drop, hLen] at hi; omega
      have h1 := hFirstApp (i + 1) hi1
      have hEq1 : (W.drop 1).getD i 0 = W.getD (i + 1) 0 := by
        change (W.drop 1).getD i default = W.getD (i + 1) default
        rw [getD_eq_getElem_of_lt _ hi, getD_eq_getElem_of_lt W (by omega), List.getElem_drop]; congr 1; omega
      have hEq3 : W.take (i + 1) = 0 :: (W.drop 1).take i := by
        conv_lhs => rw [hSplit]
        simp [List.take_succ_cons]
      rw [hEq1]; simpa [hEq3, List.foldl_cons] using h1)
    (fun _ _ => by simp)

private lemma list_head_getElem {α : Type} (xs : List α) (h : 0 < xs.length) :
    xs.head? = some (xs[0]'h) := by
  cases xs with | nil => simp at h | cons a rest => rfl

private lemma list_getLast_getElem {α : Type} (xs : List α) (h : 0 < xs.length) :
    xs.getLast? = some (xs[xs.length - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]

/-- Unconditional `Nodup` for `(st i).ddsV` in any `DeepRingStarData`. -/
theorem ddsV_nodup {D : RadialStrictVoronoiCover 30 radius} {s : Fin D.m}
    (hsS : s ∈ ShellSites D) (st : DeepRingStarData D s) : st.ddsV.Nodup := by
  classical
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext; dsimp only at heq
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  let v := st.ddsV[i]'hi
  have hvD : v ∈ DeepSites D := st.ddsV_mem v (List.getElem_mem hi)
  have hsv : s ≠ v := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hsS) hvD
  by_cases h1 : j = i + 1
  · subst h1
    have hfr : i < st.ddsF.length := by rw [st.hLen] at hj; omega
    have hfv := st.ddsF_verts i hfr
    have hTv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid
      D.normalizedCover (st.ddsF[i]'hfr)
    have hV := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices
      (st.ddsF[i]'hfr)
    have hcard : (st.ddsF[i]'hfr).val.card = 3 := by
      rw [← hV, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
      rw [Finset.card_insert_of_notMem (by simp [hTv.1.ne, hTv.2.2.ne.symm]),
        Finset.card_insert_of_notMem (by simp [hTv.2.1.ne]), Finset.card_singleton]
    rw [hfv, show st.ddsV[i + 1]'hj = v from heq.symm] at hcard
    have hle : ({s, v, v} : Finset (Fin D.m)).card ≤ 2 := by
      simpa using (Finset.card_le_two (a := s) (b := v))
    rw [hcard] at hle; exact absurd hle (by decide)
  · have hge : i + 2 ≤ j := by omega
    have hL := st.hLen
    have hno3 (f1 f2 f3 : D.Face) (h12 : f1 ≠ f2) (h13 : f1 ≠ f3) (h23 : f2 ≠ f3)
        (hs1 : s ∈ f1.val) (hv1 : v ∈ f1.val) (hs2 : s ∈ f2.val) (hv2 : v ∈ f2.val)
        (hs3 : s ∈ f3.val) (hv3 : v ∈ f3.val) : False := by
      let e := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
        (adjacent_of_face D f1 hsv hs1 hv1)
      have hTwo := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two
        D.normalizedCover e
      have hSub : ({f1, f2, f3} : Finset D.Face) ⊆ Finset.univ.filter
          (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e) := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hf with rfl | rfl | rfl <;>
          simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch,
            e, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,
            Finset.insert_subset_iff, *]
      have h3 : ({f1, f2, f3} : Finset D.Face).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have h3le : 3 ≤ (Finset.univ.filter
          (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e)).card :=
        h3 ▸ Finset.card_le_card hSub
      have h2' : (Finset.univ.filter
          (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e)).card ≤ 2 := by
        convert hTwo
      omega
    by_cases hi0 : i = 0
    · subst hi0
      have hvL : v = st.vL := by
        have hh := st.ddsV_head; rw [list_head_getElem _ (by omega)] at hh
        exact Option.some.inj hh
      have hne_dss (r : Nat) (hr : r < st.ddsF.length) : st.fIn ≠ st.ddsF[r]'hr := fun h => by
        have h1' := st.fIn_dss
        have h2' := (Finset.mem_inter.mp ((st.ddsF_iff _).mp (List.getElem_mem hr))).2
        rw [h] at h1'
        have c1 := (Finset.mem_filter.mp h1').2; have c2 := (Finset.mem_filter.mp h2').2; omega
      exact hno3 st.fIn (st.ddsF[0]'(by omega)) (st.ddsF[j - 1]'(by omega))
        (hne_dss 0 (by omega)) (hne_dss (j - 1) (by omega))
        (fun h => by have := (List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h; omega)
        (by rw [st.fIn_val]; simp) (by rw [st.fIn_val, hvL]; simp)
        (by rw [st.ddsF_verts 0 (by omega)]; simp) (by rw [st.ddsF_verts 0 (by omega)]; simp [v])
        (by rw [st.ddsF_verts (j - 1) (by omega)]; simp)
        (by rw [st.ddsF_verts (j - 1) (by omega)]; simp [show j - 1 + 1 = j by omega, heq.symm, v])
    · exact hno3 (st.ddsF[i - 1]'(by omega)) (st.ddsF[i]'(by omega)) (st.ddsF[j - 1]'(by omega))
        (fun h => by have := (List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h; omega)
        (fun h => by have := (List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h; omega)
        (fun h => by have := (List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h; omega)
        (by rw [st.ddsF_verts (i - 1) (by omega)]; simp)
        (by rw [st.ddsF_verts (i - 1) (by omega)]; simp [show i - 1 + 1 = i by omega, v])
        (by rw [st.ddsF_verts i (by omega)]; simp)
        (by rw [st.ddsF_verts i (by omega)]; simp [v])
        (by rw [st.ddsF_verts (j - 1) (by omega)]; simp)
        (by rw [st.ddsF_verts (j - 1) (by omega)]; simp [show j - 1 + 1 = j by omega, heq.symm, v])

/-- Orientation helper: for a valid triangle with vertices `{a, b, c}` and directed edge
`(a, b)`, its three directed edges are `(a, b), (b, c), (c, a)`. -/
private lemma directedEdges_of_val_and_edge {D : RadialStrictVoronoiCover 30 radius}
    (f : D.Face) {a b c : Fin D.m} (hval : f.val = {a, b, c})
    (hdir : (a, b) ∈ directedEdges (positiveTriangle f)) :
    (b, c) ∈ directedEdges (positiveTriangle f) ∧
    (c, a) ∈ directedEdges (positiveTriangle f) := by
  have hTv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid
    D.normalizedCover f
  have hV := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices f
  rw [hval] at hV
  have h1 := hTv.1.ne; have h2 := hTv.2.1.ne; have h3 := hTv.2.2.ne
  have ha : (positiveTriangle f).a ∈ ({a, b, c} : Finset _) := by
    rw [← hV]; simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : (positiveTriangle f).b ∈ ({a, b, c} : Finset _) := by
    rw [← hV]; simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : (positiveTriangle f).c ∈ ({a, b, c} : Finset _) := by
    rw [← hV]; simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases hdir with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
  · have hc' : (positiveTriangle f).c = c := by rcases hc with h | h | h <;> simp_all
    simp_all
  · have ha' : (positiveTriangle f).a = c := by rcases ha with h | h | h <;> simp_all
    simp_all
  · have hb' : (positiveTriangle f).b = c := by rcases hb with h | h | h <;> simp_all
    simp_all

/-- Exact CW deep-edge orientation around every `DeepRingStarData` vertex `s`:
for all `r < st.ddsF.length`, `(st.ddsV[r], s)`, `(s, st.ddsV[r+1])`, and
`(st.ddsV[r+1], st.ddsV[r])` belong to `directedEdges (positiveTriangle st.ddsF[r])`. -/
theorem ddsF_dir_eq {D : RadialStrictVoronoiCover 30 radius} {s : Fin D.m}
    (hsS : s ∈ ShellSites D) (st : DeepRingStarData D s) (_hsPrevS : st.sPrev ∈ ShellSites D) :
    ∀ r (hr : r < st.ddsF.length),
      (st.ddsV[r]'(by rw [st.hLen]; omega), s) ∈ directedEdges (positiveTriangle (st.ddsF[r]'hr)) ∧
      (s, st.ddsV[r + 1]'(by rw [st.hLen]; omega)) ∈ directedEdges (positiveTriangle (st.ddsF[r]'hr)) ∧
      (st.ddsV[r + 1]'(by rw [st.hLen]; omega), st.ddsV[r]'(by rw [st.hLen]; omega)) ∈
        directedEdges (positiveTriangle (st.ddsF[r]'hr)) := by
  have hNd := ddsV_nodup hsS st
  have hS_ne_D (v : Fin D.m) (hv : v ∈ DeepSites D) : s ≠ v := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hsS) hv
  have hFIn_sVL : (s, st.vL) ∈ directedEdges (positiveTriangle st.fIn) :=
    (directedEdges_of_val_and_edge st.fIn (by rw [st.fIn_val]; ext x; simp; tauto) st.fIn_dir).1
  intro r; induction r with
  | zero =>
    intro hr
    have hV0 : st.ddsV[0]'(by rw [st.hLen]; omega) = st.vL := by
      have hh := st.ddsV_head
      rw [list_head_getElem _ (by rw [st.hLen]; omega)] at hh
      exact Option.some.inj hh
    have hNeDds : st.ddsF[0]'hr ≠ st.fIn := fun hEq => by
      have h1 : st.ddsF[0]'hr ∈ ddsFaces D := (Finset.mem_inter.mp ((st.ddsF_iff _).mp (List.getElem_mem hr))).2
      have h2 := st.fIn_dss
      rw [hEq] at h1
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hfv := st.ddsF_verts 0 hr
    have hS0 : (st.ddsV[0]'(by rw [st.hLen]; omega), s) ∈ directedEdges (positiveTriangle (st.ddsF[0]'hr)) := by
      have hV := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices
        (st.ddsF[0]'hr)
      have hor := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (positiveTriangle (st.ddsF[0]'hr))
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover _)
        s st.vL).mpr
        ⟨hS_ne_D _ st.vL_mem,
         by rw [hV, hfv]; simp,
         by rw [hV, hfv, hV0]; simp⟩
      rcases hor with hF | hB
      · exact (hNeDds (directed_edge_unique D.normalizedCover _ _ _ hF hFIn_sVL)).elim
      · simpa [hV0] using hB
    have ⟨h2, h3⟩ := directedEdges_of_val_and_edge (st.ddsF[0]'hr)
      (a := st.ddsV[0]'(by rw [st.hLen]; omega)) (b := s) (c := st.ddsV[1]'(by rw [st.hLen]; omega))
      (by rw [hfv]; ext x; simp; tauto) hS0
    exact ⟨hS0, h2, h3⟩
  | succ k ih =>
    intro hr
    have ⟨_, hPrevOut, _⟩ := ih (by omega)
    have hNeF : st.ddsF[k + 1]'hr ≠ st.ddsF[k]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff st.ddsF_nodup).mp h; omega
    have hfv := st.ddsF_verts (k + 1) hr
    have h1D := st.ddsV_mem _ (List.getElem_mem (show k + 1 < st.ddsV.length by rw [st.hLen]; omega))
    have hV := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices
      (st.ddsF[k + 1]'hr)
    have hor := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
      (positiveTriangle (st.ddsF[k + 1]'hr))
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover _)
      s (st.ddsV[k + 1]'(by rw [st.hLen]; omega))).mpr
      ⟨hS_ne_D _ h1D,
       by rw [hV, hfv]; simp,
       by rw [hV, hfv]; simp⟩
    have hIn : (st.ddsV[k + 1]'(by rw [st.hLen]; omega), s) ∈
        directedEdges (positiveTriangle (st.ddsF[k + 1]'hr)) := by
      rcases hor with hF | hB
      · exact (hNeF (directed_edge_unique D.normalizedCover _ _ _ hF hPrevOut)).elim
      · exact hB
    have ⟨h2, h3⟩ := directedEdges_of_val_and_edge (st.ddsF[k + 1]'hr)
      (a := st.ddsV[k + 1]'(by rw [st.hLen]; omega)) (b := s) (c := st.ddsV[k + 2]'(by rw [st.hLen]; omega))
      (by rw [hfv]; ext x; simp; tauto) hIn
    exact ⟨hIn, h2, h3⟩

/-- `DeepRingStarData` helper: if `st.ddsF.length = 0`, then `st.vL = st.vR`. -/
lemma ddsV_vL_eq_vR_of_zero {D : RadialStrictVoronoiCover 30 radius} {s : Fin D.m}
    (st : DeepRingStarData D s) (h0 : st.ddsF.length = 0) : st.vL = st.vR := by
  have h1 := st.ddsV_head; have h2 := st.ddsV_last
  rw [list_head_getElem _ (by rw [st.hLen, h0]; decide)] at h1
  rw [list_getLast_getElem _ (by rw [st.hLen, h0]; decide)] at h2
  have hE : st.ddsV[0]'(by rw [st.hLen, h0]; decide) = st.ddsV[st.ddsV.length - 1]'(by rw [st.hLen, h0]; decide) := by
    congr 1; rw [st.hLen, h0]
  exact (Option.some.inj h1).symm.trans (hE.trans (Option.some.inj h2))

/-- Flattened `dds` step record along a `deepRingEdges` cycle `C` starting at `i0`. -/
structure CycleDDSStep (D : RadialStrictVoronoiCover 30 radius)
    (C : SimpleCycle (deepRingEdges D)) (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (i0 : Nat) where
  off : Nat
  hoffLt : off < C.length
  r : Nat
  hrLt : r < (st ⟨(i0 + off) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length

lemma cycleDDSStep_idx_lt {D : RadialStrictVoronoiCover 30 radius}
    {C : SimpleCycle (deepRingEdges D)} {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    {i0 : Nat} (p : CycleDDSStep D C st i0) :
    p.r < (st ⟨(i0 + p.off) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsV.length ∧
    p.r + 1 < (st ⟨(i0 + p.off) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsV.length := by
  have h := p.hrLt
  have hL := (st ⟨(i0 + p.off) % C.length, Nat.mod_lt _ C.length_pos⟩).hLen
  exact ⟨by rw [hL]; omega, by rw [hL]; omega⟩

def CycleDDSStep.u {D : RadialStrictVoronoiCover 30 radius}
    {C : SimpleCycle (deepRingEdges D)} {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    {i0 : Nat} (p : CycleDDSStep D C st i0) : Fin D.m :=
  (st ⟨(i0 + p.off) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsV[p.r]'(cycleDDSStep_idx_lt p).1

def CycleDDSStep.v {D : RadialStrictVoronoiCover 30 radius}
    {C : SimpleCycle (deepRingEdges D)} {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    {i0 : Nat} (p : CycleDDSStep D C st i0) : Fin D.m :=
  (st ⟨(i0 + p.off) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsV[p.r + 1]'(cycleDDSStep_idx_lt p).2

def CycleDDSStep.face {D : RadialStrictVoronoiCover 30 radius}
    {C : SimpleCycle (deepRingEdges D)} {st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i)}
    {i0 : Nat} (p : CycleDDSStep D C st i0) : D.Face :=
  (st ⟨(i0 + p.off) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF[p.r]'p.hrLt

/-- Flatten all `dds` steps of `(C, st)` in cyclic order starting at `i0`. -/
def flattenCycleSteps (D : RadialStrictVoronoiCover 30 radius)
    (C : SimpleCycle (deepRingEdges D)) (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (i0 : Nat) : List (CycleDDSStep D C st i0) :=
  (List.finRange C.length).flatMap fun off =>
    (List.finRange (st ⟨(i0 + off.val) % C.length, Nat.mod_lt _ C.length_pos⟩).ddsF.length).map fun r =>
      ⟨off.val, off.isLt, r.val, r.isLt⟩

/-- Exact `ZMod 2` equality across an edge shared by two distinct faces when `cyc e = 0`. -/
private lemma coeff_eq_across_two_faces {D : RadialStrictVoronoiCover 30 radius}
    {coeff : D.Face → ZMod 2}
    {cyc : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f) = cyc)
    {u v : Fin D.m} (hadj : VoronoiAdjacent D.center u v)
    {f1 f2 : D.Face} (hne : f1 ≠ f2)
    (h1u : u ∈ f1.val) (h1v : v ∈ f1.val) (h2u : u ∈ f2.val) (h2v : v ∈ f2.val) :
    coeff f1 + coeff f2 = cyc (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadj) := by
  classical
  let e := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadj
  have hEval := congrFun hfill e
  rw [Finset.sum_apply] at hEval
  have hTwo := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two D.normalizedCover e
  have ht1 : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f1 e := by
    simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch,
      e, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,
      Finset.insert_subset_iff, h1u, h1v]
  have ht2 : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f2 e := by
    simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch,
      e, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,
      Finset.insert_subset_iff, h2u, h2v]
  have hFilt : Finset.univ.filter (fun f => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch f e) = {f1, f2} :=
    (Finset.eq_of_subset_of_card_le (fun f hf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hf with rfl | rfl <;> assumption⟩)
      (by rw [Finset.card_pair hne]; exact hTwo)).symm
  have h1 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.edgeCoefficient_eq_filter coeff e
  unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.edgeCoefficient at h1
  rw [hFilt, Finset.sum_pair hne] at h1
  exact h1.symm.trans (by simpa [Pi.smul_apply, smul_eq_mul] using hEval)

/-- Unconditional non-crossing property of the flattened `dds` boundary walk along `(C, st)`. -/
theorem cycle_noncrossing {D : RadialStrictVoronoiCover 30 radius}
    (C : SimpleCycle (deepRingEdges D))
    (st : ∀ i : Fin C.length, DeepRingStarData D (C.vertex i))
    (hS : ∀ i : Fin C.length, C.vertex i ∈ ShellSites D)
    (hC3 : 3 ≤ C.length)
    (hNext : ∀ i : Fin C.length, C.vertex (finRotate C.length i) = (st i).sNext)
    (hPrev : ∀ i : Fin C.length, C.vertex ((finRotate C.length).symm i) = (st i).sPrev)
    (hOutEq : ∀ (coeff : D.Face → ZMod 2)
      (cyc : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge D.center → ZMod 2),
      (∑ f : D.Face, coeff f • DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f) = cyc →
      (∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites) →
      ∀ (i : Fin C.length), coeff (st i).fOut = cyc (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
        (adjacent_of_face D (st i).fOut (a := C.vertex i) (b := C.vertex (finRotate C.length i)) (by
          obtain ⟨_, _, _, _, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fOut_dir
          rw [← hNext i] at hne; exact hne)
        (by rw [(st i).fOut_val]; simp) (by rw [(st i).fOut_val, ← hNext i]; simp))))
    (hInEq : ∀ (coeff : D.Face → ZMod 2)
      (cyc : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge D.center → ZMod 2),
      (∑ f : D.Face, coeff f • DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.faceBoundary f) = cyc →
      (∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites) →
      ∀ (i : Fin C.length), coeff (st i).fIn = cyc (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
        (adjacent_of_face D (st i).fIn (a := C.vertex ((finRotate C.length).symm i)) (b := C.vertex i) (by
          obtain ⟨_, _, _, _, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st i).fIn_dir
          rw [← hPrev i] at hne; exact hne)
        (by rw [(st i).fIn_val, ← hPrev i]; simp) (by rw [(st i).fIn_val]; simp))))
    {i0 : Nat} {steps : List (CycleDDSStep D C st i0)}
    (hMono : ∀ t1 t2 (h1 : t1 < steps.length) (h2 : t2 < steps.length), t1 < t2 →
      (steps[t1]'h1).off < (steps[t2]'h2).off ∨
      ((steps[t1]'h1).off = (steps[t2]'h2).off ∧ (steps[t1]'h1).r < (steps[t2]'h2).r))
    {t1 t2 t3 t4 : Nat} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4) (h4 : t4 < steps.length)
    (haEq : (steps[t1]'(by omega)).u = (steps[t3]'(by omega)).u)
    (hbEq : (steps[t2]'(by omega)).u = (steps[t4]'(by omega)).u)
    (hab : (steps[t2]'(by omega)).u ≠ (steps[t1]'(by omega)).u) : False := by
  let p1 := steps[t1]'(by omega); let p2 := steps[t2]'(by omega)
  let p3 := steps[t3]'(by omega); let p4 := steps[t4]'(by omega)
  let a := p1.u; let b := p2.u
  let idx (off : Nat) : Fin C.length := ⟨(i0 + off) % C.length, Nat.mod_lt _ C.length_pos⟩
  have haD : a ∈ DeepSites D := (st _).ddsV_mem _ (List.getElem_mem (cycleDDSStep_idx_lt p1).1)
  have hbD : b ∈ DeepSites D := (st _).ddsV_mem _ (List.getElem_mem (cycleDDSStep_idx_lt p2).1)
  have hMonoLe {x y : Nat} (hxy : x < y) (hy : y < steps.length) :
      (steps[x]'(by omega)).off ≤ (steps[y]'hy).off := by
    rcases hMono x y (by omega) hy hxy with h | h <;> omega
  have h12le : p1.off ≤ p2.off := hMonoLe h12 (by omega)
  have h23le : p2.off ≤ p3.off := hMonoLe h23 (by omega)
  have h34le : p3.off ≤ p4.off := hMonoLe h34 h4
  have hStepREq (q1 q2 : CycleDDSStep D C st i0) (hO : q1.off = q2.off) (hU : q1.u = q2.u) :
      q1.r = q2.r := by
    cases q1 with | mk o1 ho1 r1 hr1 =>
    cases q2 with | mk o2 ho2 r2 hr2 =>
    dsimp only at hO; subst hO
    exact (List.Nodup.getElem_inj_iff (ddsV_nodup (hS _) (st ⟨(i0 + o1) % C.length, Nat.mod_lt _ C.length_pos⟩))).mp hU
  have h13_lt : p1.off < p3.off := by
    by_contra hge
    have hE12 : p1.off = p2.off := by omega
    have hE23 : p2.off = p3.off := by omega
    have hr12 : p1.r < p2.r := ((hMono t1 t2 (by omega) (by omega) h12).resolve_left (by change ¬p1.off < p2.off; omega)).2
    have hr23 : p2.r < p3.r := ((hMono t2 t3 (by omega) (by omega) h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
    have hEqR := hStepREq p1 p3 (by omega) haEq
    omega
  have h24_lt : p2.off < p4.off := by
    by_contra hge
    have hE23 : p2.off = p3.off := by omega
    have hE34 : p3.off = p4.off := by omega
    have hr23 : p2.r < p3.r := ((hMono t2 t3 (by omega) (by omega) h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
    have hr34 : p3.r < p4.r := ((hMono t3 t4 (by omega) (by omega) h34).resolve_left (by change ¬p3.off < p4.off; omega)).2
    have hEqR := hStepREq p2 p4 (by omega) hbEq
    omega
  let lenA := p3.off - p1.off + 1
  let vs : List (Fin D.m) := a :: (List.range lenA).map fun k => C.vertex (idx (p1.off + k))
  have hvsLen : 3 ≤ vs.length := by simp [vs, lenA]; omega
  have hidx_inj : ∀ {x y : Nat}, x < C.length → y < C.length → idx x = idx y → x = y := by
    intro x y hx hy hEq
    have hv := congrArg Fin.val hEq; dsimp [idx] at hv
    have hm : i0 % C.length < C.length := Nat.mod_lt i0 C.length_pos
    have hstep (z : Nat) (hz : z < C.length) :
        (i0 + z) % C.length = if i0 % C.length + z < C.length then i0 % C.length + z else i0 % C.length + z - C.length := by
      rw [Nat.add_mod i0, Nat.mod_eq_of_lt hz]; split_ifs with hc
      · exact Nat.mod_eq_of_lt hc
      · have heq : i0 % C.length + z = (i0 % C.length + z - C.length) + C.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hstep x hx, hstep y hy] at hv
    by_cases cx : i0 % C.length + x < C.length <;> by_cases cy : i0 % C.length + y < C.length <;>
      simp only [cx, cy, ↓reduceIte] at hv <;> omega
  have hvsNd : vs.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => let ⟨_, _, hk⟩ := List.mem_map.mp hm
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hk ▸ hS _) haD,
      (List.nodup_map_iff_inj_on List.nodup_range).mpr fun k1 hk1 k2 hk2 hEq => by
        have h1 := List.mem_range.mp hk1; have h2 := List.mem_range.mp hk2
        have := hidx_inj (by have := p3.hoffLt; omega) (by have := p3.hoffLt; omega) (C.vertex_injective hEq)
        omega⟩
  have hvsAdj : ∀ k (hk : k < vs.length),
      VoronoiAdjacent D.center (vs[k]'hk) (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk; have hL : vs.length = lenA + 1 := by simp [vs]
    by_cases ck0 : k = 0
    · subst ck0
      have h0 : vs[0]'hk = a := rfl
      have h1 : vs[(0 + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (idx p1.off) := by
        simp only [show (0 + 1) % vs.length = 1 from Nat.mod_eq_of_lt (by omega), vs,
          List.getElem_cons_succ, List.getElem_map, List.getElem_range, Nat.add_zero]
      rw [h0, h1]
      have hfv := (st (idx p1.off)).ddsF_verts p1.r p1.hrLt
      exact adjacent_of_face D p1.face (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hS _) haD)
        (by dsimp [CycleDDSStep.face]; rw [hfv]; simp [a, CycleDDSStep.u, idx])
        (by dsimp [CycleDDSStep.face]; rw [hfv]; simp)
    · by_cases ckl : k = lenA
      · subst ckl
        have h0 : vs[lenA]'hk = C.vertex (idx p3.off) := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hk]
          conv_lhs => rw [show lenA = (lenA - 1) + 1 by omega]
          simp only [vs, List.getElem?_cons_succ, List.getElem?_map,
            List.getElem?_range (by omega : lenA - 1 < lenA), Option.map_some]
          congr 2; dsimp [idx, lenA]; congr 1
          rw [show p1.off + (p3.off - p1.off) = p3.off by omega])
        have h1 : vs[(lenA + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = a := by
          simp only [show (lenA + 1) % vs.length = 0 by rw [show lenA + 1 = vs.length by omega, Nat.mod_self]]; rfl
        rw [h0, h1]
        have hfv := (st (idx p3.off)).ddsF_verts p3.r p3.hrLt
        have ha3 : a = (st (idx p3.off)).ddsV[p3.r]'(cycleDDSStep_idx_lt p3).1 := haEq
        exact adjacent_of_face D p3.face (fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hS _) haD)
          (by dsimp [CycleDDSStep.face]; rw [hfv]; simp)
          (by dsimp [CycleDDSStep.face]; rw [hfv, ha3]; simp)
      · have h1 : vs[k]'hk = C.vertex (idx (p1.off + (k - 1))) := by cases k with | zero => omega | succ m => simp [vs]
        have h2 : vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (idx (p1.off + k)) := by
          simp only [show (k + 1) % vs.length = k + 1 from Nat.mod_eq_of_lt (by omega), vs,
            List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        rw [h1, h2]
        have hRot : finRotate C.length (idx (p1.off + (k - 1))) = idx (p1.off + k) := by
          apply Fin.ext; rw [finRotate_val]; dsimp [idx]
          rw [Nat.add_mod ((i0 + (p1.off + (k - 1))) % C.length), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        have hDir := (st (idx (p1.off + (k - 1)))).fOut_dir
        rw [← hNext _, hRot] at hDir
        obtain ⟨_, _, hv1, hv2, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ hDir
        exact adjacent_of_face D _ hne hv1 hv2
  obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ := exists_filling_of_simple_cycle D vs hvsLen hvsNd hvsAdj
  let edgeSet : Finset (Finset (Fin D.m)) := (Finset.univ : Finset (Fin vs.length)).image fun i =>
    ({vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m))
  let cyc := fun e : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge D.center =>
    if e.val ∈ edgeSet then (1 : ZMod 2) else 0
  have hvsMem_iff (x : Fin D.m) :
      x ∈ vs.toFinset ↔ x = a ∨ ∃ q, q < lenA ∧ C.vertex (idx (p1.off + q)) = x := by
    simp only [vs, List.mem_toFinset, List.mem_cons, List.mem_map, List.mem_range]
  have hvs0 (hk0 : 0 < vs.length) : vs[0]'hk0 = a := rfl
  have hvsSucc (q : Nat) (hq : q < lenA) (hql : q + 1 < vs.length) :
      vs[q + 1]'hql = C.vertex (idx (p1.off + q)) := Option.some.inj (by
    rw [← List.getElem?_eq_getElem hql]
    simp only [vs, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hq, Option.map_some])
  have hvsLast (hll : lenA < vs.length) : vs[lenA]'hll = C.vertex (idx p3.off) := Option.some.inj (by
    rw [← List.getElem?_eq_getElem hll]
    conv_lhs => rw [show lenA = (lenA - 1) + 1 by omega]
    simp only [vs, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_range (by omega : lenA - 1 < lenA), Option.map_some]
    congr 2; dsimp [idx, lenA]; congr 1; rw [show p1.off + (p3.off - p1.off) = p3.off by omega])
  have hvsWrap (k : Nat) (hk : k < vs.length) :
      vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega)) =
      if k = lenA then a else C.vertex (idx (p1.off + k)) := by
    have hL : vs.length = lenA + 1 := by simp [vs]
    by_cases hkl : k = lenA
    · simp only [hkl, ↓reduceIte, show (lenA + 1) % vs.length = 0 by rw [show lenA + 1 = vs.length by omega, Nat.mod_self]]
      rfl
    · simp only [hkl, ↓reduceIte]
      have hm : (k + 1) % vs.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), hm]
        simp only [vs, List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_range (by omega : k < lenA), Option.map_some])
  have hintCyc : ∀ e, cyc e ≠ 0 → e.val ⊆ D.interiorSites := fun e hne z hz => by
    have hmem := (hvsMem_iff z).mp (hcycSub e hne hz)
    rcases hmem with rfl | ⟨_, _, rfl⟩
    · exact DeepSites_subset_interior D haD
    · exact ShellSites_subset_interior D (hS _)
  -- Helper: `cyc` on `{C(j), w}` (`w ∈ DeepSites D`) is `0` unless `j ∈ {idx p1.off, idx p3.off} ∧ w = a`.
  have hCycDeep0 (j : Fin C.length) (w : Fin D.m) (hwD : w ∈ DeepSites D)
      (hadj : VoronoiAdjacent D.center (C.vertex j) w)
      (hNo : w ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      cyc (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadj) = 0 := by
    let e := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent hadj
    change (if e.val ∈ edgeSet then (1 : ZMod 2) else 0) = 0
    by_contra hne
    have hMemE : e.val ∈ edgeSet := by by_contra hn; exact hne (ite_eq_right hn)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hMemE
    have hSet : ({C.vertex j, w} : Finset (Fin D.m)) =
        {vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} := hk.symm
    have hL : vs.length = lenA + 1 := by simp [vs]
    have hNotS (q : Nat) : C.vertex (idx q) ≠ w := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hS _) hwD
    have hNotDA : C.vertex j ≠ a := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hS j) (h ▸ haD)
    have hK_case : k.val = 0 ∨ k.val = lenA := by
      have hwM : w ∈ ({vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m)) := by
        rw [← hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
      rcases hwM with h | h
      · by_cases hk0 : k.val = 0; · exact Or.inl hk0
        · have hV := hvsSucc (k.val - 1) (by omega) (by omega)
          have heq : k.val - 1 + 1 = k.val := by omega
          have h1 : vs[k.val]'k.isLt = C.vertex (idx (p1.off + (k.val - 1))) := by
            simpa [heq] using hV
          exact (hNotS _ (h1.symm.trans h.symm)).elim
      · by_cases hkl : k.val = lenA; · exact Or.inr hkl
        · rw [hvsWrap k.val k.isLt, ite_eq_right hkl] at h
          exact (hNotS _ h.symm).elim
    rcases hK_case with hk0 | hkl
    · have h0 : vs[k.val]'k.isLt = a := by
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hk0]; rfl)
      have h1 : vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (idx p1.off) := by
        rw [hvsWrap k.val k.isLt, ite_eq_right (by omega), hk0, Nat.add_zero]
      rw [h0, h1] at hSet
      have hwM : w ∈ ({a, C.vertex (idx p1.off)} : Finset (Fin D.m)) := by rw [← hSet]; simp
      have hjM : C.vertex j ∈ ({a, C.vertex (idx p1.off)} : Finset (Fin D.m)) := by rw [← hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwM hjM
      have hwA : w = a := hwM.resolve_right (hNotS _ ∘ Eq.symm)
      have hjEq : j = idx p1.off := C.vertex_injective (hjM.resolve_left hNotDA)
      rcases hNo with hna | ⟨hj1, _⟩
      · exact hna hwA
      · exact hj1 hjEq
    · have h0 : vs[k.val]'k.isLt = C.vertex (idx p3.off) := by
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hkl, List.getElem?_eq_getElem (by omega)]; exact congrArg some (hvsLast (by omega)))
      have h1 : vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = a := by
        rw [hvsWrap k.val k.isLt, ite_eq_left hkl]
      rw [h0, h1] at hSet
      have hwM : w ∈ ({C.vertex (idx p3.off), a} : Finset (Fin D.m)) := by rw [← hSet]; simp
      have hjM : C.vertex j ∈ ({C.vertex (idx p3.off), a} : Finset (Fin D.m)) := by rw [← hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwM hjM
      have hwA : w = a := hwM.resolve_left (hNotS _ ∘ Eq.symm)
      have hjEq : j = idx p3.off := C.vertex_injective (hjM.resolve_right hNotDA)
      rcases hNo with hna | ⟨_, hj3⟩
      · exact hna hwA
      · exact hj3 hjEq
  -- Helper: `coeff` chaining across `ddsF` upward from `fIn` and downward from `fOut`.
  have hDdsStep (j : Fin C.length) (r : Nat) (hr : r + 1 < (st j).ddsF.length)
      (hNo : (st j).ddsV[r + 1]'(by rw [(st j).hLen]; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'(by omega)) = coeff ((st j).ddsF[r + 1]'hr) := by
    have hD := (st j).ddsV_mem _ (List.getElem_mem (show r + 1 < (st j).ddsV.length by rw [(st j).hLen]; omega))
    have hNeSD : C.vertex j ≠ (st j).ddsV[r + 1]'(by rw [(st j).hLen]; omega) :=
      fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hS j) hD
    have hadj := adjacent_of_face D ((st j).ddsF[r + 1]'hr) hNeSD
      (by rw [(st j).ddsF_verts (r + 1) hr]; simp) (by rw [(st j).ddsF_verts (r + 1) hr]; simp)
    have h0 := coeff_eq_across_two_faces hfill hadj
      (f1 := (st j).ddsF[r]'(by omega)) (f2 := (st j).ddsF[r + 1]'hr)
      (fun h => by have := (List.Nodup.getElem_inj_iff (st j).ddsF_nodup).mp h; omega)
      (by rw [(st j).ddsF_verts r (by omega)]; simp) (by rw [(st j).ddsF_verts r (by omega)]; simp)
      (by rw [(st j).ddsF_verts (r + 1) hr]; simp) (by rw [(st j).ddsF_verts (r + 1) hr]; simp)
    exact CharTwo.add_eq_zero.mp (h0.trans (hCycDeep0 j _ hD hadj hNo))
  have hDdsFirst (j : Fin C.length) (hp : 0 < (st j).ddsF.length)
      (hNo : (st j).vL ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff (st j).fIn = coeff ((st j).ddsF[0]'hp) := by
    have hV0 : (st j).ddsV[0]'(by rw [(st j).hLen]; omega) = (st j).vL := by
      have h := (st j).ddsV_head; rw [list_head_getElem _ (by rw [(st j).hLen]; omega)] at h
      exact Option.some.inj h
    have hD := (st j).vL_mem
    have hNeSD : C.vertex j ≠ (st j).vL :=
      fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hS j) hD
    have hadj := adjacent_of_face D (st j).fIn hNeSD
      (by rw [(st j).fIn_val]; simp) (by rw [(st j).fIn_val]; simp)
    have hNe : (st j).fIn ≠ (st j).ddsF[0]'hp := fun h => by
      have h1 : (st j).fIn ∈ ddsFaces D := h ▸ (Finset.mem_inter.mp (((st j).ddsF_iff _).mp (List.getElem_mem hp))).2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp (st j).fIn_dss).2; omega
    have h0 := coeff_eq_across_two_faces hfill hadj hNe
      (by rw [(st j).fIn_val]; simp) (by rw [(st j).fIn_val]; simp)
      (by rw [(st j).ddsF_verts 0 hp]; simp) (by rw [(st j).ddsF_verts 0 hp, hV0]; simp)
    exact CharTwo.add_eq_zero.mp (h0.trans (hCycDeep0 j _ hD hadj hNo))
  have hDdsLast (j : Fin C.length) (hp : 0 < (st j).ddsF.length)
      (hNo : (st j).vR ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[(st j).ddsF.length - 1]'(by omega)) = coeff (st j).fOut := by
    have hVL : (st j).ddsV[(st j).ddsF.length - 1 + 1]'(by rw [(st j).hLen]; omega) = (st j).vR := by
      have h := (st j).ddsV_last; rw [list_getLast_getElem _ (by rw [(st j).hLen]; omega)] at h
      have hIdx : (st j).ddsF.length - 1 + 1 = (st j).ddsV.length - 1 := by rw [(st j).hLen]; omega
      exact (by congr 1 : (st j).ddsV[(st j).ddsF.length - 1 + 1]'(by rw [(st j).hLen]; omega) =
        (st j).ddsV[(st j).ddsV.length - 1]'(by rw [(st j).hLen]; omega)).trans (Option.some.inj h)
    have hD := (st j).vR_mem
    have hNeSD : C.vertex j ≠ (st j).vR :=
      fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) (h ▸ hS j) hD
    have hadj := adjacent_of_face D (st j).fOut hNeSD
      (by rw [(st j).fOut_val]; simp) (by rw [(st j).fOut_val]; simp)
    have hNe : (st j).ddsF[(st j).ddsF.length - 1]'(by omega) ≠ (st j).fOut := fun h => by
      have h1 : (st j).fOut ∈ ddsFaces D := h ▸ (Finset.mem_inter.mp (((st j).ddsF_iff _).mp (List.getElem_mem _))).2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp (st j).fOut_dss).2; omega
    have h0 := coeff_eq_across_two_faces hfill hadj hNe
      (by rw [(st j).ddsF_verts _ (by omega)]; simp)
      (by rw [(st j).ddsF_verts _ (by omega), hVL]; simp)
      (by rw [(st j).fOut_val]; simp) (by rw [(st j).fOut_val]; simp)
    exact CharTwo.add_eq_zero.mp (h0.trans (hCycDeep0 j _ hD hadj hNo))
  have hChainUp (j : Fin C.length) (r : Nat) (hr : r < (st j).ddsF.length)
      (hNo : ∀ m (_hm : m ≤ r), (st j).ddsV[m]'(by have := (st j).hLen; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'hr) = coeff (st j).fIn := by
    induction r with
    | zero =>
      have hV0 : (st j).ddsV[0]'(by rw [(st j).hLen]; omega) = (st j).vL := by
        have h := (st j).ddsV_head; rw [list_head_getElem _ (by rw [(st j).hLen]; omega)] at h
        exact Option.some.inj h
      exact (hDdsFirst j hr (hV0 ▸ hNo 0 (Nat.zero_le _))).symm
    | succ m ih =>
      exact (hDdsStep j m hr (hNo (m + 1) le_rfl)).symm.trans (ih (by omega) (fun x hx => hNo x (by omega)))
  have hChainDown (j : Fin C.length) (r : Nat) (hr : r < (st j).ddsF.length)
      (hNo : ∀ m, r < m → (hm : m ≤ (st j).ddsF.length) →
        (st j).ddsV[m]'(by have := (st j).hLen; omega) ≠ a ∨ (j ≠ idx p1.off ∧ j ≠ idx p3.off)) :
      coeff ((st j).ddsF[r]'hr) = coeff (st j).fOut := by
    have hAux : ∀ k (_hk : r + k < (st j).ddsF.length),
        coeff ((st j).ddsF[r]'hr) = coeff ((st j).ddsF[r + k]'(by omega)) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (ih (by omega)).trans (hDdsStep j (r + m) hm (hNo (r + m + 1) (by omega) (by omega)))
    have hVL : (st j).ddsV[(st j).ddsF.length]'(by rw [(st j).hLen]; omega) = (st j).vR := by
      have h := (st j).ddsV_last; rw [list_getLast_getElem _ (by rw [(st j).hLen]; omega)] at h
      simpa [(st j).hLen] using Option.some.inj h
    exact (hAux ((st j).ddsF.length - 1 - r) (by omega)).trans (by
      have heq : r + ((st j).ddsF.length - 1 - r) = (st j).ddsF.length - 1 := by omega
      simpa [heq] using hDdsLast j (by omega) (hVL ▸ hNo (st j).ddsF.length (by omega) le_rfl))
  -- Evaluate `cyc` on `fOut` / `fIn` edges of `idx (p1.off + k)`.
  have hOutVal (off : Nat) (_hoffLt : off < C.length) (hIn : p1.off ≤ off ∧ off < p3.off) :
      coeff (st (idx off)).fOut = 1 := by
    rw [hOutEq coeff cyc hfill hintCyc (idx off)]
    let k := off - p1.off
    have h1 := hcyc1 ⟨k + 1, by simp [vs, lenA]; omega⟩
    have hE : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
        (adjacent_of_face D (st (idx off)).fOut (a := C.vertex (idx off)) (b := C.vertex (finRotate C.length (idx off))) (by
          obtain ⟨_, _, _, _, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fOut_dir
          rw [← hNext _] at hne; exact hne)
        (by rw [(st (idx off)).fOut_val]; simp) (by rw [(st (idx off)).fOut_val, ← hNext _]; simp)) =
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent (hvsAdj (k + 1) (by simp [vs, lenA]; omega)) := by
      apply Subtype.ext
      dsimp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent]
      rw [hvsSucc k (by omega) (by simp [vs, lenA]; omega),
          hvsWrap (k + 1) (by simp [vs, lenA]; omega), ite_eq_right (by omega)]
      have hOff1 : p1.off + k = off := by omega
      have hRot : finRotate C.length (idx off) = idx (p1.off + (k + 1)) := by
        apply Fin.ext; rw [finRotate_val]; dsimp [idx]
        rw [Nat.add_mod ((i0 + off) % C.length), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hOff1, hRot]
    rw [hE]; exact h1
  have hInVal (off : Nat) (_hoffLt : off < C.length) (hIn : p1.off < off ∧ off ≤ p3.off) :
      coeff (st (idx off)).fIn = 1 := by
    rw [hInEq coeff cyc hfill hintCyc (idx off)]
    let k := off - p1.off
    have h1 := hcyc1 ⟨k, by simp [vs, lenA]; omega⟩
    have hE : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
        (adjacent_of_face D (st (idx off)).fIn (a := C.vertex ((finRotate C.length).symm (idx off))) (b := C.vertex (idx off)) (by
          obtain ⟨_, _, _, _, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fIn_dir
          rw [← hPrev _] at hne; exact hne)
        (by rw [(st (idx off)).fIn_val, ← hPrev _]; simp) (by rw [(st (idx off)).fIn_val]; simp)) =
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent (hvsAdj k (by simp [vs, lenA]; omega)) := by
      apply Subtype.ext
      dsimp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent]
      have hPrevIdx : (finRotate C.length).symm (idx off) = idx (off - 1) :=
        (finRotate C.length).injective (by
          rw [(finRotate C.length).apply_symm_apply]; apply Fin.ext; rw [finRotate_val]; dsimp [idx]
          rw [Nat.add_mod ((i0 + (off - 1)) % C.length), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega)
      have hVk : vs[k]'(by simp [vs, lenA]; omega) = C.vertex (idx (off - 1)) := by
        have hV := hvsSucc (k - 1) (by omega) (by simp [vs, lenA]; omega)
        have heq : k - 1 + 1 = k := by omega
        have heq2 : p1.off + (k - 1) = off - 1 := by omega
        simpa [heq, heq2] using hV
      rw [hPrevIdx, hVk, hvsWrap k (by simp [vs, lenA]; omega), ite_eq_right (by omega),
          show p1.off + k = off by omega]
    rw [hE]; exact h1
  have hOutVal0 (off : Nat) (_hoffLt : off < C.length) (hOut : off = p3.off) :
      coeff (st (idx off)).fOut = 0 := by
    rw [hOutEq coeff cyc hfill hintCyc (idx off)]
    let e := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent
      (adjacent_of_face D (st (idx off)).fOut (a := C.vertex (idx off)) (b := C.vertex (finRotate C.length (idx off))) (by
        obtain ⟨_, _, _, _, hne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ (st (idx off)).fOut_dir
        rw [← hNext _] at hne; exact hne)
      (by rw [(st (idx off)).fOut_val]; simp) (by rw [(st (idx off)).fOut_val, ← hNext _]; simp))
    change (if e.val ∈ edgeSet then (1 : ZMod 2) else 0) = 0
    by_contra hne
    have hMemE : e.val ∈ edgeSet := by by_contra hn; exact hne (ite_eq_right hn)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hMemE
    have hNextIdx : finRotate C.length (idx off) = idx ((off + 1) % C.length) := by
      apply Fin.ext; rw [finRotate_val]; dsimp [idx]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hL : vs.length = lenA + 1 := by simp [vs]
    have hSet : ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset (Fin D.m)) =
        {vs[k.val]'k.isLt, vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} := by
      rw [← hNextIdx]; exact hk.symm
    have hNotDA (z : Nat) : C.vertex (idx z) ≠ a := fun h =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (h ▸ haD)
    have hkNe0 : k.val ≠ 0 := fun hk0 => by
      have haM : a ∈ ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset (Fin D.m)) := by
        rw [hSet]; have h0 : vs[k.val]'k.isLt = a := Option.some.inj (by rw [← List.getElem?_eq_getElem k.isLt, hk0]; rfl)
        rw [h0]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at haM
      rcases haM with h | h <;> exact hNotDA _ h.symm
    have hkNeL : k.val ≠ lenA := fun hkl => by
      have haM : a ∈ ({C.vertex (idx off), C.vertex (idx ((off + 1) % C.length))} : Finset (Fin D.m)) := by
        rw [hSet, hvsWrap k.val k.isLt, ite_eq_left hkl]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at haM
      rcases haM with h | h <;> exact hNotDA _ h.symm
    have hV1 : vs[k.val]'k.isLt = C.vertex (idx (p1.off + (k.val - 1))) := by
      have hV := hvsSucc (k.val - 1) (by omega) (by omega)
      simpa [show k.val - 1 + 1 = k.val by omega] using hV
    have hV2 : vs[(k.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = C.vertex (idx (p1.off + k.val)) := by
      rw [hvsWrap k.val k.isLt, ite_eq_right hkNeL]
    rw [hV1, hV2] at hSet
    have hm1 : C.vertex (idx off) ∈ ({C.vertex (idx (p1.off + (k.val - 1))), C.vertex (idx (p1.off + k.val))} : Finset (Fin D.m)) := by
      rw [← hSet]; simp
    have hm2 : C.vertex (idx ((off + 1) % C.length)) ∈ ({C.vertex (idx (p1.off + (k.val - 1))), C.vertex (idx (p1.off + k.val))} : Finset (Fin D.m)) := by
      rw [← hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hOff : off < C.length := hOut ▸ p3.hoffLt
    have h1 := hm1.imp (fun h => hidx_inj hOff (by have := p3.hoffLt; omega) (C.vertex_injective h))
      (fun h => hidx_inj hOff (by have := p3.hoffLt; omega) (C.vertex_injective h))
    have h2 := hm2.imp (fun h => hidx_inj (Nat.mod_lt _ C.length_pos) (by have := p3.hoffLt; omega) (C.vertex_injective h))
      (fun h => hidx_inj (Nat.mod_lt _ C.length_pos) (by have := p3.hoffLt; omega) (C.vertex_injective h))
    by_cases hc : off + 1 < C.length
    · rw [Nat.mod_eq_of_lt hc] at h2; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · rw [show off + 1 = C.length by omega, Nat.mod_self] at h2; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  -- Helper: given `j = idx o` and `q.off = o`, `ddsV[m] = a` forces `m = q.r`.
  have hDdsV_eq_a (o m : Nat) (q : CycleDDSStep D C st i0) (hO : q.off = o) (hQ : q.u = a)
      (hm : m < (st (idx o)).ddsV.length)
      (hEqA : (st (idx o)).ddsV[m]'hm = a) : m = q.r := by
    cases q with | mk oq hoq rq hrq =>
    dsimp only at hO; subst hO
    exact (List.Nodup.getElem_inj_iff (ddsV_nodup (hS _) (st (idx oq)))).mp (hEqA.trans hQ.symm)
  -- Now prove `coeff p2.face = 1` and `coeff p4.face = 0`.
  have hP2_in : coeff p2.face = 1 := by
    by_cases hLt : p2.off < p3.off
    · refine (hChainDown (idx p2.off) p2.r p2.hrLt fun m hm hml => ?_).trans (hOutVal p2.off p2.hoffLt ⟨h12le, hLt⟩)
      by_cases hEq1 : p2.off = p1.off
      · left; have hr12 : p1.r < p2.r := ((hMono t1 t2 (by omega) (by omega) h12).resolve_left (by change ¬p1.off < p2.off; omega)).2
        intro hEqA
        have hmV : m < (st (idx p2.off)).ddsV.length := by rw [(st (idx p2.off)).hLen]; omega
        have hEqM := hDdsV_eq_a p2.off m p1 hEq1.symm rfl hmV hEqA
        omega
      · right; refine ⟨fun h => hEq1 (hidx_inj p2.hoffLt p1.hoffLt h), fun h => by have := hidx_inj p2.hoffLt p3.hoffLt h; omega⟩
    · have hE23 : p2.off = p3.off := by omega
      have hr23 : p2.r < p3.r := ((hMono t2 t3 (by omega) (by omega) h23).resolve_left (by change ¬p2.off < p3.off; omega)).2
      refine (hChainUp (idx p2.off) p2.r p2.hrLt fun m hm => ?_).trans (hInVal p2.off p2.hoffLt ⟨by omega, by omega⟩)
      left; intro hEqA
      have hmV : m < (st (idx p2.off)).ddsV.length := by
        have hF : p2.r < (st (idx p2.off)).ddsF.length := p2.hrLt
        rw [(st (idx p2.off)).hLen]; omega
      have hEqM := hDdsV_eq_a p2.off m p3 hE23.symm haEq.symm hmV hEqA
      omega
  have hP4_out : coeff p4.face = 0 := by
    by_cases hGt : p3.off < p4.off
    · refine (interior_cycle_filling_no_untouched_shell D hfill hintCyc).2.2 (C.vertex (idx p4.off)) (hS _) (fun e hMe => ?_) p4.face
        (by dsimp [CycleDDSStep.face]; rw [(st (idx p4.off)).ddsF_verts p4.r p4.hrLt]; simp)
      by_contra hne
      rcases (hvsMem_iff _).mp (hcycSub e hne hMe) with h | ⟨q, hq, h⟩
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hS _) (h ▸ haD)
      · have := hidx_inj p4.hoffLt (by have := p3.hoffLt; omega) (C.vertex_injective h.symm); omega
    · have hE34 : p4.off = p3.off := by omega
      have hr34 : p3.r < p4.r := ((hMono t3 t4 (by omega) h4 h34).resolve_left (by change ¬p3.off < p4.off; omega)).2
      refine (hChainDown (idx p4.off) p4.r p4.hrLt fun m hm hml => ?_).trans (hOutVal0 p4.off p4.hoffLt hE34)
      left; intro hEqA
      have hmV : m < (st (idx p4.off)).ddsV.length := by rw [(st (idx p4.off)).hLen]; omega
      have hEqM := hDdsV_eq_a p4.off m p3 hE34.symm haEq.symm hmV hEqA
      omega
  have hBTouch : ∀ e, b ∈ e.val → cyc e = 0 := fun e hbE => by
    by_contra hne
    rcases (hvsMem_iff _).mp (hcycSub e hne hbE) with hEq | ⟨_, _, hEq⟩
    · exact hab hEq
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (hEq ▸ hS _) hbD
  have hb4 : b = (st (idx p4.off)).ddsV[p4.r]'(cycleDDSStep_idx_lt p4).1 := hbEq
  have hEq := (interior_cycle_filling_no_untouched_shell D hfill hintCyc).2.1 b
    (DeepSites_subset_interior D hbD) hBTouch p2.face p4.face
    (by dsimp [CycleDDSStep.face]; rw [(st _).ddsF_verts p2.r p2.hrLt]; simp [b, CycleDDSStep.u])
    (by dsimp [CycleDDSStep.face]; rw [(st _).ddsF_verts p4.r p4.hrLt, hb4]; dsimp [idx]; simp)
  rw [hP2_in, hP4_out] at hEq
  exact one_ne_zero hEq

/-! ### Section 2b: First-Appearance Normalization, Finite `ddd` Classification & `evalWalkComp` Soundness -/

private theorem firstAppearMapAux_props (xs acc : List Nat) (hNd : acc.Nodup) :
    let mp := firstAppearMapAux xs acc
    mp.Nodup ∧ (∀ x ∈ acc, x ∈ mp) ∧ (∀ x ∈ xs, x ∈ mp) ∧
    (∀ x ∈ mp, x ∈ acc ∨ x ∈ xs) ∧
    (∀ i < acc.length, mp.getD i 0 = acc.getD i 0) := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [firstAppearMapAux]
    refine ⟨hNd, ?_, ?_, ?_, ?_⟩
    · intro x h; exact h
    · intro x h; cases h
    · intro x h; exact Or.inl h
    · intro _ _; rfl
  | cons a rest ih =>
    unfold firstAppearMapAux
    by_cases ha : acc.contains a = true
    · simp only [ha, ↓reduceIte]
      have haM := List.contains_iff_mem.mp ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih acc hNd
      exact ⟨h1, h2, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ h2 a haM) (h3 x),
        fun x hx => (h4 x hx).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)), h5⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hnot : a ∉ acc := fun hm => ha (List.contains_iff_mem.mpr hm)
      have hNd' : (acc ++ [a]).Nodup := List.nodup_append.mpr ⟨hNd, List.nodup_singleton a,
        fun x hx y hy hxy => hnot (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (acc ++ [a]) hNd'
      refine ⟨h1, fun x hx => h2 x (List.mem_append_left _ hx),
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ h2 a (by simp)) (h3 x),
        fun x hx => ?_, fun i hi => by
          rw [h5 i (by simp; omega)]; simp [List.getD, hi, Nat.lt_succ_of_lt hi, List.getElem_append_left hi]⟩
      rcases h4 x hx with h | h
      · rcases List.mem_append.mp h with hl | hr
        · exact Or.inl hl
        · exact Or.inr (by simp at hr; simp [hr])
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem firstAppear_rel_props {d : Nat} {W : List Nat} (hPos : 0 < W.length)
    (hLt : ∀ x ∈ W, x < d) (hSurj : ∀ v < d, v ∈ W) :
    let mp := firstAppearMapAux W []
    let rel := W.map fun x => mp.idxOf x
    mp.Nodup ∧ mp.length = d ∧ (∀ x ∈ mp, x < d) ∧ (∀ v < d, v ∈ mp) ∧
    (∀ x ∈ W, mp.idxOf x < d) ∧
    (∀ x y, x ∈ W → y ∈ W → (mp.idxOf x = mp.idxOf y ↔ x = y)) ∧
    rel.length = W.length ∧ rel.getD 0 0 = 0 ∧
    (∀ i < W.length, rel.getD i 0 ≤ (rel.take i).foldl max 0 + 1) := by
  intro mp rel
  obtain ⟨hNd, _, hSubW, hSub, _⟩ := firstAppearMapAux_props W [] List.nodup_nil
  have hSub' : ∀ x ∈ mp, x < d := fun x hx => hLt x ((hSub x hx).resolve_left (by simp))
  have hSurj' : ∀ v < d, v ∈ mp := fun v hv => hSubW v (hSurj v hv)
  have hLen : mp.length = d := by
    have hTo : mp.toFinset = Finset.range d := by
      ext v; simp only [List.mem_toFinset, Finset.mem_range]
      exact ⟨hSub' v, hSurj' v⟩
    have hc := congrArg Finset.card hTo
    rw [List.toFinset_card_of_nodup hNd, Finset.card_range] at hc; exact hc
  have hIdxLt : ∀ x ∈ W, mp.idxOf x < d := fun x hx => hLen ▸ List.idxOf_lt_length_of_mem (hSubW x hx)
  have hIdxInj : ∀ x y, x ∈ W → y ∈ W → (mp.idxOf x = mp.idxOf y ↔ x = y) := fun x y hx hy =>
    ⟨fun h => by
      have h1 : mp[mp.idxOf x]'(List.idxOf_lt_length_of_mem (hSubW x hx)) = x := List.getElem_idxOf _
      have h2 : mp[mp.idxOf y]'(List.idxOf_lt_length_of_mem (hSubW y hy)) = y := List.getElem_idxOf _
      exact h1.symm.trans ((by congr 1 : _ = mp[mp.idxOf y]'_).trans h2), fun h => by rw [h]⟩
  have hFirst : ∀ (xs : List Nat) (acc : List Nat), acc.Nodup →
      ∀ i < xs.length, (firstAppearMapAux xs acc).idxOf (xs.getD i 0) ≤
        max (acc.length) (((xs.take i).map (firstAppearMapAux xs acc).idxOf).foldl max 0 + 1) := by
    intro xs; induction xs with
    | nil => intro _ _ _ hi; simp at hi
    | cons a rest ih =>
      intro acc hAcc i hi
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.foldl_nil, Nat.zero_add]
        unfold firstAppearMapAux; by_cases ha : acc.contains a = true
        · simp only [ha, ↓reduceIte]
          obtain ⟨_, _, _, _, hPre⟩ := firstAppearMapAux_props rest acc hAcc
          have hia := List.idxOf_lt_length_of_mem (List.contains_iff_mem.mp ha)
          have hEq : (firstAppearMapAux rest acc).idxOf a = acc.idxOf a := by
            have hle : acc.length ≤ (firstAppearMapAux rest acc).length := by
              have hsub : acc.toFinset ⊆ (firstAppearMapAux rest acc).toFinset :=
                fun x hx => List.mem_toFinset.mpr ((firstAppearMapAux_props rest acc hAcc).2.1 x (List.mem_toFinset.mp hx))
              have hc := Finset.card_le_card hsub
              rw [List.toFinset_card_of_nodup hAcc] at hc
              exact hc.trans (List.toFinset_card_le _)
            have hG := hPre (acc.idxOf a) hia
            rw [getD0_eq (by omega), getD0_eq hia, List.getElem_idxOf] at hG
            have hIdx0 := List.Nodup.idxOf_getElem (firstAppearMapAux_props rest acc hAcc).1 (acc.idxOf a) (by omega)
            rwa [hG] at hIdx0
          omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          have hnot : a ∉ acc := fun hm => ha (List.contains_iff_mem.mpr hm)
          have hAcc' : (acc ++ [a]).Nodup := List.nodup_append.mpr ⟨hAcc, List.nodup_singleton a,
            fun x hx y hy hxy => hnot (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
          obtain ⟨_, _, _, _, hPre⟩ := firstAppearMapAux_props rest (acc ++ [a]) hAcc'
          have hEq : (firstAppearMapAux rest (acc ++ [a])).idxOf a = acc.length := by
            have hle : acc.length < (firstAppearMapAux rest (acc ++ [a])).length := by
              have hsub : (acc ++ [a]).toFinset ⊆ (firstAppearMapAux rest (acc ++ [a])).toFinset :=
                fun x hx => List.mem_toFinset.mpr ((firstAppearMapAux_props rest (acc ++ [a]) hAcc').2.1 x (List.mem_toFinset.mp hx))
              have hc := Finset.card_le_card hsub
              rw [List.toFinset_card_of_nodup hAcc'] at hc
              have := hc.trans (List.toFinset_card_le _); simp at this; omega
            have hG := hPre acc.length (by simp)
            rw [getD0_eq hle, getD0_eq (by simp)] at hG
            simp at hG
            have hIdx0 := List.Nodup.idxOf_getElem (firstAppearMapAux_props rest (acc ++ [a]) hAcc').1 acc.length hle
            rwa [hG] at hIdx0
          omega
      | succ m =>
        simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.foldl_cons]
        unfold firstAppearMapAux; by_cases ha : acc.contains a = true
        · simp only [ha, ↓reduceIte]
          have h1 := ih acc hAcc m (by simp at hi; omega)
          have hfold_mono : ∀ (ys : List Nat) (x y : Nat), x ≤ y → ys.foldl max x ≤ ys.foldl max y := by
            intro ys; induction ys with
            | nil => intro _ _ h; exact h
            | cons z zs ihz => intro x y h; exact ihz _ _ (max_le_max_right z h)
          have h2 := hfold_mono ((rest.take m).map (firstAppearMapAux rest acc).idxOf) 0
            (max 0 ((firstAppearMapAux rest acc).idxOf a)) (Nat.zero_le _)
          omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          have hnot : a ∉ acc := fun hm => ha (List.contains_iff_mem.mpr hm)
          have hAcc' : (acc ++ [a]).Nodup := List.nodup_append.mpr ⟨hAcc, List.nodup_singleton a,
            fun x hx y hy hxy => hnot (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
          have h1 := ih (acc ++ [a]) hAcc' m (by simp at hi; omega)
          have hmp := firstAppearMapAux_props rest (acc ++ [a]) hAcc'
          have hA_idx : (firstAppearMapAux rest (acc ++ [a])).idxOf a = acc.length := by
            have hle : acc.length < (firstAppearMapAux rest (acc ++ [a])).length := by
              have hsub : (acc ++ [a]).toFinset ⊆ (firstAppearMapAux rest (acc ++ [a])).toFinset :=
                fun x hx => List.mem_toFinset.mpr (hmp.2.1 x (List.mem_toFinset.mp hx))
              have hc := Finset.card_le_card hsub; rw [List.toFinset_card_of_nodup hAcc'] at hc
              have := hc.trans (List.toFinset_card_le _); simp at this; omega
            have hG := hmp.2.2.2.2 acc.length (by simp)
            rw [getD0_eq hle, getD0_eq (by simp)] at hG; simp at hG
            have hIdx0 := List.Nodup.idxOf_getElem hmp.1 acc.length hle
            rwa [hG] at hIdx0
          have hfold_max : ∀ (ys : List Nat) (x y : Nat), max x (ys.foldl max y) = ys.foldl max (max x y) := by
            intro ys; induction ys with
            | nil => intro _ _; rfl
            | cons z zs ihz => intro x y; simp only [List.foldl_cons]; rw [ihz, ← max_assoc]
          have hfold_ge : ∀ (ys : List Nat) (x : Nat), x ≤ ys.foldl max x := by
            intro ys; induction ys with
            | nil => intro _; exact le_rfl
            | cons z zs ihz => intro x; simp only [List.foldl_cons]; exact (le_max_left x z).trans (ihz _)
          have hEq : max acc.length (((rest.take m).map (firstAppearMapAux rest (acc ++ [a])).idxOf).foldl max 0) =
              ((rest.take m).map (firstAppearMapAux rest (acc ++ [a])).idxOf).foldl max acc.length := by
            have hfm := hfold_max ((rest.take m).map (firstAppearMapAux rest (acc ++ [a])).idxOf) acc.length 0
            rwa [Nat.max_zero] at hfm
          have hge := hfold_ge ((rest.take m).map (firstAppearMapAux rest (acc ++ [a])).idxOf) acc.length
          simp only [List.length_append, List.length_singleton] at h1
          rw [Nat.zero_max, hA_idx]; omega
  refine ⟨hNd, hLen, hSub', hSurj', hIdxLt, hIdxInj, by simp [rel], ?_, fun i hi => ?_⟩
  · cases W with | nil => simp at hPos | cons a rest =>
    simp only [rel, List.map_cons, List.getD_cons_zero]
    unfold mp firstAppearMapAux; simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have hmp := firstAppearMapAux_props rest [a] (List.nodup_singleton a)
    have hG := hmp.2.2.2.2 0 (by simp)
    have hle : 0 < (firstAppearMapAux rest [a]).length := List.length_pos_of_mem (hmp.2.1 a (by simp))
    rw [getD0_eq hle] at hG; simp at hG
    change (firstAppearMapAux rest [a]).idxOf a = 0
    have hIdx0 := List.Nodup.idxOf_getElem hmp.1 0 hle
    rwa [hG] at hIdx0
  · have h1 := hFirst W [] List.nodup_nil i hi
    simp only [List.length_nil] at h1
    have hLHS : rel.getD i 0 = mp.idxOf (W.getD i 0) := by
      simp only [rel, List.getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    have hRHS : rel.take i = (W.take i).map mp.idxOf := List.map_take.symm
    change mp.idxOf (W.getD i 0) ≤ max 0 (((W.take i).map mp.idxOf).foldl max 0) + 1 at h1
    rw [hLHS, hRHS]; omega

/-- Normalize ANY valid closed walk `W` on `Fin d` into a template `T ∈ d{4,5}WalkTemplates f`
via a cyclic shift `sh < W.length` and a bijection `mp: List Nat` (`mp.Nodup, mp.length = d`). -/
theorem walk_matches_template {d f s : Nat} (hd : 0 < d) (hs : 1 ≤ s)
    (hCheck : (searchNCWalks d s).all (fun U => !validOnewayForF f U || isRotRelabelOfSome U (
      if d == 4 then d4WalkTemplates f else d5WalkTemplates f)) = true)
    {W : List Nat} (hLen : W.length = s) (hLt : ∀ x ∈ W, x < d) (hSurj : ∀ v < d, v ∈ W)
    (hNe : ∀ i, i < s → W.getD i 0 ≠ W.getD ((i + 1) % s) 0)
    (hDirNd : (walkDirEdges W).Nodup) (hNoCross : hasCrossingList W = false)
    (hOw : validOnewayForF f W = true) :
    ∃ (sh : Nat) (mp : List Nat) (T : List Nat),
      sh < s ∧ T ∈ (if d == 4 then d4WalkTemplates f else d5WalkTemplates f) ∧
      mp.Nodup ∧ mp.length = d ∧ (∀ x ∈ mp, x < d) ∧
      (W.drop sh ++ W.take sh).map mp.idxOf = T := by
  have hPos : 0 < W.length := by omega
  obtain ⟨hMpNd, hMpLen, hMpLt, hMpSurj, hIdxLt, hIdxInj, hRelLen, hRel0, hRelFA⟩ :=
    firstAppear_rel_props hPos hLt hSurj
  let mp0 := firstAppearMapAux W []
  let rel := W.map mp0.idxOf
  have hRelG (i : Nat) (hi : i < s) : rel.getD i 0 = mp0.idxOf (W.getD i 0) := by
    simp only [rel, List.getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : i < W.length),
      Option.map_some, Option.getD_some]
  have hMemW (t : Nat) (ht : t < s) : W.getD t 0 ∈ W := by
    rw [getD0_eq (by omega)]; exact List.getElem_mem _
  have hRelMem : ∀ x ∈ rel, x < d := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hIdxLt y hy
  have hRelSurj : ∀ v < d, v ∈ rel := fun v hv => by
    have hvM : v < mp0.length := by change v < (firstAppearMapAux W []).length; omega
    have hVlt := hMpLt (mp0[v]'hvM) (List.getElem_mem hvM)
    refine List.mem_map.mpr ⟨mp0[v]'hvM, hSurj _ hVlt, List.Nodup.idxOf_getElem hMpNd v hvM⟩
  have hRelNe : ∀ i, i + 1 < s → rel.getD i 0 ≠ rel.getD (i + 1) 0 := fun i hi heq => by
    rw [hRelG i (by omega), hRelG (i + 1) hi] at heq
    have := (hIdxInj _ _ (hMemW i (by omega)) (hMemW (i + 1) hi)).mp heq
    exact hNe i (by omega) (by simpa [Nat.mod_eq_of_lt hi] using this)
  have hRelLastNe : rel.getD (s - 1) 0 ≠ 0 := fun heq => by
    have h0eq : mp0.idxOf (W.getD 0 0) = 0 := by rw [← hRelG 0 (by omega), hRel0]
    have heq' : mp0.idxOf (W.getD (s - 1) 0) = mp0.idxOf (W.getD 0 0) := by
      rw [← hRelG (s - 1) (by omega), heq, h0eq]
    have := (hIdxInj _ _ (hMemW (s - 1) (by omega)) (hMemW 0 (by omega))).mp heq'
    exact hNe (s - 1) (by omega) (by simpa [show (s - 1 + 1) % s = 0 by rw [show s - 1 + 1 = s by omega, Nat.mod_self]] using this)
  have hRelLenS : rel.length = s := hRelLen.trans hLen
  have hRelDirNd : (walkDirEdges rel).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [walkDirEdges, List.length_map, List.length_range, hRelLenS] at hi hj
    simp only [walkDirEdges, List.getElem_map, List.getElem_range, hRelLenS, Prod.mk.injEq] at heq
    have heq1 : rel.getD i 0 = rel.getD j 0 := heq.1
    have heq2 : rel.getD ((i + 1) % s) 0 = rel.getD ((j + 1) % s) 0 := heq.2
    rw [hRelG i hi, hRelG j hj] at heq1
    rw [hRelG ((i + 1) % s) (Nat.mod_lt _ (by omega)), hRelG ((j + 1) % s) (Nat.mod_lt _ (by omega))] at heq2
    have h1 := (hIdxInj _ _ (hMemW i hi) (hMemW j hj)).mp heq1
    have h2 := (hIdxInj _ _ (hMemW ((i + 1) % s) (Nat.mod_lt _ (by omega))) (hMemW ((j + 1) % s) (Nat.mod_lt _ (by omega)))).mp heq2
    have hE := (List.nodup_iff_injective_getElem.mp hDirNd) (a₁ := ⟨i, by simp [walkDirEdges, hLen, hi]⟩)
      (a₂ := ⟨j, by simp [walkDirEdges, hLen, hj]⟩) (by simp only [walkDirEdges, List.getElem_map, List.getElem_range, hLen, Prod.mk.injEq]; exact ⟨h1, h2⟩)
    have hVal : i = j := congrArg Fin.val hE
    exact Fin.ext hVal
  have hRelNoCr : hasCrossingList rel = false := by
    by_contra hne
    have hT : hasCrossingList rel = true := by cases h : hasCrossingList rel <;> simp_all
    unfold hasCrossingList at hT
    simp only [hRelLenS, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hT
    obtain ⟨t1, ht1, t2, ht2, ⟨h12, hne21⟩, t3, ht3, ⟨h23, h31⟩, t4, ht4, h34, h42⟩ := hT
    rw [hRelG t1 ht1, hRelG t2 ht2] at hne21
    rw [hRelG t3 ht3, hRelG t1 ht1] at h31
    rw [hRelG t4 ht4, hRelG t2 ht2] at h42
    have hCr : hasCrossingList W = true := by
      unfold hasCrossingList; simp only [hLen, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨t1, ht1, t2, ht2, ⟨h12, fun h => hne21 (by rw [h])⟩,
        t3, ht3, ⟨h23, (hIdxInj _ _ (hMemW t3 ht3) (hMemW t1 ht1)).mp h31⟩,
        t4, ht4, h34, (hIdxInj _ _ (hMemW t4 ht4) (hMemW t2 ht2)).mp h42⟩
    rw [hCr] at hNoCross; cases hNoCross
  have hRelOw : onewayCount rel = onewayCount W := by
    unfold onewayCount; dsimp only
    have hMemE (a b : Nat) (ha : a ∈ W) (hb : b ∈ W) :
        (mp0.idxOf a, mp0.idxOf b) ∈ walkDirEdges rel ↔ (a, b) ∈ walkDirEdges W := by
      simp only [walkDirEdges, List.mem_map, List.mem_range, hRelLenS, hLen, Prod.mk.injEq]
      constructor
      · rintro ⟨t, ht, h1, h2⟩
        rw [hRelG t ht] at h1; rw [hRelG ((t + 1) % s) (Nat.mod_lt _ (by omega))] at h2
        exact ⟨t, ht, (hIdxInj _ _ (hMemW t ht) ha).mp h1,
          (hIdxInj _ _ (hMemW ((t + 1) % s) (Nat.mod_lt _ (by omega))) hb).mp h2⟩
      · rintro ⟨t, ht, h1, h2⟩
        exact ⟨t, ht, by rw [hRelG t ht, h1], by rw [hRelG ((t + 1) % s) (Nat.mod_lt _ (by omega)), h2]⟩
    have hWDE_rel : walkDirEdges rel = (walkDirEdges W).map (fun (u, v) => (mp0.idxOf u, mp0.idxOf v)) := by
      simp only [walkDirEdges, hRelLenS, hLen, List.map_map]
      apply List.map_congr_left
      intro t ht; have ht' := List.mem_range.mp ht
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨hRelG t ht', hRelG ((t + 1) % s) (Nat.mod_lt _ (by omega))⟩
    have hMap : (walkDirEdges rel).filter (fun (u, v) => !(walkDirEdges rel).contains (v, u)) =
        ((walkDirEdges W).filter (fun (u, v) => !(walkDirEdges W).contains (v, u))).map (fun (u, v) => (mp0.idxOf u, mp0.idxOf v)) := by
      rw [hWDE_rel, List.filter_map]; congr 1
      apply List.filter_congr
      intro ⟨a, b⟩ hab
      simp only [walkDirEdges, hLen, List.mem_map, List.mem_range, Prod.mk.injEq] at hab
      obtain ⟨t, ht', hEq1, hEq2⟩ := hab
      have ha : a ∈ W := hEq1 ▸ hMemW t ht'
      have hb : b ∈ W := hEq2 ▸ hMemW ((t + 1) % s) (Nat.mod_lt _ (by omega))
      simp only [Function.comp_apply]
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      rw [← hWDE_rel]; exact hMemE b a hb ha
    rw [hMap, List.length_map]
  have hInSearch := mem_searchNCWalks hd hs hRelLenS hRel0 hRelMem hRelSurj hRelNe hRelLastNe hRelDirNd hRelNoCr
    (fun i hi => hRelFA i (by omega))
  have hOk := List.all_eq_true.mp hCheck rel hInSearch
  have hVO : validOnewayForF f rel = true := by unfold validOnewayForF at hOw ⊢; rwa [hRelOw]
  simp only [hVO, Bool.not_true, Bool.false_or] at hOk
  unfold isRotRelabelOfSome at hOk
  simp only [List.any_eq_true, List.mem_range, hRelLenS] at hOk
  obtain ⟨sh, hShLt, T, hTMem, hMatch⟩ := hOk
  unfold isRotRelabelMatch at hMatch; simp only [beq_iff_eq] at hMatch
  let rotW := W.drop sh ++ W.take sh
  let mp1 := firstAppearMapAux (rotW.map mp0.idxOf) []
  let mp := mp1.map fun k => mp0.getD k 0
  have hRotLen : rotW.length = s := by simp [rotW, List.length_append, List.length_drop, List.length_take, hLen]; omega
  have hRotMap : rel.drop sh ++ rel.take sh = rotW.map mp0.idxOf := by
    simp [rel, rotW, List.map_drop, List.map_take]
  obtain ⟨h1Nd, h1Len, h1Lt, h1Surj, _, _, _, _, _⟩ :=
    firstAppear_rel_props (W := rotW.map mp0.idxOf) (d := d) (by simp [hRotLen]; omega)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hIdxLt y (by
        rcases List.mem_append.mp hy with h | h
        · exact List.mem_of_mem_drop h
        · exact List.mem_of_mem_take h))
      (fun v hv => by
        obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp (hRelSurj v hv)
        refine List.mem_map.mpr ⟨y, ?_, hyEq⟩
        by_cases h1 : y ∈ W.drop sh; · exact List.mem_append_left _ h1
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          refine List.mem_append_right _ ?_
          have hiLt : i < sh := by
            by_contra hge; exact h1 (by
              have : W[i]'hi = (W.drop sh)[i - sh]'(by simp; omega) := by simp [List.getElem_drop, show sh + (i - sh) = i by omega]
              exact this ▸ List.getElem_mem _)
          have : W[i]'hi = (W.take sh)[i]'(by simp; omega) := by simp [List.getElem_take]
          exact this ▸ List.getElem_mem _)
  have hNdMp : mp.Nodup := (List.nodup_map_iff_inj_on h1Nd).mpr fun k1 hk1 k2 hk2 hEq => by
    have h1 : k1 < mp0.length := by rw [hMpLen]; exact h1Lt k1 hk1
    have h2 : k2 < mp0.length := by rw [hMpLen]; exact h1Lt k2 hk2
    rw [getD0_eq h1, getD0_eq h2] at hEq
    exact (List.Nodup.getElem_inj_iff hMpNd).mp hEq
  have hEqX_aux (x : Nat) (hxW : x ∈ W) : mp.getD (mp1.idxOf (mp0.idxOf x)) 0 = x := by
    have hK : mp1.idxOf (mp0.idxOf x) < mp1.length := List.idxOf_lt_length_of_mem (h1Surj _ (hIdxLt x hxW))
    have hLt0 : mp0.idxOf x < mp0.length := by rw [hMpLen]; exact hIdxLt x hxW
    simp only [mp, List.getD, List.getElem?_map, List.getElem?_eq_getElem hK, Option.map_some, Option.getD_some,
      List.getElem_idxOf, List.getElem?_eq_getElem hLt0]
  refine ⟨sh, mp, T, hShLt, hTMem, hNdMp, by simp only [mp, List.length_map]; exact h1Len, fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hkLt : k < mp0.length := by rw [hMpLen]; exact h1Lt k hk
    rw [getD0_eq hkLt]; exact hMpLt _ (List.getElem_mem hkLt), ?_⟩
  · rw [← hMatch, hRotMap, List.map_map]; apply List.map_congr_left
    intro x hx
    have hxW : x ∈ W := by rcases List.mem_append.mp hx with h | h; exact List.mem_of_mem_drop h; exact List.mem_of_mem_take h
    have hK : mp1.idxOf (mp0.idxOf x) < mp1.length := List.idxOf_lt_length_of_mem (h1Surj _ (hIdxLt x hxW))
    have hMpLt' : mp1.idxOf (mp0.idxOf x) < mp.length := by simp [mp, hK]
    have hElem : mp[mp1.idxOf (mp0.idxOf x)]'hMpLt' = x := by rw [← getD0_eq hMpLt']; exact hEqX_aux x hxW
    have hIdxEq := List.Nodup.idxOf_getElem hNdMp (mp1.idxOf (mp0.idxOf x)) hMpLt'
    rw [hElem] at hIdxEq; exact hIdxEq

/-- Finite `ddd`-face decomposition checker for a canonical outerplanar template `T`:
every valid `f`-subset of `3`-subsets of `Fin d` partitioning the one-way edges of `T`
(with every non-one-way edge inside the `f` triangles appearing in exactly `2` triangles)
yields a `(dddDegVec, chordEdges)` listed in `expected`. -/
def allTriples (d : Nat) : List (Nat × Nat × Nat) :=
  (List.range d).flatMap fun a =>
    (List.range d).flatMap fun b =>
      (List.range d).filterMap fun c =>
        if a < b && b < c then some (a, b, c) else none

def triHasVert (t : Nat × Nat × Nat) (v : Nat) : Bool :=
  t.1 == v || t.2.1 == v || t.2.2 == v

def triEdges (t : Nat × Nat × Nat) : List (Nat × Nat) :=
  [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

def normPair (u v : Nat) : Nat × Nat := if u ≤ v then (u, v) else (v, u)

def onewayUndir (W : List Nat) : List (Nat × Nat) :=
  let es := walkDirEdges W
  (es.filter fun (u, v) => !es.contains (v, u)).map fun (u, v) => normPair u v

def chooseK {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (chooseK k xs).map (x :: ·) ++ chooseK (k + 1) xs

def checkDDDCoversMatch (d f : Nat) (W : List Nat)
    (expected : List (List Nat × List (Nat × Nat))) : Bool :=
  let ow := onewayUndir W
  (chooseK f (allTriples d)).all fun ts =>
    let owOk := ow.all fun e => (ts.filter fun t => (triEdges t).contains e).length == 1
    let tOk := ts.all fun t => (triEdges t).any fun e => ow.contains e
    let allTE := (ts.flatMap triEdges).eraseDups
    let chOk := allTE.all fun e => ow.contains e || (ts.filter fun t => (triEdges t).contains e).length == 2
    if owOk && tOk && chOk then
      let degs := (List.range d).map fun v => (ts.filter fun t => triHasVert t v).length
      let chords := allTE.filter fun e => !ow.contains e
      expected.any fun (ed, ec) => degs == ed && chords.all (fun e => ec.contains e) && ec.all (fun e => chords.contains e)
    else true

theorem d4_f1_ddd_ok :
    checkDDDCoversMatch 4 1 [0, 1, 0, 2, 3] [([1, 0, 1, 1], [])] = true := by native_decide

theorem d4_f2_ddd_ok :
    checkDDDCoversMatch 4 2 [0, 1, 2, 3]
      [([2, 1, 2, 1], [(0, 2)]), ([1, 2, 1, 2], [(1, 3)])] = true := by native_decide

theorem d5_f1_a_ddd_ok :
    checkDDDCoversMatch 5 1 [0, 1, 0, 2, 0, 3, 4] [([1, 0, 0, 1, 1], [])] = true := by native_decide

theorem d5_f1_b_ddd_ok :
    checkDDDCoversMatch 5 1 [0, 1, 0, 2, 3, 2, 4] [([1, 0, 1, 0, 1], [])] = true := by native_decide

theorem d5_f1_c_ddd_ok :
    checkDDDCoversMatch 5 1 [0, 1, 0, 2, 3, 4, 2] [([0, 0, 1, 1, 1], [])] = true := by native_decide

theorem d5_f2_a_ddd_ok :
    checkDDDCoversMatch 5 2 [0, 1, 0, 2, 3, 4]
      [([2, 0, 1, 2, 1], [(0, 3)]), ([1, 0, 2, 1, 2], [(2, 4)])] = true := by native_decide

theorem d5_f2_b_ddd_ok :
    checkDDDCoversMatch 5 2 [0, 1, 2, 0, 3, 4] [([2, 1, 1, 1, 1], [])] = true := by native_decide

theorem d5_f3_ddd_ok :
    checkDDDCoversMatch 5 3 [0, 1, 2, 3, 4]
      [([3, 1, 2, 2, 1], [(0, 2), (0, 3)]),
       ([1, 3, 1, 2, 2], [(1, 3), (1, 4)]),
       ([2, 1, 3, 1, 2], [(0, 2), (2, 4)]),
       ([2, 2, 1, 3, 1], [(0, 3), (1, 3)]),
       ([1, 2, 2, 1, 3], [(1, 4), (2, 4)])] = true := by native_decide

/-! ### Section 3: Disambiguation-Safe Full-Catalog `sid` Witness & `k3TreeHigherDCatalog` -/

/-- Return ALL `(sid, sk, sh, mir)` in `b` (`sid ∈ b.dom.sids`) whose `sk.hShell` matches
`hPhys` up to dihedral symmetry — avoiding any `canonHShell` collision ambiguity on `d = 4, 5`. -/
def matchingSidsByHShell (b : PartitionTreeBundle) (hPhys : Array Nat) :
    List (Nat × DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta × Nat × Bool) :=
  b.dom.sids.filterMap fun sid =>
    match findSkelBySid b.skels sid with
    | none => none
    | some sk =>
      match DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findDihedralAlignment sk.hShell hPhys with
      | none => none
      | some (sh, mir) => some (sid, sk, sh, mir)

/-- Soundness and completeness of `matchingSidsByHShell`. -/
theorem mem_matchingSidsByHShell_iff (b : PartitionTreeBundle) (hPhys : Array Nat)
    (sid : Nat) (sk : DiskCovering.N30.Lower.Residual.CyclicDP.Verifier.SkelMeta) (sh : Nat) (mir : Bool) :
    (sid, sk, sh, mir) ∈ matchingSidsByHShell b hPhys ↔
      sid ∈ b.dom.sids ∧
      findSkelBySid b.skels sid = some sk ∧
      DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findDihedralAlignment sk.hShell hPhys = some (sh, mir) := by
  unfold matchingSidsByHShell
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨sid', hMem, hF⟩
    cases h1 : findSkelBySid b.skels sid' with
    | none => rw [h1] at hF; simp at hF
    | some sk' =>
      rw [h1] at hF; dsimp only at hF
      cases h2 : DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findDihedralAlignment sk'.hShell hPhys with
      | none => rw [h2] at hF; simp at hF
      | some p =>
        rcases p with ⟨sh', mir'⟩
        rw [h2] at hF; simp only [Option.some.injEq, Prod.mk.injEq] at hF
        rcases hF with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hMem, h1, h2⟩
  · rintro ⟨hMem, h1, h2⟩
    exact ⟨sid, hMem, by simp [h1, h2]⟩

/-- Full-catalog `sid` witness avoiding any `canonHShell` ambiguity:
exports the owning bundle `b`, its exact `(B, K, d, cSS)`, AND a nonempty
`matchingSidsByHShell b hPhys` containing every dihedral-equivalent `sid ∈ b.dom.sids`. -/
theorem ptreeFullSidWitness_of_canon_mem
    {pis : List Nat} {target : List (List Nat)}
    (hOk : checkPTreeGroupCoversCanonList pis target = true)
    {hPhys : Array Nat} (hPos : 0 < hPhys.size) (hMem : canonHShell hPhys ∈ target) :
    ∃ (pi : Nat) (hPiLt : pi < PartitionTree.ptreePayloads.size) (b : PartitionTreeBundle),
      pi ∈ pis ∧
      decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hPiLt) = some b ∧
      checkPTreeCatalogCoversHShell b hPhys = true ∧
      ∃ sid sk sh mir,
        (sid, sk, sh, mir) ∈ matchingSidsByHShell b hPhys ∧
        checkHShellDihedralEq sk.hShell hPhys sh mir = true := by
  obtain ⟨pi, hPiLt, b, hPiMem, hDec, hCat⟩ := ptreeCatalogCovers_of_canon_mem hOk hPos hMem
  refine ⟨pi, hPiLt, b, hPiMem, hDec, hCat, ?_⟩
  unfold checkPTreeCatalogCoversHShell at hCat
  obtain ⟨matchRes, hMatch⟩ := Option.isSome_iff_exists.mp hCat
  unfold DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findPTreeSkelCatalogMatch at hMatch
  obtain ⟨sid, hSidMem, hSome⟩ := List.exists_of_findSome?_eq_some hMatch
  cases hFind : findSkelBySid b.skels sid with
  | none => rw [hFind] at hSome; simp at hSome
  | some sk =>
    rw [hFind] at hSome; dsimp only at hSome
    cases hAl : DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findDihedralAlignment sk.hShell hPhys with
    | none => rw [hAl] at hSome; simp at hSome
    | some p =>
      rcases p with ⟨sh, mir⟩
      refine ⟨sid, sk, sh, mir,
        (mem_matchingSidsByHShell_iff b hPhys sid sk sh mir).mpr ⟨hSidMem, hFind, hAl⟩, ?_⟩
      unfold DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.findDihedralAlignment at hAl
      simpa using List.find?_some hAl

/-- Exact `FlowDuality`-derived deep-degree bounds for the `2` `c1 = 1` higher-`d`
`k3Tree` cells (`md[26]` from `fd[129, 133, 161]`, `md[71]` from `fd[132]`):
`md[25]`, `md[70]`, and `md[28]` require no extra degree hypotheses. -/
structure K3HigherDEarDegBounds : Prop where
  md26_f1_deg56 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → shellCount D = 10 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 →
      ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6
  md26_f2_deg47_no477 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 16 → shellCount D = 10 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 →
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
      ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
          z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
          siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7)
  md71_f2_deg46 :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      D.m = 30 → D.B = 17 → shellCount D = 9 → deepCount D = 4 →
      singlePocketCount D = 1 → doublePocketCount D = 0 →
      singleEarCount D = 0 → quadCapCount D = 0 →
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 →
      ∀ z ∈ DeepSites D, siteDegree D z ≤ 6

/-- Canonical `hShell` list for `pi = 58` (`md[26]`, `f = 2`, `gCore = 3 ∨ gTip = 3`). -/
def pi58CanonList : List (List Nat) :=
  [[2, 4, 3, 4, 3, 4, 3, 3, 4, 5], [2, 4, 3, 4, 3, 4, 3, 4, 3, 5],
   [2, 4, 3, 4, 4, 3, 3, 4, 3, 5], [2, 4, 4, 3, 3, 4, 3, 4, 3, 5],
   [2, 4, 4, 3, 3, 4, 4, 3, 3, 5], [2, 4, 4, 3, 4, 3, 3, 4, 3, 5],
   [2, 4, 4, 3, 4, 3, 3, 4, 4, 4], [2, 4, 4, 3, 4, 3, 4, 3, 3, 5],
   [2, 4, 4, 3, 4, 3, 4, 3, 4, 4], [2, 5, 3, 3, 4, 3, 4, 3, 3, 5]]

theorem md26_f2_pi58_ok :
    checkPTreeGroupCoversCanonList [58] pi58CanonList = true := by native_decide

/-- Helper building `K3TreeCatalogRow` on higher-`d` (`md[25, 26, 28, 70, 71]`) cells
directly from `ptreeCatalogCovers_of_canon_mem`, also guaranteeing `pi ≠ 47`. -/
noncomputable def mkHigherDCatalogRow
    {D : RadialStrictVoronoiCover 30 radius}
    {hT : ResidualTarget D} {box : DomainBox} {hInBox : extractDomainPoint D ∈ box}
    {haHi : box.a.hi ≤ 0} {e : K3TreeSubBoxEntry}
    {hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size}
    {hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true}
    {pis : List Nat} {target : List (List Nat)}
    (hSub : ∀ pi ∈ pis, pi ∈ e.ptreeIdxs)
    (hNe47 : ∀ pi ∈ pis, pi ≠ 47)
    (hOk : checkPTreeGroupCoversCanonList pis target = true)
    {K0 : Nat} (hK0 : shellCount D = K0) (hK0Pos : 0 < K0)
    (hMem : canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT
      (attachedLeafCount_zero_of_domainBox hInBox haHi) hK0 0 false) ∈ target) :
    K3TreeCatalogRow D hT box hInBox haHi e hIdxLe hReal := by
  let ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hSz : (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK0 0 false).size = K0 := by
    simp [DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell, DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization.extractedHShell]
  have hEx := ptreeCatalogCovers_of_canon_mem hOk (by rw [hSz]; exact hK0Pos) hMem
  let pi := Classical.choose hEx
  have hSp1 := Classical.choose_spec hEx
  let b := Classical.choose (Classical.choose_spec hSp1)
  have ⟨hPiPis, hDec, hCat0⟩ := Classical.choose_spec (Classical.choose_spec hSp1)
  have hPiMem : pi ∈ e.ptreeIdxs := hSub pi hPiPis
  have hShellEq : ∀ (K1 K2 : Nat) (h1 : shellCount D = K1) (h2 : shellCount D = K2),
      DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 h1 0 false =
      DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 h2 0 false :=
    fun _ _ h1 h2 => by subst h1; cases h2; rfl
  exact {
    ptIdx := pi, hPtMem := hPiMem, b := b, hPtDec := hDec
    hGMax47 := fun h47 => (hNe47 pi hPiPis h47).elim
    hCat := by dsimp only; rw [hShellEq _ _ _ hK0]; exact hCat0 }

/-- Honest remaining walk-profile extraction contract for the `5` higher-`d` `k3Tree`
cells (`md[25, 26, 28, 70, 71]`, `11/20` sub-boxes): all `10` real-catalog `native_decide`
coverage theorems (`0` missing!) and `ptreeFullSidWitness_of_canon_mem` are proved
unconditionally in this module. -/
structure K3HigherDProfileExtraction : Prop where
  md25_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 16)
      (hK : shellCount D = 10) (_ : deepCount D = 4)
      (_ : singlePocketCount D = 0) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 9) →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
        enumD4Clean 10 4 9
  md70_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 17)
      (hK : shellCount D = 9) (_ : deepCount D = 4)
      (_ : singlePocketCount D = 0) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 9) →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
        enumD4Clean 9 4 9
  md28_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 16)
      (hK : shellCount D = 9) (_ : deepCount D = 5)
      (_ : singlePocketCount D = 0) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3 →
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 9) →
      (∀ d1 ∈ DeepSites D, ∀ d2 ∈ DeepSites D,
        VoronoiAdjacent D.center d1 d2 → siteDegree D d1 = 4 → siteDegree D d2 = 4 → False) →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
        enumD5Clean 9 4 9 true
  md26_f1_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 16)
      (hK : shellCount D = 10) (_ : deepCount D = 4)
      (_ : singlePocketCount D = 1) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 →
      (∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6) →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
        addOneEarHShell (enumD4ByF 1 9 5 6 false false)
  md26_f2_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 16)
      (hK : shellCount D = 10) (_ : deepCount D = 4)
      (_ : singlePocketCount D = 1) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 →
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 7) →
      ¬ (∃ z0 ∈ DeepSites D, ∃ z1 ∈ DeepSites D, ∃ z2 ∈ DeepSites D,
          z0 ≠ z1 ∧ z0 ≠ z2 ∧ z1 ≠ z2 ∧
          siteDegree D z0 = 4 ∧ siteDegree D z1 = 7 ∧ siteDegree D z2 = 7) →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
        addOneEarHShell (enumD4ByF 2 9 4 7 false true)
  md26_f2_pi58_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 16)
      (hK : shellCount D = 10) (_ : deepCount D = 4)
      (_ : singlePocketCount D = 1) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈ pi58CanonList
  md71_f2_mem :
    ∀ (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
      (ha0 : attachedLeafCount D = 0) (_ : D.m = 30) (_ : D.B = 17)
      (hK : shellCount D = 9) (_ : deepCount D = 4)
      (_ : singlePocketCount D = 1) (_ : doublePocketCount D = 0)
      (_ : singleEarCount D = 0) (_ : quadCapCount D = 0),
      (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 →
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 6) →
      canonHShell (DiskCovering.N30.Lower.Residual.CyclicDP.ExclusionBridge.canonicalDihedralHShell D hT ha0 hK 0 false) ∈
        addOneEarHShell (enumD4ByF 2 8 4 6 false false)

/-- Exact `(m, c1, c2, f)` bounds on all `actualKernelSubBoxes .k3Tree` rows. -/
theorem k3Tree_higherD_box_counts_ok :
    (actualKernelSubBoxes .k3Tree).all (fun (_, box) =>
      (box.m.lo == 30) && (box.m.hi == 30) &&
      (box.e1.lo == 0) && (box.e1.hi == 0) &&
      (box.e2.lo == 0) && (box.e2.hi == 0) &&
      (if box.d.lo == 4 && box.gTip.hi == 0 then
        (box.c1.lo == 0) && (box.c1.hi == 0) && (box.c2.lo == 0) && (box.c2.hi == 0)
      else if box.d.lo == 5 then
        (box.c1.lo == 0) && (box.c1.hi == 0) && (box.c2.lo == 0) && (box.c2.hi == 0) &&
        (box.f.hi ≤ 3)
      else if box.d.lo == 4 && (box.gTip.hi == 2 || box.gTip.hi == 3) then
        (box.c1.lo == 1) && (box.c1.hi == 1) && (box.c2.lo == 0) && (box.c2.hi == 0) &&
        (box.f.lo == box.f.hi)
      else true)) = true := by
  decide +kernel

/-- Discharges `PartitionTree.SkeletonExtract.K3TreeHigherDCatalog` across all `5/5` higher-`d`
`k3Tree` cells (`md[25, 26, 28, 70, 71]`, `11/11` sub-boxes) from `K3HigherDProfileExtraction`
+ `K3HigherDEarDegBounds` (with `hBoxF` / `hGTip` supplied cleanly by `treeEntryMatchesBox`). -/
theorem k3TreeHigherDCatalog_of_profiles
    (hProf : K3HigherDProfileExtraction)
    (hEarDeg : K3HigherDEarDegBounds)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
    (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable)
    (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true)
    (hCell : e.cellIdx ∈ [25, 26, 28, 70, 71]) :
    Nonempty (K3TreeCatalogRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal) := by
  have haHi := (k3Tree_subBox_params hMem).1
  have ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
  have hp := domainPoint_mem_props hInBox
  have hfMem : box.f.lo ≤ (dddFaceCount D : Int) ∧ (dddFaceCount D : Int) ≤ box.f.hi := by
    have hM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff _ _).mp hInBox
    have hf := hM.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
      Bool.and_eq_true] at hf
    exact ⟨of_decide_eq_true hf.1, of_decide_eq_true hf.2⟩
  have hFCardEq : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = dddFaceCount D :=
    dddFaces_card_eq_dddFaceCount D
  have hCntBox := List.all_eq_true.mp k3Tree_higherD_box_counts_ok (spec, box) hMem
  simp only [Bool.and_eq_true, beq_iff_eq] at hCntBox
  rcases hCntBox with ⟨⟨⟨⟨⟨⟨hmL, hmH⟩, he1L⟩, he1H⟩, hq0L⟩, hq0H⟩, hc⟩
  have hm30 : D.m = 30 := by rcases hp.1 with ⟨h1, h2⟩; omega
  have he1_0 : singleEarCount D = 0 := by rcases hp.2.2.2.2.1 with ⟨h1, h2⟩; omega
  have hq0_0 : quadCapCount D = 0 := by rcases hp.2.2.2.2.2.1 with ⟨h1, h2⟩; omega
  have hCaps := deep_star_deg_cap_unconditional_of_cover D hT hm30
  have hBoxM := hMatch; unfold treeEntryMatchesBox at hBoxM
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBoxM
  have hGTipHi : box.gTip.hi = e.gTipHi := hBoxM.1.1.1.1.1.1.1.1.1.2.symm
  have hFLo : box.f.lo = e.fLo := hBoxM.1.1.1.1.1.1.1.1.2.symm
  have hFHi : box.f.hi = e.fHi := hBoxM.1.1.1.1.1.1.1.2.symm
  have hBLo (pi : Nat) (hPi : pi ∈ e.ptreeIdxs) (Bexp Kexp Dexp : Nat)
      (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
        | some b => b.dom.B == Bexp && b.dom.K == Kexp && b.dom.d == Dexp
        | none => false) = true) :
      D.B = Bexp ∧ shellCount D = Kexp ∧ deepCount D = Dexp ∧ box.d.lo = Dexp := by
    have hL := hIdxLe pi hPi; rw [Array.getElem?_eq_getElem hL, Option.bind_some] at hOk
    cases hD : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hL) with
    | none => rw [hD] at hOk; cases hOk
    | some b =>
      simp only [hD, Bool.and_eq_true, beq_iff_eq] at hOk
      have hS := k3TreePTreeReal_sound (hReal pi hPi) hL rfl hD
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hC0 (hdL : box.d.lo = 4 ∧ box.gTip.hi = 0 ∨ box.d.lo = 5) :
      singlePocketCount D = 0 ∧ doublePocketCount D = 0 := by
    rcases hp.2.2.2.2.2.2.2.1 with ⟨c1l, c1h⟩
    rcases hp.2.2.2.2.2.2.2.2.1 with ⟨c2l, c2h⟩
    rcases hdL with ⟨h1, h2⟩ | h1
    · simp [h1, h2] at hc; exact ⟨by omega, by omega⟩
    · simp [h1] at hc; exact ⟨by omega, by omega⟩
  have hC1 (h1 : box.d.lo = 4) (h2 : box.gTip.hi = 2 ∨ box.gTip.hi = 3) :
      singlePocketCount D = 1 ∧ doublePocketCount D = 0 := by
    rcases hp.2.2.2.2.2.2.2.1 with ⟨c1l, c1h⟩
    rcases hp.2.2.2.2.2.2.2.2.1 with ⟨c2l, c2h⟩
    rcases h2 with h2 | h2 <;> (simp [h1, h2] at hc; exact ⟨by omega, by omega⟩)
  have hCases :
      e = ⟨25, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2], [0, 15, 16], []⟩ ∨
      e = ⟨25, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [12, 13, 14, 15, 16, 17, 18, 19], [3, 4], [], []⟩ ∨
      e = ⟨26, 0, 3, 1, 3, 1, 1, RegimeSet.all, [57], [], [], []⟩ ∨
      e = ⟨26, 0, 2, 1, 2, 2, 2, RegimeSet.all, [63, 58], [], [], []⟩ ∨
      e = ⟨26, 3, 3, 1, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩ ∨
      e = ⟨26, 0, 2, 3, 3, 2, 2, RegimeSet.all, [58], [], [], []⟩ ∨
      e = ⟨28, 0, 3, 0, 0, 0, 3, RegimeSet.bhOnly, [24], [], [], []⟩ ∨
      e = ⟨28, 0, 3, 0, 0, 0, 3, RegimeSet.zOnly, [25], [], [], []⟩ ∨
      e = ⟨70, 0, 3, 0, 0, 0, 2, RegimeSet.bhOnly, [39, 40, 41, 42, 43], [5, 6, 7, 8, 9, 10, 11, 12, 13], [14], []⟩ ∨
      e = ⟨70, 0, 3, 0, 0, 0, 2, RegimeSet.zOnly, [44, 45, 46], [9], [], []⟩ ∨
      e = ⟨71, 0, 3, 1, 3, 2, 2, RegimeSet.all, [59, 60], [], [], []⟩ := by
    simp only [k3TreeSubBoxTable, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; revert hCell; decide)
      | simp
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 0 (by simp) 16 10 4 (by native_decide)
    have ⟨hc1, hc2⟩ := hC0 (Or.inl ⟨hdL, hGTipHi⟩)
    exact ⟨mkHigherDCatalogRow (pis := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (fun _ h => h) (by decide)
      md25_bh_catalog_covers_enumD4_ok hK (by decide)
      (hProf.md25_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 (hCaps.2.1 hB he1_0))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 12 (by simp) 16 10 4 (by native_decide)
    have ⟨hc1, hc2⟩ := hC0 (Or.inl ⟨hdL, hGTipHi⟩)
    exact ⟨mkHigherDCatalogRow (pis := [12, 13, 14, 15, 16, 17, 18, 19]) (fun _ h => h) (by decide)
      md25_z_catalog_covers_enumD4_ok hK (by decide)
      (hProf.md25_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 (hCaps.2.1 hB he1_0))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 57 (by simp) 16 10 4 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
    have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTipHi)
    exact ⟨mkHigherDCatalogRow (pis := [57]) (fun _ h => h) (by decide)
      md26_f1_catalog_covers_enumD4F1Ear_ok hK (by decide)
      (hProf.md26_f1_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf1
        (hEarDeg.md26_f1_deg56 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf1))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 63 (by simp) 16 10 4 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
    have ⟨hc1, hc2⟩ := hC1 hdL (Or.inl hGTipHi)
    have hE := hEarDeg.md26_f2_deg47_no477 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2
    exact ⟨mkHigherDCatalogRow (pis := [63, 58]) (fun _ h => h) (by decide)
      md26_f2_catalog_covers_enumD4F2Ear_ok hK (by decide)
      (hProf.md26_f2_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2 hE.1 hE.2)⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 58 (by simp) 16 10 4 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
    have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTipHi)
    exact ⟨mkHigherDCatalogRow (pis := [58]) (fun _ h => h) (by decide)
      md26_f2_pi58_ok hK (by decide)
      (hProf.md26_f2_pi58_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2)⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 58 (by simp) 16 10 4 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
    have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTipHi)
    exact ⟨mkHigherDCatalogRow (pis := [58]) (fun _ h => h) (by decide)
      md26_f2_pi58_ok hK (by decide)
      (hProf.md26_f2_pi58_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2)⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 24 (by simp) 16 9 5 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf3 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3 := by omega
    have ⟨hc1, hc2⟩ := hC0 (Or.inr hdL)
    exact ⟨mkHigherDCatalogRow (pis := [24]) (fun _ h => h) (by decide)
      md28_bh_catalog_covers_enumD5_ok hK (by decide)
      (hProf.md28_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf3 (hCaps.2.1 hB he1_0)
        (fun d1 h1 d2 h2 ha hg1 hg2 => unconditional_b16_no_adjacent_deg4_deep D hT hm30 hB h1 h2 ha hg1 hg2))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 25 (by simp) 16 9 5 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf3 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card ≤ 3 := by omega
    have ⟨hc1, hc2⟩ := hC0 (Or.inr hdL)
    exact ⟨mkHigherDCatalogRow (pis := [25]) (fun _ h => h) (by decide)
      md28_z_catalog_covers_enumD5_ok hK (by decide)
      (hProf.md28_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf3 (hCaps.2.1 hB he1_0)
        (fun d1 h1 d2 h2 ha hg1 hg2 => unconditional_b16_no_adjacent_deg4_deep D hT hm30 hB h1 h2 ha hg1 hg2))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 39 (by simp) 17 9 4 (by native_decide)
    have ⟨hc1, hc2⟩ := hC0 (Or.inl ⟨hdL, hGTipHi⟩)
    exact ⟨mkHigherDCatalogRow (pis := [39, 40, 41, 42, 43]) (fun _ h => h) (by decide)
      md70_bh_catalog_covers_enumD4_ok hK (by decide)
      (hProf.md70_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 (hCaps.2.2.2.1 hB he1_0))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 44 (by simp) 17 9 4 (by native_decide)
    have ⟨hc1, hc2⟩ := hC0 (Or.inl ⟨hdL, hGTipHi⟩)
    exact ⟨mkHigherDCatalogRow (pis := [44, 45, 46]) (fun _ h => h) (by decide)
      md70_z_catalog_covers_enumD4_ok hK (by decide)
      (hProf.md70_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 (hCaps.2.2.2.1 hB he1_0))⟩
  · have ⟨hB, hK, hd, hdL⟩ := hBLo 59 (by simp) 17 9 4 (by native_decide)
    dsimp only at hGTipHi hFLo hFHi
    have hf2 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 2 := by omega
    have ⟨hc1, hc2⟩ := hC1 hdL (Or.inr hGTipHi)
    exact ⟨mkHigherDCatalogRow (pis := [59, 60]) (fun _ h => h) (by decide)
      md71_f2_catalog_covers_enumD4F2Ear_ok hK (by decide)
      (hProf.md71_f2_mem D hT ha0 hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2
        (hEarDeg.md71_f2_deg46 D hT hm30 hB hK hd hc1 hc2 he1_0 hq0_0 hf2))⟩

/-- Full `10/10` `k3Tree` catalog alignment (all `20/20` sub-boxes): handles all `9`
`d ∈ {2, 3}` rows unconditionally (reusing `PartitionTree.SkeletonExtract`'s `d2/d3` theorems)
and all `11` higher-`d` (`md[25, 26, 28, 70, 71]`) rows via `k3TreeHigherDCatalog_of_profiles`. -/
theorem k3TreeCatalogAlignment_full
    (hProf : K3HigherDProfileExtraction)
    (hEarDeg : K3HigherDEarDegBounds)
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {spec : MultiDeepCellSpec} {box : DomainBox}
    (hMem : (spec, box) ∈ actualKernelSubBoxes .k3Tree)
    (hInBox : extractDomainPoint D ∈ box)
    (iCell : Nat) (e : K3TreeSubBoxEntry) (he : e ∈ k3TreeSubBoxTable)
    (hMatch : treeEntryMatchesBox e iCell box = true)
    (hIdxLe : ∀ idx ∈ e.ptreeIdxs, idx < PartitionTree.ptreePayloads.size)
    (hReal : ∀ idx ∈ e.ptreeIdxs, checkK3TreePTreeReal box idx = true) :
    Nonempty (K3TreeCatalogRow D hT box hInBox (k3Tree_subBox_params hMem).1 e hIdxLe hReal) := by
  by_cases hCell : e.cellIdx ∈ [25, 26, 28, 70, 71]
  · exact k3TreeHigherDCatalog_of_profiles hProf hEarDeg D hT hMem hInBox iCell e he hMatch hIdxLe hReal hCell
  · have haHi := (k3Tree_subBox_params hMem).1
    have ha0 := attachedLeafCount_zero_of_domainBox hInBox haHi
    have hp := domainPoint_mem_props hInBox
    have hfMem : box.f.lo ≤ (dddFaceCount D : Int) ∧ (dddFaceCount D : Int) ≤ box.f.hi := by
      have hM := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff _ _).mp hInBox
      have hf := hM.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
        Bool.and_eq_true] at hf
      exact ⟨of_decide_eq_true hf.1, of_decide_eq_true hf.2⟩
    have hFCardEq : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = dddFaceCount D :=
      dddFaces_card_eq_dddFaceCount D
    have hCntBox := List.all_eq_true.mp k3Tree_higherD_box_counts_ok (spec, box) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hCntBox
    rcases hCntBox with ⟨⟨⟨⟨⟨⟨hmL, hmH⟩, he1L⟩, he1H⟩, hq0L⟩, hq0H⟩, _⟩
    have hm30 : D.m = 30 := by rcases hp.1 with ⟨h1, h2⟩; omega
    have he1_0 : singleEarCount D = 0 := by rcases hp.2.2.2.2.1 with ⟨h1, h2⟩; omega
    have hq0_0 : quadCapCount D = 0 := by rcases hp.2.2.2.2.2.1 with ⟨h1, h2⟩; omega
    have hCntBox' := List.all_eq_true.mp k3Tree_actual_box_counts_ok (spec, box) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hCntBox'
    have hCaps := deep_star_deg_cap_unconditional_of_cover D hT hm30
    have hDegGe4 : ∀ z ∈ DeepSites D, 4 ≤ siteDegree D z :=
      fun z hz => DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (DeepSites_subset_interior D hz)
    have hBoxM := hMatch; unfold treeEntryMatchesBox at hBoxM
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBoxM
    have hGTipHi : box.gTip.hi = e.gTipHi := hBoxM.1.1.1.1.1.1.1.1.1.2.symm
    have hFLo : box.f.lo = e.fLo := hBoxM.1.1.1.1.1.1.1.1.2.symm
    have hFHi : box.f.hi = e.fHi := hBoxM.1.1.1.1.1.1.1.2.symm
    have hBLo (pi : Nat) (hPi : pi ∈ e.ptreeIdxs) (Bexp Kexp Dexp : Nat)
        (hOk : (match PartitionTree.ptreePayloads[pi]?.bind decodePartitionTreeBundleFromPayload with
          | some b => b.dom.B == Bexp && b.dom.K == Kexp && b.dom.d == Dexp
          | none => false) = true) :
        D.B = Bexp ∧ shellCount D = Kexp ∧ deepCount D = Dexp ∧ box.B.lo = Bexp ∧ box.K.lo = Kexp := by
      have hL := hIdxLe pi hPi; rw [Array.getElem?_eq_getElem hL, Option.bind_some] at hOk
      cases hD : decodePartitionTreeBundleFromPayload (PartitionTree.ptreePayloads[pi]'hL) with
      | none => rw [hD] at hOk; cases hOk
      | some b =>
        simp only [hD, Bool.and_eq_true, beq_iff_eq] at hOk
        have hS := k3TreePTreeReal_sound (hReal pi hPi) hL rfl hD
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hC_clean (hB : box.B.lo = 16 ∧ box.K.lo = 12 ∨ box.B.lo = 16 ∧ box.K.lo = 11 ∨
        box.B.lo = 17 ∧ box.K.lo = 10 ∨ box.B.lo = 18 ∧ box.K.lo = 9 ∧ box.gTip.hi = 0) :
        singlePocketCount D = 0 ∧ doublePocketCount D = 0 := by
      have hc := hCntBox'.2
      rcases hp.2.2.2.2.2.2.2.1 with ⟨c1l, c1h⟩
      rcases hp.2.2.2.2.2.2.2.2.1 with ⟨c2l, c2h⟩
      rcases hB with ⟨b1, k1⟩ | ⟨b1, k1⟩ | ⟨b1, k1⟩ | ⟨b1, k1, g1⟩
      · simp only [b1, k1, beq_self_eq_true, Bool.true_and, Bool.true_or, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨⟨⟨_, _⟩, _⟩, _⟩; omega
      · simp only [b1, k1, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨⟨⟨_, _⟩, _⟩, _⟩; omega
      · simp only [b1, k1, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨⟨⟨_, _⟩, _⟩, _⟩; omega
      · simp only [b1, k1, g1, beq_self_eq_true, Bool.true_and, Bool.or_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨⟨⟨_, _⟩, _⟩, _⟩; omega
    have hCases : e = ⟨13, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [23], [], [], []⟩ ∨
        e = ⟨19, 0, 3, 0, 0, 0, 1, RegimeSet.bhOnly, [20, 21, 22], [], [], []⟩ ∨
        e = ⟨66, 0, 4, 0, 0, 0, 1, RegimeSet.bhOnly, [26, 27, 28, 29, 30, 31], [], [1, 2, 3, 4, 5, 6, 7, 10], [1, 2]⟩ ∨
        e = ⟨66, 0, 4, 0, 0, 0, 1, RegimeSet.zOnly, [32, 33, 34, 35, 36, 37, 38], [], [8, 9, 10, 11, 12, 13], [0]⟩ ∨
        e = ⟨128, 0, 3, 0, 0, 0, 0, RegimeSet.bhOnly, [48, 49], [], [], []⟩ ∨
        e = ⟨128, 0, 3, 0, 0, 0, 0, RegimeSet.zOnly, [54], [], [], []⟩ ∨
        e = ⟨128, 0, 4, 0, 0, 1, 1, RegimeSet.bhOnly, [47, 52, 50, 51], [], [], []⟩ ∨
        e = ⟨128, 0, 4, 0, 0, 1, 1, RegimeSet.zOnly, [53, 55, 56], [], [], []⟩ ∨
        e = ⟨129, 0, 3, 1, 3, 1, 1, RegimeSet.all, [62, 61], [], [], []⟩ := by
      simp only [k3TreeSubBoxTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; apply hCell; decide)
        | simp
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 23 (by simp) 16 12 2 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inl ⟨bL, kL⟩)
      exact ⟨mkHigherDCatalogRow (pis := [23]) (fun _ h => h) (by decide) md13_catalog_covers_enumD2_ok hK (by decide)
        (d2_clean_hShell_mem_enumD2 D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK (hCaps.2.1 hB he1_0))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 20 (by simp) 16 11 3 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inl ⟨bL, kL⟩))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 12) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.1 hB he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkHigherDCatalogRow (pis := [20, 21, 22]) (fun _ h => h) (by decide) md19_bh_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 26 (by simp) 17 10 3 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inl ⟨bL, kL⟩)))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 11) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.1 hB he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkHigherDCatalogRow (pis := [26, 27, 28, 29, 30, 31]) (fun _ h => h) (by decide) md66_bh_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 32 (by simp) 17 10 3 (by native_decide)
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inl ⟨bL, kL⟩)))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 11) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.1 hB he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkHigherDCatalogRow (pis := [32, 33, 34, 35, 36, 37, 38]) (fun _ h => h) (by decide) md66_z_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 48 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨bL, kL, hGTipHi⟩)))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF0 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 0 := by omega
      exact ⟨mkHigherDCatalogRow (pis := [48, 49]) (fun _ h => h) (by decide) md128_f0_bh_catalog_covers_enumD3F0_ok hK (by decide)
        (hM.resolve_right (fun h => by omega)).2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 54 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨bL, kL, hGTipHi⟩)))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      exact ⟨mkHigherDCatalogRow (pis := [54]) (fun _ h => h) (by decide) md128_f0_z_catalog_covers_enumD3_ok hK (by decide)
        (hM.elim (fun h => List.mem_append_left _ h.2) (fun h => List.mem_append_right _ h.2))⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 50 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨bL, kL, hGTipHi⟩)))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      exact ⟨mkHigherDCatalogRow (pis := [50, 51, 52]) (fun pi hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' ⊢; rcases hp' with rfl | rfl | rfl <;> simp)
        (by decide) md128_f1_bh_catalog_covers_enumD3F1_ok hK (by decide)
        (hM.resolve_left (fun h => by omega)).2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 53 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have ⟨hc1, hc2⟩ := hC_clean (Or.inr (Or.inr (Or.inr ⟨bL, kL, hGTipHi⟩)))
      have hM := d3_clean_hShell_mem_enumD3 (dMin := 4) (dMax := 10) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      exact ⟨mkHigherDCatalogRow (pis := [53, 55, 56]) (fun _ h => h) (by decide) md128_f1_z_catalog_covers_enumD3F1_ok hK (by decide)
        (hM.resolve_left (fun h => by omega)).2⟩
    · have ⟨hB, hK, hd, bL, kL⟩ := hBLo 61 (by simp) 18 9 3 (by native_decide)
      dsimp only at hGTipHi hFLo hFHi
      have hc := hCntBox'.2; rcases hp.2.2.2.2.2.2.2.1 with ⟨c1l, c1h⟩; rcases hp.2.2.2.2.2.2.2.2.1 with ⟨c2l, c2h⟩
      simp [bL, kL, hGTipHi] at hc
      have hc1 : singlePocketCount D = 1 := by omega
      have hc2 : doublePocketCount D = 0 := by omega
      have hM := d3_ear1_hShell_mem_addOneEar (dMin := 4) (dMax := 9) D hT ha0 hm30 hd hc1 hc2 he1_0 hq0_0 hK
        (fun z hz => ⟨hDegGe4 z hz, (hCaps.2.2.2.2.2.2.1 hB hq0_0 he1_0 z hz).trans (by decide)⟩)
      have hF1 : (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces D).card = 1 := by omega
      exact ⟨mkHigherDCatalogRow (pis := [61, 62]) (fun pi hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' ⊢; rcases hp' with rfl | rfl <;> simp)
        (by decide) md129_catalog_covers_enumD3F1Ear_ok hK (by decide)
        (hM.resolve_left (fun h => by omega)).2⟩

end

end DiskCovering.N30.Lower.Residual.PartitionTree.HigherDCatalog
