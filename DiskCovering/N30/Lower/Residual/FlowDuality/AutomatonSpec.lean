module

public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Energy.FlowDuality
public import DiskCovering.N30.Lower.Residual.FlowDuality.Realization
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
import Mathlib.Tactic

@[expose] public section

/-!
Deterministic flow-duality automaton specification, outerplanar deep-core
classification, and corridor-cycle binding bridge directly on any prepared
strict 30-disk Voronoi competitor `D: RadialStrictVoronoiCover 30 radius`
satisfying `ResidualTarget D`:

1. **Canonical Automaton State Machine & Transition Formulas**:
   Pure combinatorial encoding of the three-layer shell-boundary corridor
   automaton (`L0 --(A1)--> L1 --(A2 / A2_psi)--> L2 --(A3 / A3_ear / A3_ear2)--> L0`),
   exact cut-bit pair tracking (`K4CutPair`), factored `C6` Bellman-layer state
   encoding (`fc6StateIdx`), and exact integer extra-constant formulas across
   standard, complement-peeled, and leaf-cut slice modes.

2. **Outerplanar Deep-Core Classification (`d ∈ {2, 3, 4}`) & `DDD` Survival**:
   Canonical 7-graph outerplanar deep-core catalog (`K_2`, `K_3`, `P_3`, `P_4`,
   `K_{1,3}`, `TriTail`, `K_4 - e`), unconditional proof on raw `D` that
   `(deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card` implies an
   exact graph isomorphism into `opCoreCatalog (deepCount D)` with matching
   `deepBranchCount` and `deepDddCount`, canonical `coreTupleOfCover D`,
   unconditional `0 < cert.B0` from `K4ExcisedComplex`, and unconditional
   disjointness of all non-leaf-cut excision blocks from `dddFaces D`.

3. **Pure Combinatorial Completeness Predicate (`K4TransitionComplete`)**:
   States cleanly—without any dependence on `D`, `E`, `P`, or `O`—that
   `cert.condB`/`cert.condC` (or `cert.intCoreRows` with `exclCoreTuples` and
   admissible `mTau` roles), `cert.psiBlocks`, `cert.fc6Certs`, and `cert.edges`
   contain every legal single-step transition of the canonical boundary-corridor
   automaton under schema `S: K4AutomatonSchema`.

4. **Deep-Core & Cyclic Corridor Realization (`k4DeepCoreBinding_of_excised`,
   `k4CorridorBinding_of_excised`, `k4_cover_excluded_of_excised_complete`)**:
   Extracts `K4DeepCoreBinding D cert E P O` (covering generic `condB`/`condC`,
   `d = 1`, integer deep-core tuples, and per-role `mTau`), proves cyclic
   `DSS`-run `(n_2, n_3)` dual slack unconditionally along the `R`-step core
   ring, walks the cyclic `B0` surviving boundary blocks in CCW order to
   construct every `K4CycleEdgeTrace` (including explicit `K4PsiPathWitness`
   and `K4FactoredC6PathWitness` paths), proves `cycle_closed`, `faces_perm`,
   `bnds_perm`, `pads_perm`, `shell_angle_sum`, and exact 18-multiplier
   `const_balance`, and composes with `K4ForwardRealization` to conclude `False`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff three_cycle_is_face
   adjacent_of_face interior_degree_ge_four)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree BoundarySites_card ShellSites_card DeepSites_card
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left
   boundaryEdgeFace_mem_right boundaryEdgeApex boundaryEdgeApex_spec
   boundaryEdgeFace_val oooBoundaryEdges shellBoundaryEdges fanDegree
   singleEarCount quadCapCount attachedLeafCount
   pureShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount one_deep_degree_bounds)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep GlobalDualWeights)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4Kind IntCoreTuple K4PsiBlock K4FactoredC6Cert K4CondB K4CondC K4DeepSpec
   K4IntCoreRow K4EdgeKind K4TransEdge K4SliceCert K4OracleValid
   checkK4Slice evalN23Term n23Bounds)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces mem_dddFaces_iff MatchesK4Family
   K4PsiPathWitness K4FactoredC6PathWitness k4_physical_slice_excluded)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (DomainBox extractDomainPoint)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (K4SliceGuards checkK4Slice_full_guards checkK4SliceMatchesBox
   matchesK4Family_of_domainBox
   K4ExcisionBlock K4ExcisedComplex
   deepDssCount deepDdsCount deepDddCount deepBranchCount deepVoronoiEdges
   deep_dss_run_n2_n3_on_cover sum_deepDddCount_eq_three_f
   sum_deepBranchCount_eq_ddsFaces sum_deepDssCount_eq_dssFaces
   deep_edge_face_double_count ddsFaces_empty_of_deepCount_eq_one
   K4DualPriceData buildK4GlobalDualWeights buildK4GlobalDualWeights_p_shell
   buildK4GlobalDualWeights_wL buildK4GlobalDualWeights_wR
   K4CertifiedSlotOracle K4DeepCoreBinding K4EdgeBlockWitness
   K4CycleEdgeTrace K4CorridorBinding deepN23_slack_of_d1
   k4PhysicalRealization_of_match k4PhysicalRealization_of_cover
   k4_cover_excluded_of_box)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (no_deep_four_clique CoreBlockCover extractCentralPatchData
   centralPatch_size_eq_shellCount centralFaces ssoFaces sooFacesClean
   clean_face_partition supIdx owner_supIdx clean_outer_fan_structure
   ownerStep_eq_boundaryShift ownerStep_val)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent voronoiEdges mem_voronoiEdges_iff pair_mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open scoped BigOperators Classical

/-! ## Section 1: Canonical Automaton State Space, Cut Patterns & Transition Formulas -/

/-- Excision cut-kind of one surviving boundary arc in `Fin cert.B0`.
Leaf blocks carry `isCut = true` for Eq. (17) cut-bit cancellation while paying
`cert.Leaf` rather than `cert.M` / `cert.Me2`. -/
inductive K4CutKind where
  | ord
  | ear1
  | quad2
  deriving DecidableEq, Repr

def K4CutKind.toNat : K4CutKind → Nat
  | .ord => 0
  | .ear1 => 1
  | .quad2 => 2

def K4CutKind.mPen (cert : K4SliceCert) : K4CutKind → Int
  | .ord => 0
  | .ear1 => cert.M
  | .quad2 => cert.Me2

def isSingleEarBlock {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Bool
  | .singleEar _ _ => true
  | _ => false

def isQuadBlock {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Bool
  | .forwardQuad _ _ => true
  | .backwardQuad _ _ => true
  | _ => false

def isLeafBlock {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Bool
  | .leaf4 _ _ => true
  | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => true
  | _ => false

def blockCutKind {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → K4CutKind
  | .singleEar _ _ => .ear1
  | .forwardQuad _ _ => .quad2
  | .backwardQuad _ _ => .quad2
  | _ => .ord

/-- Eq. (17) adjacent boundary cut-bit pair `(bPrev, bCur)` at a boundary-arc junction. -/
abbrev K4CutPair := Bool × Bool

/-- Exact shell-site signature `(isLp, xb, g, gL, gR)` matching the canonical
boundary-corridor DP state space. -/
structure K4ShellSig where
  isLp : Bool
  xb : Nat
  g : Nat
  gL : Nat := 0
  gR : Nat := 0
  deriving DecidableEq, Repr

/-- Number of surviving `Fin cert.B0` boundary blocks owned by a shell site of
signature `sig` (`1 + gL + gR` for a leaf parent, `g` for a non-leaf site). -/
def K4ShellSig.fanBlocks (sig : K4ShellSig) : Nat :=
  if sig.isLp then 1 + sig.gL + sig.gR else sig.g

/-- Number of excised attached leaves anchored at `sig` (`1` if `isLp`, `0` otherwise). -/
def K4ShellSig.leafCount (sig : K4ShellSig) : Nat :=
  if sig.isLp then 1 else 0

/-- Left boundary-fan class `gbL` of `sig` (distinguishing leaf-mode `a = 1` from `a = 0`). -/
def K4ShellSig.gbL (a : Nat) (sig : K4ShellSig) : Nat :=
  if a == 1 then
    if sig.isLp then (if sig.gL == 0 then 3 else 1)
    else (if sig.g == 0 then 0 else 1)
  else min sig.g 2

/-- Right boundary-fan class `gbR` of `sig` (distinguishing leaf-mode `a = 1` from `a = 0`). -/
def K4ShellSig.gbR (a : Nat) (sig : K4ShellSig) : Nat :=
  if a == 1 then
    if sig.isLp then (if sig.gR == 0 then 3 else 1)
    else (if sig.g == 0 then 0 else 1)
  else min sig.g 2

/-- Three layers of the cyclic boundary-corridor automaton. -/
inductive K4Layer where
  | l0
  | l1
  | l2
  deriving DecidableEq, Repr

/-- Canonical semantic automaton state key `(layer, pb, sig, tauIdx, gb, cutPair)`. -/
structure K4NodeKey where
  layer : K4Layer
  pb : Bool
  sig : K4ShellSig
  tauIdx : Nat
  gb : Nat
  cutPair : K4CutPair
  deriving DecidableEq, Repr

/-- Orientation of a paired pure-shell double pocket (`2L` vs `2R`). -/
inductive K4Ear2Orient where
  | left2L
  | right2R
  deriving DecidableEq, Repr

/-- Left boundary-fan class `ga1` seen by the preceding core site across a double pocket. -/
def K4Ear2Orient.ga1 (orient : K4Ear2Orient) (gT gM : Nat) : Nat :=
  match orient with
  | .left2L => min gT 2
  | .right2R => min gM 2

/-- Right boundary-fan class `gb2` seen by the following core site across a double pocket. -/
def K4Ear2Orient.gb2 (orient : K4Ear2Orient) (gT gM : Nat) : Nat :=
  match orient with
  | .left2L => min gM 2
  | .right2R => min gT 2

/-- Single-ear dual cost (`mAlphaList[ai]` in per-role `mTau` mode when `nc1 = 1`,
otherwise `nc1 * cert.M`). -/
def mAlphaCost (cert : K4SliceCert) (nc1 : Nat) (ai : Option Nat) : Int :=
  if cert.mTau && nc1 == 1 then
    match ai with
    | some k => cert.mAlphaList.getD k 0
    | none => 0
  else (nc1 : Int) * cert.M

/-- Exact integer `extraConst` on an `A1` core-site outer-fan transition. -/
def a1ExtraConst (cert : K4SliceCert) (gCnt lfCnt nc1 nc2 : Nat) (ai : Option Nat) : Int :=
  let gBonus : Int := if 0 < cert.gThrPrice && cert.gThrPrice ≤ gCnt then cert.lamG else 0
  gBonus - (cert.A + (gCnt : Int) * cert.Bp + (lfCnt : Int) * cert.Leaf +
    mAlphaCost cert nc1 ai + (nc2 : Int) * cert.Me2)

/-- Exact integer `extraConst` on a single-`DDS` `A2 (xb = 1)` transition. -/
def a2Xb1ExtraConst (cert : K4SliceCert) (tL tR : Nat) : Int :=
  -(cert.Cs + cert.Y.getD tL 0 + cert.Y.getD tR 0)

/-- Exact integer `extraConst` on a direct-`SSO` `A3` transition. -/
def a3ExtraConst (cert : K4SliceCert) (tauIdx : Nat) : Int :=
  -(cert.X.getD tauIdx 0)

/-- Exact integer `extraConst` on a single-pocket `A3_ear` transition. -/
def a3EarExtraConst (cert : K4SliceCert) (tauIdx gCnt lfCnt nc1 nc2 : Nat)
    (ai : Option Nat) : Int :=
  let gBonus : Int := if 0 < cert.gThrPrice && cert.gThrPrice ≤ gCnt then cert.lamG else 0
  cert.lamEar + gBonus - (cert.X.getD tauIdx 0 + cert.A + (gCnt : Int) * cert.Bp +
    (lfCnt : Int) * cert.Leaf + mAlphaCost cert nc1 ai + (nc2 : Int) * cert.Me2)

/-- Exact integer `extraConst` on an unfactored double-pocket `A3_ear2` transition. -/
def a3Ear2UnfactoredExtraConst (cert : K4SliceCert) (tauIdx gT gM nc1 nc2 : Nat) : Int :=
  let gBonus : Int :=
    if 0 < cert.gThrPrice && (cert.gThrPrice ≤ gT || cert.gThrPrice ≤ gM) then cert.lamG else 0
  gBonus - (cert.X.getD tauIdx 0 + 2 * cert.A + ((gT + gM : Nat) : Int) * cert.Bp +
    (nc1 : Int) * cert.M + (nc2 : Int) * cert.Me2 + cert.M2)

/-- Exact integer `extraConst` on a factored-`C6` double-pocket `A3_ear2` transition
(cut penalties `nc1 * M + nc2 * Me2` are carried inside the factored `C6` witness). -/
def a3Ear2FactoredExtraConst (cert : K4SliceCert) (tauIdx gT gM : Nat) : Int :=
  let gBonus : Int :=
    if 0 < cert.gThrPrice && (cert.gThrPrice ≤ gT || cert.gThrPrice ≤ gM) then cert.lamG else 0
  gBonus - (cert.X.getD tauIdx 0 + 2 * cert.A + ((gT + gM : Nat) : Int) * cert.Bp + cert.M2)

/-- Canonical factored-`C6` Bellman-layer state encoder matching `fc6Idx`. -/
def fc6StateIdx (e1Max e2Max : Nat) (bc bn : Bool) (c1 c2 : Nat) : Nat :=
  let bcn : Nat := if bc then 1 else 0
  let bnn : Nat := if bn then 1 else 0
  ((bcn * 2 + bnn) * (e1Max + 1) + c1) * (e2Max + 1) + c2

/-- Pure combinatorial schema mapping semantic automaton states, shell angle
prices, `Psi`/`fc6` blocks, and canonical face/boundary/pad slots to the `Nat`
indices stored inside a `K4SliceCert`. -/
structure K4AutomatonSchema where
  stateId : K4NodeKey → Nat
  psiBlkOf : K4ShellSig → Nat
  fc6IdxOf : K4ShellSig → K4ShellSig → K4Ear2Orient → Nat → Nat →
    K4CutPair → K4CutPair → Option Nat
  pShellNum : K4ShellSig → Int
  pTipNum : K4ShellSig → Int
  pEar2Num : K4Ear2Orient → Nat → Nat → Int
  mAlphaIdxOf : Nat → Bool → Nat
  /-- Canonical `DDD` face slot for a sorted triple `(t0, t1, t2)` (`t0 ≤ t1 ≤ t2`). -/
  dddSlot : Nat → Nat → Nat → Nat
  /-- Canonical `DDS` face slot (`stage`: `0` = sole `xb=1`, `1` = first, `2` = mid, `3` = last). -/
  ddsSlot : K4ShellSig → Nat → Nat → Nat → Nat
  /-- Canonical direct `A3` `(dssSlot, ssoSlot)` pair. -/
  a3Slots : K4ShellSig → K4ShellSig → Nat → Nat × Nat
  /-- Canonical `A1` `(faceIdxs, bndIdxs, padIdxs)` for `(sig, gbP, gbN, cutKinds, pL, pR)`. -/
  a1Slots : K4ShellSig → Nat → Nat → List K4CutKind → K4CutPair → K4CutPair →
    List Nat × List Nat × List Nat
  /-- Canonical `A3_ear` `(faceIdxs, bndIdxs, padIdxs)`. -/
  a3EarSlots : K4ShellSig → K4ShellSig → Nat → K4ShellSig →
    List K4CutKind → K4CutPair → K4CutPair → List Nat × List Nat × List Nat
  /-- Canonical `A3_ear2` `(faceIdxs, bndIdxs)`. -/
  a3Ear2Slots : K4ShellSig → K4ShellSig → Nat → K4Ear2Orient → Nat → Nat →
    List K4CutKind → K4CutPair → K4CutPair → List Nat × List Nat

/-! ## Section 2: Outerplanar Deep-Core Catalog (`d ∈ {2, 3, 4}`), Classification & `DDD` Survival -/

/-- One canonical outerplanar deep-core graph entry in `opCoreCatalog d`. -/
structure OPCoreGraph where
  d : Nat
  bVec : Array Nat
  jVec : Array Nat
  ddd : Array (Nat × Nat × Nat)
  adj : Array (Array Nat)
  auts : Array (Array Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Exact 7-graph outerplanar deep-core catalog for `d ∈ {2, 3, 4}`:
- `d = 2`: `0 = K_2`
- `d = 3`: `0 = K_3`, `1 = P_3`
- `d = 4`: `0 = P_4`, `1 = K_{1,3}`, `2 = TriTail`, `3 = K_4 - e`. -/
def opCoreCatalog : Nat → Array OPCoreGraph
  | 2 => #[
      { d := 2, bVec := #[1, 1], jVec := #[0, 0], ddd := #[],
        adj := #[#[1], #[0]], auts := #[#[0, 1], #[1, 0]] }
    ]
  | 3 => #[
      { d := 3, bVec := #[1, 1, 1], jVec := #[1, 1, 1], ddd := #[(0, 1, 2)],
        adj := #[#[1, 2], #[0, 2], #[0, 1]],
        auts := #[#[0, 1, 2], #[0, 2, 1], #[1, 0, 2], #[1, 2, 0], #[2, 0, 1], #[2, 1, 0]] },
      { d := 3, bVec := #[1, 2, 1], jVec := #[0, 0, 0], ddd := #[],
        adj := #[#[1], #[0, 2], #[1]], auts := #[#[0, 1, 2], #[2, 1, 0]] }
    ]
  | 4 => #[
      { d := 4, bVec := #[1, 2, 2, 1], jVec := #[0, 0, 0, 0], ddd := #[],
        adj := #[#[1], #[0, 2], #[1, 3], #[2]], auts := #[#[0, 1, 2, 3], #[3, 2, 1, 0]] },
      { d := 4, bVec := #[3, 1, 1, 1], jVec := #[0, 0, 0, 0], ddd := #[],
        adj := #[#[1, 2, 3], #[0], #[0], #[0]],
        auts := #[#[0, 1, 2, 3], #[0, 1, 3, 2], #[0, 2, 1, 3],
                  #[0, 2, 3, 1], #[0, 3, 1, 2], #[0, 3, 2, 1]] },
      { d := 4, bVec := #[2, 1, 1, 1], jVec := #[1, 1, 1, 0], ddd := #[(0, 1, 2)],
        adj := #[#[1, 2, 3], #[0, 2], #[0, 1], #[0]],
        auts := #[#[0, 1, 2, 3], #[0, 2, 1, 3]] },
      { d := 4, bVec := #[1, 1, 1, 1], jVec := #[2, 1, 2, 1], ddd := #[(0, 1, 2), (0, 2, 3)],
        adj := #[#[1, 2, 3], #[0, 2], #[0, 1, 3], #[0, 2]],
        auts := #[#[0, 1, 2, 3], #[0, 3, 2, 1], #[2, 1, 0, 3], #[2, 3, 0, 1]] }
    ]
  | _ => #[]

def cmpNatArrAux (a b : Array Nat) (i : Nat) : Ordering :=
  if h1 : i < a.size then
    if h2 : i < b.size then
      if a[i] < b[i] then .lt
      else if b[i] < a[i] then .gt
      else cmpNatArrAux a b (i + 1)
    else .gt
  else if i < b.size then .lt else .eq
termination_by a.size - i

def cmpNatArr (a b : Array Nat) : Ordering := cmpNatArrAux a b 0

/-- Lexicographical canonicalization of a deep-vertex vector under graph automorphisms `auts`. -/
def canonAutVec (auts : Array (Array Nat)) (v : Array Nat) : Array Nat :=
  auts.foldl (init := v) fun best p =>
    let pv := Array.ofFn fun i : Fin v.size => v.getD (p.getD i.val 0) 0
    if cmpNatArr pv best == .lt then pv else best

/-- Exact isomorphism between `D`'s deep subgraph `(DeepSites D, deepVoronoiEdges D, dddFaces D)`
and the `gIdx`-th canonical graph of `opCoreCatalog (deepCount D)`. -/
structure K4OuterplanarCoreMatch (D : RadialStrictVoronoiCover 30 radius) where
  gIdx : Nat
  hgIdx : gIdx < (opCoreCatalog (deepCount D)).size
  verts : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D}
  adj_iff : ∀ i j : Fin (deepCount D),
    VoronoiAdjacent D.center (verts i).val (verts j).val ↔
      j.val ∈ ((opCoreCatalog (deepCount D))[gIdx]'hgIdx).adj.getD i.val #[]
  ddd_card_eq : (dddFaces D).card = ((opCoreCatalog (deepCount D))[gIdx]'hgIdx).ddd.size
  ddd_bijection : ∀ t ∈ ((opCoreCatalog (deepCount D))[gIdx]'hgIdx).ddd.toList,
    ∃ (hi : t.1 < deepCount D) (hj : t.2.1 < deepCount D) (hk : t.2.2 < deepCount D)
      (f : D.Face), f ∈ dddFaces D ∧
      f.val = {(verts ⟨t.1, hi⟩).val, (verts ⟨t.2.1, hj⟩).val, (verts ⟨t.2.2, hk⟩).val}
  branch_eq : ∀ i : Fin (deepCount D),
    deepBranchCount D (verts i).val =
      ((opCoreCatalog (deepCount D))[gIdx]'hgIdx).bVec.getD i.val 0
  dddCount_eq : ∀ i : Fin (deepCount D),
    deepDddCount D (verts i).val =
      ((opCoreCatalog (deepCount D))[gIdx]'hgIdx).jVec.getD i.val 0

/-- Canonical `IntCoreTuple` extracted from a `K4OuterplanarCoreMatch D`. -/
noncomputable def coreTupleOfMatch {D : RadialStrictVoronoiCover 30 radius}
    (M : K4OuterplanarCoreMatch D) : IntCoreTuple :=
  let g := (opCoreCatalog (deepCount D))[M.gIdx]'M.hgIdx
  let tVec : Array Nat := Array.ofFn fun i : Fin (deepCount D) => deepDssCount D (M.verts i).val
  { graphId := M.gIdx
    degs := canonAutVec g.auts tVec
    branches := g.bVec
    dddFaces := g.ddd.size }

/-! #### Pure Finite Classification Lemmas for `d ∈ {2, 3, 4}` (Kernel `decide`) -/

private def applyPerm3 (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

private def applyPerm4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

private def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [ (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0) ]

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0) ]

private def adjOf3 (e01 e02 e12 : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => e01
  | 0, 2 | 2, 0 => e02
  | 1, 2 | 2, 1 => e12
  | _, _ => false

private def adjOf4 (e01 e02 e03 e12 e13 e23 : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => e01
  | 0, 2 | 2, 0 => e02
  | 0, 3 | 3, 0 => e03
  | 1, 2 | 2, 1 => e12
  | 1, 3 | 3, 1 => e13
  | 2, 3 | 3, 2 => e23
  | _, _ => false

private def catAdj3 (gIdx : Fin 2) (i j : Fin 3) : Bool :=
  match gIdx.val with
  | 0 => i.val != j.val
  | _ => (i.val == 1 && (j.val == 0 || j.val == 2)) ||
         (j.val == 1 && (i.val == 0 || i.val == 2))

private def catAdj4 (gIdx : Fin 4) (i j : Fin 4) : Bool :=
  match gIdx.val with
  | 0 => (i.val == 0 && j.val == 1) || (i.val == 1 && (j.val == 0 || j.val == 2)) ||
         (i.val == 2 && (j.val == 1 || j.val == 3)) || (i.val == 3 && j.val == 2)
  | 1 => (i.val == 0 && j.val != 0) || (j.val == 0 && i.val != 0)
  | 2 => (i.val == 0 && j.val != 0) || (j.val == 0 && i.val != 0) ||
         (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1)
  | _ => i.val != j.val && !((i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1))

private theorem catAdj3_iff_mem (gIdx : Fin 2) (i j : Fin 3) :
    catAdj3 gIdx i j = true ↔
      j.val ∈ ((opCoreCatalog 3)[gIdx.val]'gIdx.isLt).adj.getD i.val #[] := by
  fin_cases gIdx <;> fin_cases i <;> fin_cases j <;> simp [catAdj3, opCoreCatalog]

private theorem catAdj4_iff_mem (gIdx : Fin 4) (i j : Fin 4) :
    catAdj4 gIdx i j = true ↔
      j.val ∈ ((opCoreCatalog 4)[gIdx.val]'gIdx.isLt).adj.getD i.val #[] := by
  fin_cases gIdx <;> fin_cases i <;> fin_cases j <;> simp [catAdj4, opCoreCatalog]

private def b2n (b : Bool) : Nat := if b then 1 else 0

private theorem finite_classify_d3 :
    ∀ e01 e02 e12 : Bool,
      b2n e01 + b2n e02 + b2n e12 + 1 = 3 + b2n (e01 && e02 && e12) →
      ∃ (gIdx : Fin 2) (p : Fin 3 × Fin 3 × Fin 3),
        p ∈ perms3 ∧
        (∀ i j : Fin 3, adjOf3 e01 e02 e12 (applyPerm3 p i) (applyPerm3 p j) = catAdj3 gIdx i j) := by
  decide

private theorem finite_classify_d4 :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      b2n e01 + b2n e02 + b2n e03 + b2n e12 + b2n e13 + b2n e23 + 1 =
        4 + (b2n (e01 && e02 && e12) + b2n (e01 && e03 && e13) +
             b2n (e02 && e03 && e23) + b2n (e12 && e13 && e23)) →
      b2n e01 + b2n e02 + b2n e03 + b2n e12 + b2n e13 + b2n e23 ≤ 5 →
      ∃ (gIdx : Fin 4) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4),
        p ∈ perms4 ∧
        (∀ i j : Fin 4, adjOf4 e01 e02 e03 e12 e13 e23 (applyPerm4 p i) (applyPerm4 p j) =
          catAdj4 gIdx i j) := by
  decide

private def checkPerms3Surj : Bool :=
  perms3.all fun p => (List.finRange 3).all fun i => (List.finRange 3).any fun j =>
    applyPerm3 p j == i

private theorem checkPerms3Surj_eq : checkPerms3Surj = true := by decide

private theorem perms3_bijective :
    ∀ p ∈ perms3, Function.Bijective (applyPerm3 p) := by
  intro p hp
  have h : ∀ i : Fin 3, ∃ j : Fin 3, applyPerm3 p j = i := by
    intro i
    have h1 := List.all_eq_true.mp checkPerms3Surj_eq p hp
    have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h2
    exact ⟨j, eq_of_beq hj⟩
  exact (Finite.surjective_iff_bijective).mp h

private def checkPerms4Surj : Bool :=
  perms4.all fun p => (List.finRange 4).all fun i => (List.finRange 4).any fun j =>
    applyPerm4 p j == i

private theorem checkPerms4Surj_eq : checkPerms4Surj = true := by decide

private theorem perms4_bijective :
    ∀ p ∈ perms4, Function.Bijective (applyPerm4 p) := by
  intro p hp
  have h : ∀ i : Fin 4, ∃ j : Fin 4, applyPerm4 p j = i := by
    intro i
    have h1 := List.all_eq_true.mp checkPerms4Surj_eq p hp
    have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h2
    exact ⟨j, eq_of_beq hj⟩
  exact (Finite.surjective_iff_bijective).mp h

private theorem card_fin_filter_eq_length {d : ℕ} (p : Fin d → Bool) :
    (Finset.univ.filter fun j : Fin d => p j = true).card =
      ((List.finRange d).filter p).length := by
  have hperm : (List.finRange d).Perm (Finset.univ : Finset (Fin d)).toList :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange d) (Finset.nodup_toList _)).mpr
      (fun x => by simp)
  rw [(hperm.filter p).length_eq]
  have hsub : ((Finset.univ : Finset (Fin d)).toList.filter p).Perm
      (Finset.univ.filter fun j : Fin d => p j = true).toList :=
    (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter p) (Finset.nodup_toList _)).mpr
      (fun x => by simp)
  rw [hsub.length_eq, Finset.length_toList]

private theorem card_list_toFinset_filter {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (p : α → Bool) :
    (l.toFinset.filter fun x => p x = true).card = (l.filter p).length := by
  have hperm : (l.filter p).Perm (l.toFinset.filter fun x => p x = true).toList :=
    (List.perm_ext_iff_of_nodup (hnd.filter p) (Finset.nodup_toList _)).mpr (fun x => by simp)
  rw [hperm.length_eq, Finset.length_toList]

private theorem opCatalog_deg_split_d3 (gIdx : Fin 2) (i : Fin 3) :
    let g := (opCoreCatalog 3)[gIdx.val]'gIdx.isLt
    ((List.finRange 3).filter fun j => catAdj3 gIdx i j).length =
      g.bVec.getD i.val 0 + g.jVec.getD i.val 0 ∧
    1 ≤ ((List.finRange 3).filter fun j => catAdj3 gIdx i j).length := by
  fin_cases gIdx <;> fin_cases i <;> decide

private theorem opCatalog_deg_split_d4 (gIdx : Fin 4) (i : Fin 4) :
    let g := (opCoreCatalog 4)[gIdx.val]'gIdx.isLt
    ((List.finRange 4).filter fun j => catAdj4 gIdx i j).length =
      g.bVec.getD i.val 0 + g.jVec.getD i.val 0 ∧
    1 ≤ ((List.finRange 4).filter fun j => catAdj4 gIdx i j).length := by
  fin_cases gIdx <;> fin_cases i <;> decide

private theorem edges_card_adj3 (b01 b02 b12 : Bool) :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
      p.1.val < p.2.val ∧ adjOf3 b01 b02 b12 p.1 p.2 = true).card =
      b2n b01 + b2n b02 + b2n b12 := by
  let L : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 2)]
  have hnd : L.Nodup := by decide
  have hEq : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p =>
      p.1.val < p.2.val ∧ adjOf3 b01 b02 b12 p.1 p.2 = true) =
      L.toFinset.filter fun p => adjOf3 b01 b02 b12 p.1 p.2 = true := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, L,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hlt, hadj⟩
      refine ⟨?_, hadj⟩
      fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨hm, hadj⟩
      rcases hm with h | h | h <;> cases h <;> exact ⟨by decide, hadj⟩
  rw [hEq, card_list_toFinset_filter L hnd (fun p => adjOf3 b01 b02 b12 p.1 p.2)]
  revert b01 b02 b12; decide

private theorem tris_card_adj3 (b01 b02 b12 : Bool) :
    ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter fun t =>
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
      adjOf3 b01 b02 b12 t.1 t.2.1 = true ∧
      adjOf3 b01 b02 b12 t.2.1 t.2.2 = true ∧
      adjOf3 b01 b02 b12 t.2.2 t.1 = true).card =
      b2n (b01 && b02 && b12) := by
  let L : List (Fin 3 × Fin 3 × Fin 3) := [(0, 1, 2)]
  have hnd : L.Nodup := by decide
  let pred : Fin 3 × Fin 3 × Fin 3 → Bool := fun t =>
    adjOf3 b01 b02 b12 t.1 t.2.1 && adjOf3 b01 b02 b12 t.2.1 t.2.2 && adjOf3 b01 b02 b12 t.2.2 t.1
  have hEq : ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter fun t =>
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
      adjOf3 b01 b02 b12 t.1 t.2.1 = true ∧
      adjOf3 b01 b02 b12 t.2.1 t.2.2 = true ∧
      adjOf3 b01 b02 b12 t.2.2 t.1 = true) =
      L.toFinset.filter fun t => pred t = true := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, L,
      List.mem_cons, List.not_mem_nil, or_false, pred, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ⟨h3, h4⟩, h5⟩
      have ha : a = 0 := Fin.ext (by omega)
      have hb : b = 1 := Fin.ext (by omega)
      have hc : c = 2 := Fin.ext (by omega)
      simp [ha, hb, hc]
    · rintro ⟨hm, ⟨h3, h4⟩, h5⟩
      cases hm
      exact ⟨by decide, by decide, h3, h4, h5⟩
  rw [hEq, card_list_toFinset_filter L hnd pred]
  revert b01 b02 b12; decide

private theorem tris_card_cat3 (gIdx : Fin 2) :
    ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter fun t =>
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
      catAdj3 gIdx t.1 t.2.1 = true ∧
      catAdj3 gIdx t.2.1 t.2.2 = true ∧
      catAdj3 gIdx t.2.2 t.1 = true).card =
      ((opCoreCatalog 3)[gIdx.val]'gIdx.isLt).ddd.size := by
  fin_cases gIdx
  · have h := tris_card_adj3 true true true
    have heq : ∀ i j : Fin 3, catAdj3 0 i j = adjOf3 true true true i j := by decide
    simpa [heq, opCoreCatalog, b2n] using h
  · have h := tris_card_adj3 true false true
    have heq : ∀ i j : Fin 3, catAdj3 1 i j = adjOf3 true false true i j := by decide
    simpa [heq, opCoreCatalog, b2n] using h

private theorem edges_card_adj4 (b01 b02 b03 b12 b13 b23 : Bool) :
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
      p.1.val < p.2.val ∧ adjOf4 b01 b02 b03 b12 b13 b23 p.1 p.2 = true).card =
      b2n b01 + b2n b02 + b2n b03 + b2n b12 + b2n b13 + b2n b23 := by
  let L : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hnd : L.Nodup := by decide
  have hEq : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p =>
      p.1.val < p.2.val ∧ adjOf4 b01 b02 b03 b12 b13 b23 p.1 p.2 = true) =
      L.toFinset.filter fun p => adjOf4 b01 b02 b03 b12 b13 b23 p.1 p.2 = true := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, L,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hlt, hadj⟩
      refine ⟨?_, hadj⟩
      fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨hm, hadj⟩
      rcases hm with h | h | h | h | h | h <;> cases h <;> exact ⟨by decide, hadj⟩
  rw [hEq, card_list_toFinset_filter L hnd (fun p => adjOf4 b01 b02 b03 b12 b13 b23 p.1 p.2)]
  revert b01 b02 b03 b12 b13 b23; decide

private theorem tris_card_adj4 (b01 b02 b03 b12 b13 b23 : Bool) :
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter fun t =>
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
      adjOf4 b01 b02 b03 b12 b13 b23 t.1 t.2.1 = true ∧
      adjOf4 b01 b02 b03 b12 b13 b23 t.2.1 t.2.2 = true ∧
      adjOf4 b01 b02 b03 b12 b13 b23 t.2.2 t.1 = true).card =
      b2n (b01 && b02 && b12) + b2n (b01 && b03 && b13) +
      b2n (b02 && b03 && b23) + b2n (b12 && b13 && b23) := by
  let L : List (Fin 4 × Fin 4 × Fin 4) := [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
  have hnd : L.Nodup := by decide
  let pred : Fin 4 × Fin 4 × Fin 4 → Bool := fun t =>
    adjOf4 b01 b02 b03 b12 b13 b23 t.1 t.2.1 &&
    adjOf4 b01 b02 b03 b12 b13 b23 t.2.1 t.2.2 &&
    adjOf4 b01 b02 b03 b12 b13 b23 t.2.2 t.1
  have hEq : ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter fun t =>
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
      adjOf4 b01 b02 b03 b12 b13 b23 t.1 t.2.1 = true ∧
      adjOf4 b01 b02 b03 b12 b13 b23 t.2.1 t.2.2 = true ∧
      adjOf4 b01 b02 b03 b12 b13 b23 t.2.2 t.1 = true) =
      L.toFinset.filter fun t => pred t = true := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, L,
      List.mem_cons, List.not_mem_nil, or_false, pred, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ⟨h3, h4⟩, h5⟩
      have hfin : ∀ x y z : Fin 4, x.val < y.val → y.val < z.val →
          (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (0, 1, 3) ∨
          (x, y, z) = (0, 2, 3) ∨ (x, y, z) = (1, 2, 3) := by decide
      exact hfin a b c h1 h2
    · rintro ⟨hm, ⟨h3, h4⟩, h5⟩
      rcases hm with h | h | h | h <;> cases h <;> exact ⟨by decide, by decide, h3, h4, h5⟩
  rw [hEq, card_list_toFinset_filter L hnd pred]
  revert b01 b02 b03 b12 b13 b23; decide

private theorem tris_card_cat4 (gIdx : Fin 4) :
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter fun t =>
      t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
      catAdj4 gIdx t.1 t.2.1 = true ∧
      catAdj4 gIdx t.2.1 t.2.2 = true ∧
      catAdj4 gIdx t.2.2 t.1 = true).card =
      ((opCoreCatalog 4)[gIdx.val]'gIdx.isLt).ddd.size := by
  fin_cases gIdx
  · have h := tris_card_adj4 true false false true false true
    have heq : ∀ i j : Fin 4, catAdj4 0 i j = adjOf4 true false false true false true i j := by decide
    simpa [heq, opCoreCatalog, b2n] using h
  · have h := tris_card_adj4 true true true false false false
    have heq : ∀ i j : Fin 4, catAdj4 1 i j = adjOf4 true true true false false false i j := by decide
    simpa [heq, opCoreCatalog, b2n] using h
  · have h := tris_card_adj4 true true true true false false
    have heq : ∀ i j : Fin 4, catAdj4 2 i j = adjOf4 true true true true false false i j := by decide
    simpa [heq, opCoreCatalog, b2n] using h
  · have h := tris_card_adj4 true true true true false true
    have heq : ∀ i j : Fin 4, catAdj4 3 i j = adjOf4 true true true true false true i j := by decide
    simpa [heq, opCoreCatalog, b2n] using h

private theorem voronoiAdjacent_symm_iff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (u v : Fin D.m) :
    VoronoiAdjacent D.center u v ↔ VoronoiAdjacent D.center v u :=
  ⟨VoronoiAdjacent.symm, VoronoiAdjacent.symm⟩

private def mkCoreMatchOfEq {D : RadialStrictVoronoiCover 30 radius} {d : ℕ}
    (hd : deepCount D = d) (gIdx : Nat) (hgIdx : gIdx < (opCoreCatalog d).size)
    (verts : Fin d ≃ {v : Fin D.m // v ∈ DeepSites D})
    (adj_iff : ∀ i j : Fin d,
      VoronoiAdjacent D.center (verts i).val (verts j).val ↔
        j.val ∈ ((opCoreCatalog d)[gIdx]'hgIdx).adj.getD i.val #[])
    (ddd_card_eq : (dddFaces D).card = ((opCoreCatalog d)[gIdx]'hgIdx).ddd.size)
    (ddd_bijection : ∀ t ∈ ((opCoreCatalog d)[gIdx]'hgIdx).ddd.toList,
      ∃ (hi : t.1 < d) (hj : t.2.1 < d) (hk : t.2.2 < d)
        (f : D.Face), f ∈ dddFaces D ∧
        f.val = {(verts ⟨t.1, hi⟩).val, (verts ⟨t.2.1, hj⟩).val, (verts ⟨t.2.2, hk⟩).val})
    (branch_eq : ∀ i : Fin d,
      deepBranchCount D (verts i).val = ((opCoreCatalog d)[gIdx]'hgIdx).bVec.getD i.val 0)
    (dddCount_eq : ∀ i : Fin d,
      deepDddCount D (verts i).val = ((opCoreCatalog d)[gIdx]'hgIdx).jVec.getD i.val 0) :
    K4OuterplanarCoreMatch D := by
  cases hd
  exact ⟨gIdx, hgIdx, verts, adj_iff, ddd_card_eq, ddd_bijection, branch_eq, dddCount_eq⟩

/-! #### Helper Lemmas Connecting `deepVoronoiEdges`, `dddFaces`, and `VoronoiAdjacent` -/

private theorem mem_deepVoronoiEdges_pair {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {u v : Fin D.m}
    (hu : u ∈ DeepSites D) (hv : v ∈ DeepSites D) :
    ({u, v} : Finset (Fin D.m)) ∈ deepVoronoiEdges D ↔ VoronoiAdjacent D.center u v := by
  unfold deepVoronoiEdges
  rw [Finset.mem_filter, pair_mem_voronoiEdges_iff]
  constructor
  · exact fun h => h.1
  · intro hadj
    refine ⟨hadj, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

private theorem dddFace_iff_adj_triple {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {a b c : Fin D.m}
    (ha : a ∈ DeepSites D) (hb : b ∈ DeepSites D) (hc : c ∈ DeepSites D) :
    (∃ f ∈ dddFaces D, f.val = {a, b, c}) ↔
      VoronoiAdjacent D.center a b ∧ VoronoiAdjacent D.center b c ∧
      VoronoiAdjacent D.center c a := by
  constructor
  · rintro ⟨f, hf, hval⟩
    have hcard := f.card
    rw [hval] at hcard
    have hab : a ≠ b := by
      intro h; subst h
      have : ({a, a, c} : Finset (Fin D.m)).card ≤ 2 := by
        calc ({a, a, c} : Finset (Fin D.m)).card = ({a, c} : Finset (Fin D.m)).card := by
              congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hbc : b ≠ c := by
      intro h; subst h
      have : ({a, b, b} : Finset (Fin D.m)).card ≤ 2 := by
        calc ({a, b, b} : Finset (Fin D.m)).card = ({a, b} : Finset (Fin D.m)).card := by
              congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hca : c ≠ a := by
      intro h; subst h
      have : ({c, b, c} : Finset (Fin D.m)).card ≤ 2 := by
        calc ({c, b, c} : Finset (Fin D.m)).card = ({c, b} : Finset (Fin D.m)).card := by
              congr 1; ext x; simp; tauto
          _ ≤ 2 := Finset.card_le_two
      omega
    exact ⟨adjacent_of_face D f hab (by rw [hval]; simp) (by rw [hval]; simp),
      adjacent_of_face D f hbc (by rw [hval]; simp) (by rw [hval]; simp),
      adjacent_of_face D f hca (by rw [hval]; simp) (by rw [hval]; simp)⟩
  · rintro ⟨hab, hbc, hca⟩
    obtain ⟨f, hf⟩ := three_cycle_is_face D hab hbc hca
    refine ⟨f, (mem_dddFaces_iff D f).mpr ?_, hf⟩
    intro z hz
    rw [hf] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

private theorem dddFace_unique_of_val {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {f g : D.Face} (h : f.val = g.val) : f = g :=
  Subtype.ext h

private theorem deepVoronoiEdges_card_of_equiv {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {d : ℕ}
    (e : Fin d ≃ {v : Fin D.m // v ∈ DeepSites D}) :
    (deepVoronoiEdges D).card =
      ((Finset.univ : Finset (Fin d × Fin d)).filter fun p =>
        p.1.val < p.2.val ∧ VoronoiAdjacent D.center (e p.1).val (e p.2).val).card := by
  let S := (Finset.univ : Finset (Fin d × Fin d)).filter fun p =>
    p.1.val < p.2.val ∧ VoronoiAdjacent D.center (e p.1).val (e p.2).val
  have himg : S.image (fun p => ({(e p.1).val, (e p.2).val} : Finset (Fin D.m))) =
      deepVoronoiEdges D := by
    ext ed
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨_, hadj⟩, rfl⟩
      exact (mem_deepVoronoiEdges_pair D (e p.1).property (e p.2).property).mpr hadj
    · intro hed
      obtain ⟨heE, hsub⟩ := Finset.mem_filter.mp hed
      have hcard : ed.card = 2 := ((mem_voronoiEdges_iff D.center ed).mp heE).1
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have hu : u ∈ DeepSites D := hsub (by simp)
      have hv : v ∈ DeepSites D := hsub (by simp)
      have hadj : VoronoiAdjacent D.center u v :=
        (mem_deepVoronoiEdges_pair D hu hv).mp hed
      let iu := e.symm ⟨u, hu⟩
      let iv := e.symm ⟨v, hv⟩
      have hne : iu ≠ iv := fun h => huv (by
        have := congrArg (fun x => (e x).val) h
        simpa [iu, iv] using this)
      have hiu : (e iu).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
      have hiv : (e iv).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      by_cases hlt : iu.val < iv.val
      · exact ⟨(iu, iv), ⟨hlt, hiu.symm ▸ hiv.symm ▸ hadj⟩, by rw [hiu, hiv]⟩
      · have hgt : iv.val < iu.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun h => hne (Fin.ext h.symm))
        exact ⟨(iv, iu), ⟨hgt, hiv.symm ▸ hiu.symm ▸ hadj.symm⟩,
          by rw [hiu, hiv, Finset.pair_comm]⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro p1 hp1 p2 hp2 heq
  have h1 := (Finset.mem_filter.mp hp1).2.1
  have h2 := (Finset.mem_filter.mp hp2).2.1
  dsimp only at heq
  have hm1 : (e p1.1).val ∈ ({(e p2.1).val, (e p2.2).val} : Finset (Fin D.m)) := by
    rw [← heq]; simp
  have hm2 : (e p1.2).val ∈ ({(e p2.1).val, (e p2.2).val} : Finset (Fin D.m)) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  have inj : ∀ a b : Fin d, (e a).val = (e b).val → a = b :=
    fun a b h => e.injective (Subtype.ext h)
  rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
  · have e1 := inj _ _ h11; have e2 := inj _ _ h21; omega
  · exact Prod.ext (inj _ _ h11) (inj _ _ h22)
  · have e1 := inj _ _ h12; have e2 := inj _ _ h21
    have := congrArg Fin.val e1; have := congrArg Fin.val e2; omega
  · have e1 := inj _ _ h12; have e2 := inj _ _ h22; omega

private theorem dddFaces_card_of_equiv {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {d : ℕ}
    (e : Fin d ≃ {v : Fin D.m // v ∈ DeepSites D}) :
    (dddFaces D).card =
      ((Finset.univ : Finset (Fin d × Fin d × Fin d)).filter fun t =>
        t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
        VoronoiAdjacent D.center (e t.1).val (e t.2.1).val ∧
        VoronoiAdjacent D.center (e t.2.1).val (e t.2.2).val ∧
        VoronoiAdjacent D.center (e t.2.2).val (e t.1).val).card := by
  let S := (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter fun t =>
    t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
    VoronoiAdjacent D.center (e t.1).val (e t.2.1).val ∧
    VoronoiAdjacent D.center (e t.2.1).val (e t.2.2).val ∧
    VoronoiAdjacent D.center (e t.2.2).val (e t.1).val
  have himg : S.image (fun t =>
      ({(e t.1).val, (e t.2.1).val, (e t.2.2).val} : Finset (Fin D.m))) =
      (dddFaces D).image (fun f : D.Face => f.val) := by
    ext s
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨_, _, h12, h23, h31⟩, rfl⟩
      obtain ⟨f, hf, hval⟩ := (dddFace_iff_adj_triple D (e t.1).property (e t.2.1).property
        (e t.2.2).property).mpr ⟨h12, h23, h31⟩
      exact ⟨f, hf, hval⟩
    · rintro ⟨f, hf, rfl⟩
      have hsub : f.val ⊆ DeepSites D := (mem_dddFaces_iff D f).mp hf
      obtain ⟨a, b, c, hab, hac, hbc, hval⟩ := Finset.card_eq_three.mp f.card
      have ha : a ∈ DeepSites D := hsub (by rw [hval]; simp)
      have hb : b ∈ DeepSites D := hsub (by rw [hval]; simp)
      have hc : c ∈ DeepSites D := hsub (by rw [hval]; simp)
      let ia := e.symm ⟨a, ha⟩
      let ib := e.symm ⟨b, hb⟩
      let ic := e.symm ⟨c, hc⟩
      have hia : (e ia).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      have hib : (e ib).val = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
      have hic : (e ic).val = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
      have hne_ab : ia ≠ ib := fun h => hab (by rw [← hia, ← hib, h])
      have hne_bc : ib ≠ ic := fun h => hbc (by rw [← hib, ← hic, h])
      have hne_ca : ic ≠ ia := fun h => hac.symm (by rw [← hic, ← hia, h])
      have hadj : ∀ x y : Fin d, x ≠ y → (e x).val ∈ f.val → (e y).val ∈ f.val →
          VoronoiAdjacent D.center (e x).val (e y).val := fun x y hxy hx hy =>
        adjacent_of_face D f (fun h => hxy (e.injective (Subtype.ext h))) hx hy
      -- Sort `(ia, ib, ic)` into strictly ascending order `(u, v, w)`
      have hsort : ∃ u v w : Fin d, u.val < v.val ∧ v.val < w.val ∧
          ({u, v, w} : Finset (Fin d)) = {ia, ib, ic} := by
        by_cases h1 : ia.val < ib.val
        · by_cases h2 : ib.val < ic.val
          · exact ⟨ia, ib, ic, h1, h2, rfl⟩
          · by_cases h3 : ia.val < ic.val
            · exact ⟨ia, ic, ib, h3, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2)
                (fun h => hne_bc (Fin.ext h.symm)), by ext x; simp; tauto⟩
            · exact ⟨ic, ia, ib, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3)
                (fun h => hne_ca (Fin.ext h)), h1, by ext x; simp; tauto⟩
        · have h1' : ib.val < ia.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1)
            (fun h => hne_ab (Fin.ext h.symm))
          by_cases h2 : ia.val < ic.val
          · exact ⟨ib, ia, ic, h1', h2, by ext x; simp; tauto⟩
          · by_cases h3 : ib.val < ic.val
            · exact ⟨ib, ic, ia, h3, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2)
                (fun h => hne_ca (Fin.ext h)), by ext x; simp; tauto⟩
            · exact ⟨ic, ib, ia, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3)
                (fun h => hne_bc (Fin.ext h.symm)), h1', by ext x; simp; tauto⟩
      obtain ⟨u, v, w, huv, hvw, hset⟩ := hsort
      have hfeq : ({(e u).val, (e v).val, (e w).val} : Finset (Fin D.m)) = f.val := by
        rw [hval, ← hia, ← hib, ← hic]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · have hm : u ∈ ({ia, ib, ic} : Finset (Fin d)) := by rw [← hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp
          · have hm : v ∈ ({ia, ib, ic} : Finset (Fin d)) := by rw [← hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp
          · have hm : w ∈ ({ia, ib, ic} : Finset (Fin d)) := by rw [← hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl)
          · have hm : ia ∈ ({u, v, w} : Finset (Fin d)) := by rw [hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp
          · have hm : ib ∈ ({u, v, w} : Finset (Fin d)) := by rw [hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp
          · have hm : ic ∈ ({u, v, w} : Finset (Fin d)) := by rw [hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp
      refine ⟨(u, v, w), ⟨huv, hvw, ?_, ?_, ?_⟩, hfeq⟩
      · exact hadj u v (fun h => by omega) (by rw [← hfeq]; simp) (by rw [← hfeq]; simp)
      · exact hadj v w (fun h => by omega) (by rw [← hfeq]; simp) (by rw [← hfeq]; simp)
      · exact hadj w u (fun h => by omega) (by rw [← hfeq]; simp) (by rw [← hfeq]; simp)
  have hc1 := Finset.card_image_of_injective (dddFaces D) (fun f g h => Subtype.ext h)
  have hc2 : (S.image fun t => ({(e t.1).val, (e t.2.1).val, (e t.2.2).val} : Finset (Fin D.m))).card =
      S.card := by
    apply Finset.card_image_of_injOn
    intro t1 ht1 t2 ht2 heq
    have h1 := (Finset.mem_filter.mp ht1).2
    have h2 := (Finset.mem_filter.mp ht2).2
    dsimp only at heq
    have inj : ∀ a b : Fin d, (e a).val = (e b).val → a = b :=
      fun a b h => e.injective (Subtype.ext h)
    have hmem : ∀ x ∈ ({t1.1, t1.2.1, t1.2.2} : Finset (Fin d)),
        x ∈ ({t2.1, t2.2.1, t2.2.2} : Finset (Fin d)) := by
      intro x hx
      have hmx : (e x).val ∈ ({(e t2.1).val, (e t2.2.1).val, (e t2.2.2).val} : Finset (Fin D.m)) := by
        rw [← heq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmx ⊢
      rcases hmx with h | h | h
      · exact Or.inl (inj _ _ h)
      · exact Or.inr (Or.inl (inj _ _ h))
      · exact Or.inr (Or.inr (inj _ _ h))
    have h1a := hmem t1.1 (by simp)
    have h1b := hmem t1.2.1 (by simp)
    have h1c := hmem t1.2.2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1a h1b h1c
    have hval1 : t1.1 = t2.1 ∧ t1.2.1 = t2.2.1 ∧ t1.2.2 = t2.2.2 := by
      rcases h1a with ha | ha | ha <;> rcases h1b with hb | hb | hb <;>
        rcases h1c with hc | hc | hc
      all_goals
        try (exact ⟨ha, hb, hc⟩)
      all_goals
        exfalso
        have := congrArg Fin.val ha
        have := congrArg Fin.val hb
        have := congrArg Fin.val hc
        omega
    exact Prod.ext hval1.1 (Prod.ext hval1.2.1 hval1.2.2)
  rw [← hc1, ← himg, hc2]

/-- **Unconditional Outerplanar Deep-Core Classification Theorem on Raw `D`**:
for ANY `D: RadialStrictVoronoiCover 30 radius` with `deepCount D ∈ {2, 3, 4}`
satisfying the deep-subgraph Euler identity
`(deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card`,
the deep subgraph of `D` is unconditionally isomorphic to one of the 7 canonical
graphs in `opCoreCatalog (deepCount D)` (with exact `deepBranchCount`,
`deepDddCount`, and `1 ≤ deepDegree D v` for all `v ∈ DeepSites D`). -/
theorem classify_outerplanar_deep_core (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    Nonempty (K4OuterplanarCoreMatch D) ∧
    (∀ v ∈ DeepSites D, 1 ≤ deepDegree D v) := by
  have hcard : Fintype.card {v : Fin D.m // v ∈ DeepSites D} = deepCount D := by
    rw [Fintype.card_coe, DeepSites_card]
  -- Helper: compute `deepDegree` and `deepDddCount` from an isomorphism `e`
  have hdeg_of_iso : ∀ (d : ℕ) (hd_eq : deepCount D = d)
      (e : Fin d ≃ {v : Fin D.m // v ∈ DeepSites D}) (i : Fin d),
      deepDegree D (e i).val =
        (Finset.univ.filter fun j : Fin d => VoronoiAdjacent D.center (e i).val (e j).val).card := by
    intro d _ e i
    unfold deepDegree
    have himg : (Finset.univ.filter fun j : Fin d =>
        VoronoiAdjacent D.center (e i).val (e j).val).image (fun j => (e j).val) =
        neighbors D.center (e i).val ∩ DeepSites D := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_neighbors]
      constructor
      · rintro ⟨j, hadj, rfl⟩
        exact ⟨hadj, (e j).property⟩
      · rintro ⟨hadj, hw⟩
        refine ⟨e.symm ⟨w, hw⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩
        simpa [congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)] using hadj
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
  rcases hd with hd2 | hd3 | hd4
  · -- Case d = 2: K_2
    let e0 : Fin 2 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
      (Fintype.equivFinOfCardEq (hcard.trans hd2)).symm
    have heCard := deepVoronoiEdges_card_of_equiv D e0
    have hfCard := dddFaces_card_of_equiv D e0
    have htri0 : (dddFaces D).card = 0 := by
      rw [hfCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have h := (Finset.mem_filter.mp ht).2
      omega
    have hadj01 : VoronoiAdjacent D.center (e0 0).val (e0 1).val := by
      by_contra hna
      have he0 : (deepVoronoiEdges D).card = 0 := by
        rw [heCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hp1 : p.1 = 0 := Fin.ext (by omega)
        have hp2 : p.2 = 1 := Fin.ext (by omega)
        rw [hp1, hp2] at h
        exact hna h.2
      omega
    have hadj_iff : ∀ i j : Fin 2,
        VoronoiAdjacent D.center (e0 i).val (e0 j).val ↔
          j.val ∈ ((opCoreCatalog 2)[0]'(by decide)).adj.getD i.val #[] := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [opCoreCatalog, hadj01, hadj01.symm]
      · exact fun h => h.1 rfl
      · exact fun h => h.1 rfl
    have hbr : ∀ i : Fin 2, deepBranchCount D (e0 i).val = 1 ∧ deepDddCount D (e0 i).val = 0 ∧
        deepDegree D (e0 i).val = 1 := by
      intro i
      have hddd0 : deepDddCount D (e0 i).val = 0 := by
        unfold deepDddCount
        have hemp : dddFaces D = ∅ := Finset.card_eq_zero.mp htri0
        simp [hemp]
      have hdeg1 : deepDegree D (e0 i).val = 1 := by
        rw [hdeg_of_iso 2 hd2 e0 i]
        have heq : (Finset.univ.filter fun j : Fin 2 =>
            VoronoiAdjacent D.center (e0 i).val (e0 j).val) =
            Finset.univ.filter fun j : Fin 2 => (i != j) = true := by
          ext j; fin_cases i <;> fin_cases j <;> simp [hadj_iff, opCoreCatalog]
        rw [heq, card_fin_filter_eq_length]; fin_cases i <;> decide
      have hsplit := (deep_dss_run_n2_n3_on_cover D (e0 i).property).2.1
      omega
    refine ⟨⟨mkCoreMatchOfEq hd2 0 (by decide) e0 hadj_iff htri0
      (fun t ht => by simp [opCoreCatalog] at ht)
      (fun i => by have := (hbr i).1; fin_cases i <;> simpa [opCoreCatalog] using this)
      (fun i => by have := (hbr i).2.1; fin_cases i <;> simpa [opCoreCatalog] using this)⟩,
      fun v hv => ?_⟩
    · let i := e0.symm ⟨v, hv⟩
      have hi : (e0 i).val = v := congrArg Subtype.val (e0.apply_symm_apply ⟨v, hv⟩)
      rw [← hi, (hbr i).2.2]
  · -- Case d = 3: K_3 or P_3
    let e0 : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
      (Fintype.equivFinOfCardEq (hcard.trans hd3)).symm
    let e01 : Bool := decide (VoronoiAdjacent D.center (e0 0).val (e0 1).val)
    let e02 : Bool := decide (VoronoiAdjacent D.center (e0 0).val (e0 2).val)
    let e12 : Bool := decide (VoronoiAdjacent D.center (e0 1).val (e0 2).val)
    have hadj0 : ∀ i j : Fin 3,
        VoronoiAdjacent D.center (e0 i).val (e0 j).val ↔ adjOf3 e01 e02 e12 i j = true := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        (simp only [adjOf3, e01, e02, e12, decide_eq_true_eq]
         first | rfl | exact voronoiAdjacent_symm_iff D _ _ | exact ⟨fun h => (h.1 rfl).elim, Bool.noConfusion⟩)
    have heCard : (deepVoronoiEdges D).card = b2n e01 + b2n e02 + b2n e12 := by
      rw [deepVoronoiEdges_card_of_equiv D e0]
      have hfilt : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
          p.1.val < p.2.val ∧ VoronoiAdjacent D.center (e0 p.1).val (e0 p.2).val) =
          Finset.univ.filter fun p : Fin 3 × Fin 3 =>
            p.1.val < p.2.val ∧ adjOf3 e01 e02 e12 p.1 p.2 = true := by
        ext p; simp [hadj0]
      rw [hfilt]; exact edges_card_adj3 e01 e02 e12
    have hfCard : (dddFaces D).card = b2n (e01 && e02 && e12) := by
      rw [dddFaces_card_of_equiv D e0]
      have hfilt : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
          t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
          VoronoiAdjacent D.center (e0 t.1).val (e0 t.2.1).val ∧
          VoronoiAdjacent D.center (e0 t.2.1).val (e0 t.2.2).val ∧
          VoronoiAdjacent D.center (e0 t.2.2).val (e0 t.1).val) =
          Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
            t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
            adjOf3 e01 e02 e12 t.1 t.2.1 = true ∧
            adjOf3 e01 e02 e12 t.2.1 t.2.2 = true ∧
            adjOf3 e01 e02 e12 t.2.2 t.1 = true := by
        ext t; simp [hadj0]
      rw [hfilt]; exact tris_card_adj3 e01 e02 e12
    have heulB : b2n e01 + b2n e02 + b2n e12 + 1 = 3 + b2n (e01 && e02 && e12) := by
      rw [← heCard, ← hfCard, ← hd3]; exact hEuler
    obtain ⟨gIdx, p, hpMem, hpIso⟩ := finite_classify_d3 e01 e02 e12 heulB
    let pEquiv : Fin 3 ≃ Fin 3 := Equiv.ofBijective (applyPerm3 p) (perms3_bijective p hpMem)
    let e : Fin 3 ≃ {v : Fin D.m // v ∈ DeepSites D} := pEquiv.trans e0
    have hadj_e : ∀ i j : Fin 3,
        VoronoiAdjacent D.center (e i).val (e j).val ↔ catAdj3 gIdx i j = true := by
      intro i j
      change VoronoiAdjacent D.center (e0 (applyPerm3 p i)).val (e0 (applyPerm3 p j)).val ↔ _
      rw [hadj0 (applyPerm3 p i) (applyPerm3 p j), hpIso i j]
    have hddd_eq : (dddFaces D).card = ((opCoreCatalog 3)[gIdx.val]'gIdx.isLt).ddd.size := by
      rw [dddFaces_card_of_equiv D e]
      have hfilt : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
          t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
          VoronoiAdjacent D.center (e t.1).val (e t.2.1).val ∧
          VoronoiAdjacent D.center (e t.2.1).val (e t.2.2).val ∧
          VoronoiAdjacent D.center (e t.2.2).val (e t.1).val) =
          Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 =>
            t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
            catAdj3 gIdx t.1 t.2.1 = true ∧
            catAdj3 gIdx t.2.1 t.2.2 = true ∧
            catAdj3 gIdx t.2.2 t.1 = true := by
        ext t; simp [hadj_e]
      rw [hfilt]; exact tris_card_cat3 gIdx
    have hddd_cnt : ∀ i : Fin 3,
        deepDddCount D (e i).val = ((opCoreCatalog 3)[gIdx.val]'gIdx.isLt).jVec.getD i.val 0 := by
      intro i
      fin_cases gIdx
      · -- gIdx = 0: K_3, single triangle {e 0, e 1, e 2}
        have h12 : VoronoiAdjacent D.center (e 0).val (e 1).val := (hadj_e 0 1).mpr (by decide)
        have h23 : VoronoiAdjacent D.center (e 1).val (e 2).val := (hadj_e 1 2).mpr (by decide)
        have h31 : VoronoiAdjacent D.center (e 2).val (e 0).val := (hadj_e 2 0).mpr (by decide)
        obtain ⟨f0, hf0, hval0⟩ := (dddFace_iff_adj_triple D (e 0).property (e 1).property
          (e 2).property).mpr ⟨h12, h23, h31⟩
        have hsing : dddFaces D = {f0} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hf0, fun f hf => ?_⟩
          have hc : (dddFaces D).card = 1 := by simpa [opCoreCatalog] using hddd_eq
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
          have h1 : f ∈ ({g} : Finset D.Face) := hg ▸ hf
          have h2 : f0 ∈ ({g} : Finset D.Face) := hg ▸ hf0
          simp only [Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        unfold deepDddCount
        rw [hsing]
        have hmem : (e i).val ∈ f0.val := by rw [hval0]; fin_cases i <;> simp
        have hinter : incidentFaces D (e i).val ∩ {f0} = {f0} := by
          ext f; simp [incidentFaces, actualDelaunayFaces, hmem]
        rw [hinter, Finset.card_singleton]
        fin_cases i <;> rfl
      · -- gIdx = 1: P_3, 0 triangles
        have hemp : dddFaces D = ∅ := Finset.card_eq_zero.mp (by simpa [opCoreCatalog] using hddd_eq)
        unfold deepDddCount; rw [hemp]; fin_cases i <;> simp [opCoreCatalog]
    have hdeg_e : ∀ i : Fin 3,
        deepDegree D (e i).val =
          ((opCoreCatalog 3)[gIdx.val]'gIdx.isLt).bVec.getD i.val 0 +
          ((opCoreCatalog 3)[gIdx.val]'gIdx.isLt).jVec.getD i.val 0 ∧
        1 ≤ deepDegree D (e i).val := by
      intro i
      rw [hdeg_of_iso 3 hd3 e i]
      have hfilt : (Finset.univ.filter fun j : Fin 3 =>
          VoronoiAdjacent D.center (e i).val (e j).val) =
          Finset.univ.filter fun j : Fin 3 => catAdj3 gIdx i j = true := by
        ext j; simp [hadj_e]
      rw [hfilt, card_fin_filter_eq_length]
      exact opCatalog_deg_split_d3 gIdx i
    refine ⟨⟨mkCoreMatchOfEq hd3 gIdx.val gIdx.isLt e
      (fun i j => (hadj_e i j).trans (catAdj3_iff_mem gIdx i j))
      hddd_eq ?_ (fun i => by
        have hsplit := (deep_dss_run_n2_n3_on_cover D (e i).property).2.1
        have hd' := (hdeg_e i).1
        have hj' := hddd_cnt i
        omega) hddd_cnt⟩, fun v hv => ?_⟩
    · intro t ht
      fin_cases gIdx
      · change t ∈ [(0, 1, 2)] at ht
        simp only [List.mem_singleton] at ht
        subst ht
        have h12 : VoronoiAdjacent D.center (e 0).val (e 1).val := (hadj_e 0 1).mpr (by decide)
        have h23 : VoronoiAdjacent D.center (e 1).val (e 2).val := (hadj_e 1 2).mpr (by decide)
        have h31 : VoronoiAdjacent D.center (e 2).val (e 0).val := (hadj_e 2 0).mpr (by decide)
        obtain ⟨f0, hf0, hval0⟩ := (dddFace_iff_adj_triple D (e 0).property (e 1).property
          (e 2).property).mpr ⟨h12, h23, h31⟩
        exact ⟨by decide, by decide, by decide, f0, hf0, hval0⟩
      · simp [opCoreCatalog] at ht
    · let i := e.symm ⟨v, hv⟩
      have hi : (e i).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      rw [← hi]; exact (hdeg_e i).2
  · -- Case d = 4: P_4, K_{1,3}, TriTail, or K_4 - e
    let e0 : Fin 4 ≃ {v : Fin D.m // v ∈ DeepSites D} :=
      (Fintype.equivFinOfCardEq (hcard.trans hd4)).symm
    let e01 : Bool := decide (VoronoiAdjacent D.center (e0 0).val (e0 1).val)
    let e02 : Bool := decide (VoronoiAdjacent D.center (e0 0).val (e0 2).val)
    let e03 : Bool := decide (VoronoiAdjacent D.center (e0 0).val (e0 3).val)
    let e12 : Bool := decide (VoronoiAdjacent D.center (e0 1).val (e0 2).val)
    let e13 : Bool := decide (VoronoiAdjacent D.center (e0 1).val (e0 3).val)
    let e23 : Bool := decide (VoronoiAdjacent D.center (e0 2).val (e0 3).val)
    have hadj0 : ∀ i j : Fin 4,
        VoronoiAdjacent D.center (e0 i).val (e0 j).val ↔
          adjOf4 e01 e02 e03 e12 e13 e23 i j = true := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        (simp only [adjOf4, e01, e02, e03, e12, e13, e23, decide_eq_true_eq]
         first | rfl | exact voronoiAdjacent_symm_iff D _ _ | exact ⟨fun h => (h.1 rfl).elim, Bool.noConfusion⟩)
    have heCard : (deepVoronoiEdges D).card =
        b2n e01 + b2n e02 + b2n e03 + b2n e12 + b2n e13 + b2n e23 := by
      rw [deepVoronoiEdges_card_of_equiv D e0]
      have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
          p.1.val < p.2.val ∧ VoronoiAdjacent D.center (e0 p.1).val (e0 p.2).val) =
          Finset.univ.filter fun p : Fin 4 × Fin 4 =>
            p.1.val < p.2.val ∧ adjOf4 e01 e02 e03 e12 e13 e23 p.1 p.2 = true := by
        ext p; simp [hadj0]
      rw [hfilt]; exact edges_card_adj4 e01 e02 e03 e12 e13 e23
    have hfCard : (dddFaces D).card =
        b2n (e01 && e02 && e12) + b2n (e01 && e03 && e13) +
        b2n (e02 && e03 && e23) + b2n (e12 && e13 && e23) := by
      rw [dddFaces_card_of_equiv D e0]
      have hfilt : (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
          t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
          VoronoiAdjacent D.center (e0 t.1).val (e0 t.2.1).val ∧
          VoronoiAdjacent D.center (e0 t.2.1).val (e0 t.2.2).val ∧
          VoronoiAdjacent D.center (e0 t.2.2).val (e0 t.1).val) =
          Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
            t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
            adjOf4 e01 e02 e03 e12 e13 e23 t.1 t.2.1 = true ∧
            adjOf4 e01 e02 e03 e12 e13 e23 t.2.1 t.2.2 = true ∧
            adjOf4 e01 e02 e03 e12 e13 e23 t.2.2 t.1 = true := by
        ext t; simp [hadj0]
      rw [hfilt]; exact tris_card_adj4 e01 e02 e03 e12 e13 e23
    have hle5 : b2n e01 + b2n e02 + b2n e03 + b2n e12 + b2n e13 + b2n e23 ≤ 5 := by
      by_contra hgt
      have h6 : b2n e01 + b2n e02 + b2n e03 + b2n e12 + b2n e13 + b2n e23 = 6 := by
        have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
        have := hb e01; have := hb e02; have := hb e03
        have := hb e12; have := hb e13; have := hb e23
        omega
      have hall : e01 = true ∧ e02 = true ∧ e03 = true ∧ e12 = true ∧ e13 = true ∧ e23 = true := by
        have h1 : ∀ b1 b2 b3 b4 b5 b6 : Bool,
            b2n b1 + b2n b2 + b2n b3 + b2n b4 + b2n b5 + b2n b6 = 6 →
            b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true := by decide
        exact h1 e01 e02 e03 e12 e13 e23 h6
      let emb : Fin 4 ↪ Fin D.m :=
        ⟨fun i => (e0 i).val, fun a b h => e0.injective (Subtype.ext h)⟩
      exact no_deep_four_clique D emb (fun i j hij => by
        rw [show emb i = (e0 i).val from rfl, show emb j = (e0 j).val from rfl, hadj0]
        rcases hall with ⟨h1, h2, h3, h4, h5, h6'⟩
        fin_cases i <;> fin_cases j <;> simp_all [adjOf4])
    have heulB : b2n e01 + b2n e02 + b2n e03 + b2n e12 + b2n e13 + b2n e23 + 1 =
        4 + (b2n (e01 && e02 && e12) + b2n (e01 && e03 && e13) +
             b2n (e02 && e03 && e23) + b2n (e12 && e13 && e23)) := by
      rw [← heCard, ← hfCard, ← hd4]; exact hEuler
    obtain ⟨gIdx, p, hpMem, hpIso⟩ := finite_classify_d4 e01 e02 e03 e12 e13 e23 heulB hle5
    let pEquiv : Fin 4 ≃ Fin 4 := Equiv.ofBijective (applyPerm4 p) (perms4_bijective p hpMem)
    let e : Fin 4 ≃ {v : Fin D.m // v ∈ DeepSites D} := pEquiv.trans e0
    have hadj_e : ∀ i j : Fin 4,
        VoronoiAdjacent D.center (e i).val (e j).val ↔ catAdj4 gIdx i j = true := by
      intro i j
      change VoronoiAdjacent D.center (e0 (applyPerm4 p i)).val (e0 (applyPerm4 p j)).val ↔ _
      rw [hadj0 (applyPerm4 p i) (applyPerm4 p j), hpIso i j]
    have hddd_eq : (dddFaces D).card = ((opCoreCatalog 4)[gIdx.val]'gIdx.isLt).ddd.size := by
      rw [dddFaces_card_of_equiv D e]
      have hfilt : (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
          t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
          VoronoiAdjacent D.center (e t.1).val (e t.2.1).val ∧
          VoronoiAdjacent D.center (e t.2.1).val (e t.2.2).val ∧
          VoronoiAdjacent D.center (e t.2.2).val (e t.1).val) =
          Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
            t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val ∧
            catAdj4 gIdx t.1 t.2.1 = true ∧
            catAdj4 gIdx t.2.1 t.2.2 = true ∧
            catAdj4 gIdx t.2.2 t.1 = true := by
        ext t; simp [hadj_e]
      rw [hfilt]; exact tris_card_cat4 gIdx
    have hddd_cnt : ∀ i : Fin 4,
        deepDddCount D (e i).val = ((opCoreCatalog 4)[gIdx.val]'gIdx.isLt).jVec.getD i.val 0 := by
      intro i
      fin_cases gIdx
      · -- gIdx = 0: P_4, 0 triangles
        have hemp : dddFaces D = ∅ := Finset.card_eq_zero.mp (by simpa [opCoreCatalog] using hddd_eq)
        unfold deepDddCount; rw [hemp]; fin_cases i <;> simp [opCoreCatalog]
      · -- gIdx = 1: K_{1,3}, 0 triangles
        have hemp : dddFaces D = ∅ := Finset.card_eq_zero.mp (by simpa [opCoreCatalog] using hddd_eq)
        unfold deepDddCount; rw [hemp]; fin_cases i <;> simp [opCoreCatalog]
      · -- gIdx = 2: TriTail, 1 triangle (0, 1, 2)
        have h12 : VoronoiAdjacent D.center (e 0).val (e 1).val := (hadj_e 0 1).mpr (by decide)
        have h23 : VoronoiAdjacent D.center (e 1).val (e 2).val := (hadj_e 1 2).mpr (by decide)
        have h31 : VoronoiAdjacent D.center (e 2).val (e 0).val := (hadj_e 2 0).mpr (by decide)
        obtain ⟨f0, hf0, hval0⟩ := (dddFace_iff_adj_triple D (e 0).property (e 1).property
          (e 2).property).mpr ⟨h12, h23, h31⟩
        have hsing : dddFaces D = {f0} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hf0, fun f hf => ?_⟩
          have hc : (dddFaces D).card = 1 := by simpa [opCoreCatalog] using hddd_eq
          obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
          have h1 : f ∈ ({g} : Finset D.Face) := hg ▸ hf
          have h2 : f0 ∈ ({g} : Finset D.Face) := hg ▸ hf0
          simp only [Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        unfold deepDddCount
        rw [hsing]
        have hne30 : (e 3).val ≠ (e 0).val := fun h => by have := e.injective (Subtype.ext h); cases this
        have hne31 : (e 3).val ≠ (e 1).val := fun h => by have := e.injective (Subtype.ext h); cases this
        have hne32 : (e 3).val ≠ (e 2).val := fun h => by have := e.injective (Subtype.ext h); cases this
        fin_cases i
        · have hm : (e 0).val ∈ f0.val := by rw [hval0]; simp
          have : incidentFaces D (e 0).val ∩ {f0} = {f0} := by
            ext f; simp [incidentFaces, actualDelaunayFaces, hm]
          change (incidentFaces D (e 0).val ∩ {f0}).card = 1
          rw [this]; rfl
        · have hm : (e 1).val ∈ f0.val := by rw [hval0]; simp
          have : incidentFaces D (e 1).val ∩ {f0} = {f0} := by
            ext f; simp [incidentFaces, actualDelaunayFaces, hm]
          change (incidentFaces D (e 1).val ∩ {f0}).card = 1
          rw [this]; rfl
        · have hm : (e 2).val ∈ f0.val := by rw [hval0]; simp
          have : incidentFaces D (e 2).val ∩ {f0} = {f0} := by
            ext f; simp [incidentFaces, actualDelaunayFaces, hm]
          change (incidentFaces D (e 2).val ∩ {f0}).card = 1
          rw [this]; rfl
        · have hm : (e 3).val ∉ f0.val := by rw [hval0]; simp [hne30, hne31, hne32]
          have : incidentFaces D (e 3).val ∩ {f0} = ∅ := by
            ext f; simp [incidentFaces, actualDelaunayFaces, hm]
          change (incidentFaces D (e 3).val ∩ {f0}).card = 0
          rw [this]; rfl
      · -- gIdx = 3: K_4 - e, 2 triangles (0, 1, 2) and (0, 2, 3)
        have h01 : VoronoiAdjacent D.center (e 0).val (e 1).val := (hadj_e 0 1).mpr (by decide)
        have h12 : VoronoiAdjacent D.center (e 1).val (e 2).val := (hadj_e 1 2).mpr (by decide)
        have h20 : VoronoiAdjacent D.center (e 2).val (e 0).val := (hadj_e 2 0).mpr (by decide)
        have h02 : VoronoiAdjacent D.center (e 0).val (e 2).val := (hadj_e 0 2).mpr (by decide)
        have h23 : VoronoiAdjacent D.center (e 2).val (e 3).val := (hadj_e 2 3).mpr (by decide)
        have h30 : VoronoiAdjacent D.center (e 3).val (e 0).val := (hadj_e 3 0).mpr (by decide)
        obtain ⟨f0, hf0, hval0⟩ := (dddFace_iff_adj_triple D (e 0).property (e 1).property
          (e 2).property).mpr ⟨h01, h12, h20⟩
        obtain ⟨f1, hf1, hval1⟩ := (dddFace_iff_adj_triple D (e 0).property (e 2).property
          (e 3).property).mpr ⟨h02, h23, h30⟩
        have hne : ∀ a b : Fin 4, a ≠ b → (e a).val ≠ (e b).val :=
          fun a b h he => h (e.injective (Subtype.ext he))
        have hfne : f0 ≠ f1 := by
          intro h
          have hm : (e 1).val ∈ f1.val := by rw [← h, hval0]; simp
          rw [hval1] at hm
          simp [hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)] at hm
        have hpair : dddFaces D = {f0, f1} := by
          apply Finset.eq_of_subset_of_card_le
          · intro f hf
            have hsub : ({f0, f1} : Finset D.Face) ⊆ dddFaces D := by
              intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl <;> assumption
            have hcard2 : (dddFaces D).card = 2 := by simpa [opCoreCatalog] using hddd_eq
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair hfne])
            exact heq ▸ hf
          · rw [Finset.card_pair hfne, hddd_eq]; decide
        unfold deepDddCount
        rw [hpair]
        fin_cases i
        · have hm0 : (e 0).val ∈ f0.val := by rw [hval0]; simp
          have hm1 : (e 0).val ∈ f1.val := by rw [hval1]; simp
          have : incidentFaces D (e 0).val ∩ {f0, f1} = {f0, f1} := by
            ext f; simp [incidentFaces, actualDelaunayFaces]; rintro (rfl | rfl) <;> assumption
          change (incidentFaces D (e 0).val ∩ {f0, f1}).card = 2
          rw [this, Finset.card_pair hfne]
        · have hm0 : (e 1).val ∈ f0.val := by rw [hval0]; simp
          have hm1 : (e 1).val ∉ f1.val := by
            rw [hval1]; simp [hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)]
          have : incidentFaces D (e 1).val ∩ {f0, f1} = {f0} := by
            ext f; simp only [Finset.mem_inter, incidentFaces, actualDelaunayFaces,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hf, h | h⟩
              · exact h
              · exact (hm1 (h ▸ hf)).elim
            · rintro rfl; exact ⟨hm0, Or.inl rfl⟩
          change (incidentFaces D (e 1).val ∩ {f0, f1}).card = 1
          rw [this]; rfl
        · have hm0 : (e 2).val ∈ f0.val := by rw [hval0]; simp
          have hm1 : (e 2).val ∈ f1.val := by rw [hval1]; simp
          have : incidentFaces D (e 2).val ∩ {f0, f1} = {f0, f1} := by
            ext f; simp [incidentFaces, actualDelaunayFaces]; rintro (rfl | rfl) <;> assumption
          change (incidentFaces D (e 2).val ∩ {f0, f1}).card = 2
          rw [this, Finset.card_pair hfne]
        · have hm0 : (e 3).val ∉ f0.val := by
            rw [hval0]; simp [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
          have hm1 : (e 3).val ∈ f1.val := by rw [hval1]; simp
          have : incidentFaces D (e 3).val ∩ {f0, f1} = {f1} := by
            ext f; simp only [Finset.mem_inter, incidentFaces, actualDelaunayFaces,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hf, h | h⟩
              · exact (hm0 (h ▸ hf)).elim
              · exact h
            · rintro rfl; exact ⟨hm1, Or.inr rfl⟩
          change (incidentFaces D (e 3).val ∩ {f0, f1}).card = 1
          rw [this]; rfl
    have hdeg_e : ∀ i : Fin 4,
        deepDegree D (e i).val =
          ((opCoreCatalog 4)[gIdx.val]'gIdx.isLt).bVec.getD i.val 0 +
          ((opCoreCatalog 4)[gIdx.val]'gIdx.isLt).jVec.getD i.val 0 ∧
        1 ≤ deepDegree D (e i).val := by
      intro i
      rw [hdeg_of_iso 4 hd4 e i]
      have hfilt : (Finset.univ.filter fun j : Fin 4 =>
          VoronoiAdjacent D.center (e i).val (e j).val) =
          Finset.univ.filter fun j : Fin 4 => catAdj4 gIdx i j = true := by
        ext j; simp [hadj_e]
      rw [hfilt, card_fin_filter_eq_length]
      exact opCatalog_deg_split_d4 gIdx i
    refine ⟨⟨mkCoreMatchOfEq hd4 gIdx.val gIdx.isLt e
      (fun i j => (hadj_e i j).trans (catAdj4_iff_mem gIdx i j))
      hddd_eq ?_ (fun i => by
        have hsplit := (deep_dss_run_n2_n3_on_cover D (e i).property).2.1
        have hd' := (hdeg_e i).1
        have hj' := hddd_cnt i
        omega) hddd_cnt⟩, fun v hv => ?_⟩
    · intro t ht
      fin_cases gIdx
      · simp [opCoreCatalog] at ht
      · simp [opCoreCatalog] at ht
      · change t ∈ [(0, 1, 2)] at ht
        simp only [List.mem_singleton] at ht
        subst ht
        have h01 : VoronoiAdjacent D.center (e 0).val (e 1).val := (hadj_e 0 1).mpr (by decide)
        have h12 : VoronoiAdjacent D.center (e 1).val (e 2).val := (hadj_e 1 2).mpr (by decide)
        have h20 : VoronoiAdjacent D.center (e 2).val (e 0).val := (hadj_e 2 0).mpr (by decide)
        obtain ⟨f0, hf0, hval0⟩ := (dddFace_iff_adj_triple D (e 0).property (e 1).property
          (e 2).property).mpr ⟨h01, h12, h20⟩
        exact ⟨by decide, by decide, by decide, f0, hf0, hval0⟩
      · change t ∈ [(0, 1, 2), (0, 2, 3)] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · have h01 : VoronoiAdjacent D.center (e 0).val (e 1).val := (hadj_e 0 1).mpr (by decide)
          have h12 : VoronoiAdjacent D.center (e 1).val (e 2).val := (hadj_e 1 2).mpr (by decide)
          have h20 : VoronoiAdjacent D.center (e 2).val (e 0).val := (hadj_e 2 0).mpr (by decide)
          obtain ⟨f0, hf0, hval0⟩ := (dddFace_iff_adj_triple D (e 0).property (e 1).property
            (e 2).property).mpr ⟨h01, h12, h20⟩
          exact ⟨by decide, by decide, by decide, f0, hf0, hval0⟩
        · have h02 : VoronoiAdjacent D.center (e 0).val (e 2).val := (hadj_e 0 2).mpr (by decide)
          have h23 : VoronoiAdjacent D.center (e 2).val (e 3).val := (hadj_e 2 3).mpr (by decide)
          have h30 : VoronoiAdjacent D.center (e 3).val (e 0).val := (hadj_e 3 0).mpr (by decide)
          obtain ⟨f1, hf1, hval1⟩ := (dddFace_iff_adj_triple D (e 0).property (e 2).property
            (e 3).property).mpr ⟨h02, h23, h30⟩
          exact ⟨by decide, by decide, by decide, f1, hf1, hval1⟩
    · let i := e.symm ⟨v, hv⟩
      have hi : (e i).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      rw [← hi]; exact (hdeg_e i).2

/-- Canonical `IntCoreTuple` directly from raw `D` satisfying `deepCount D ∈ {2, 3, 4}`
and the deep-subgraph Euler identity. -/
noncomputable def coreTupleOfEuler (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    IntCoreTuple :=
  coreTupleOfMatch (Classical.choice (classify_outerplanar_deep_core D hd hEuler).1)

theorem coreTupleOfEuler_dddFaces (D : RadialStrictVoronoiCover 30 radius)
    (hd : deepCount D = 2 ∨ deepCount D = 3 ∨ deepCount D = 4)
    (hEuler : (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    (coreTupleOfEuler D hd hEuler).dddFaces = (dddFaces D).card :=
  (Classical.choice (classify_outerplanar_deep_core D hd hEuler).1).ddd_card_eq.symm

/-- Unconditional positivity `0 < B0` from any cyclic excised complex `E: K4ExcisedComplex D B0`. -/
theorem excised_B0_pos {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : 0 < B0 := by
  by_contra h0
  have hB0 : B0 = 0 := by omega
  subst hB0
  have hcov := E.bnd_cover
  have hemp : (Finset.univ : Finset (Fin 0)).biUnion (fun i => (E.blocks i).excisedBndEdges) = ∅ := by
    simp
  rw [hemp] at hcov
  have h7 := seven_le_boundary D
  have hne : (Finset.univ : Finset (Fin D.B)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [← hcov] at hne
  exact Finset.not_nonempty_empty hne

/-- Every non-leaf-cut excision block (`.ordinary`, `.singleEar`, `.forwardQuad`,
`.backwardQuad`, `.leaf4`) is unconditionally disjoint from `dddFaces D`. -/
theorem excisedBlock_disjoint_dddFaces_of_nonCm4 {D : RadialStrictVoronoiCover 30 radius}
    (blk : K4ExcisionBlock D)
    (hNonCm4 : ∀ k u x hs padV pp h1 h2 h3 h4 fs,
      blk ≠ K4ExcisionBlock.leaf4Cm4 k u x hs padV pp h1 h2 h3 h4 fs) :
    Disjoint blk.excisedFaces (dddFaces D) := by
  rw [Finset.disjoint_left]
  intro f hfExc hfDdd
  have hsub : f.val ⊆ DeepSites D := (mem_dddFaces_iff D f).mp hfDdd
  cases blk with
  | ordinary k => simp [K4ExcisionBlock.excisedFaces] at hfExc
  | singleEar kEar _ =>
    simp only [K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hfExc
    subst hfExc
    exact Finset.disjoint_left.mp (disjoint_boundary_deep D)
      (D.boundary.owner_boundary kEar) (hsub (boundaryEdgeFace_mem_left D kEar))
  | forwardQuad kEar _ =>
    simp only [K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfExc
    rcases hfExc with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D)
        (D.boundary.owner_boundary kEar) (hsub (boundaryEdgeFace_mem_left D kEar))
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D)
        (D.boundary.owner_boundary (D.boundary.next kEar))
        (hsub (boundaryEdgeFace_mem_left D (D.boundary.next kEar)))
  | backwardQuad kEar _ =>
    simp only [K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfExc
    rcases hfExc with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D)
        (D.boundary.owner_boundary kEar) (hsub (boundaryEdgeFace_mem_left D kEar))
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D)
        (D.boundary.owner_boundary _) (hsub (boundaryEdgeFace_mem_left D _))
  | leaf4 lf _ =>
    simp only [K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hfExc
    have hx : lf.x ∈ f.val := by
      rcases hfExc with rfl | rfl | rfl | rfl
      · rw [lf.hf1_val]; simp
      · rw [lf.hf2_val]; simp
      · rw [lf.hf3_val]; simp
      · rw [lf.hf4_val]; simp
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) lf.x_shell (hsub hx)
  | leaf4Cm4 k u x hs padV pp h1 h2 h3 h4 fs =>
    exact (hNonCm4 k u x hs padV pp h1 h2 h3 h4 fs rfl).elim

/-- Whenever every excision block in `E` avoids `dddFaces D` (automatic for all
blocks except `.leaf4Cm4`), all `DDD` faces survive inside `E.survivingFaces`. -/
theorem dddFaces_subset_survivingFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0)
    (hDisj : ∀ i : Fin B0, Disjoint (E.blocks i).excisedFaces (dddFaces D)) :
    dddFaces D ⊆ E.survivingFaces := by
  intro f hf
  rw [K4ExcisedComplex.survivingFaces, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ f, ?_⟩
  intro hExc
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hExc
  exact Finset.disjoint_left.mp (hDisj i) hi hf

/-- Every `f ∈ dddFaces D` has a sorted triple of distinct deep vertices
`P.tauOf v0 ≤ P.tauOf v1 ≤ P.tauOf v2`. -/
theorem dddFace_sorted_tau_triple {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (P : K4DualPriceData D cert)
    {f : D.Face} (hf : f ∈ dddFaces D) :
    ∃ v0 v1 v2 : Fin D.m,
      v0 ≠ v1 ∧ v1 ≠ v2 ∧ v2 ≠ v0 ∧
      v0 ∈ DeepSites D ∧ v1 ∈ DeepSites D ∧ v2 ∈ DeepSites D ∧
      f.val = {v0, v1, v2} ∧
      P.tauOf v0 ≤ P.tauOf v1 ∧ P.tauOf v1 ≤ P.tauOf v2 := by
  have hsub : f.val ⊆ DeepSites D := (mem_dddFaces_iff D f).mp hf
  obtain ⟨a, b, c, hab, hac, hbc, hval⟩ := Finset.card_eq_three.mp f.card
  have ha : a ∈ DeepSites D := hsub (by rw [hval]; simp)
  have hb : b ∈ DeepSites D := hsub (by rw [hval]; simp)
  have hc : c ∈ DeepSites D := hsub (by rw [hval]; simp)
  have hca' : c ≠ a := hac.symm
  by_cases h1 : P.tauOf a ≤ P.tauOf b
  · by_cases h2 : P.tauOf b ≤ P.tauOf c
    · exact ⟨a, b, c, hab, hbc, hca', ha, hb, hc, hval, h1, h2⟩
    · by_cases h3 : P.tauOf a ≤ P.tauOf c
      · exact ⟨a, c, b, hac, hbc.symm, hab.symm, ha, hc, hb,
          by rw [hval]; ext x; simp; tauto, h3, by omega⟩
      · exact ⟨c, a, b, hca', hab, hbc, hc, ha, hb,
          by rw [hval]; ext x; simp; tauto, by omega, h1⟩
  · by_cases h2 : P.tauOf a ≤ P.tauOf c
    · exact ⟨b, a, c, hab.symm, hac, hbc.symm, hb, ha, hc,
        by rw [hval]; ext x; simp; tauto, by omega, h2⟩
    · by_cases h3 : P.tauOf b ≤ P.tauOf c
      · exact ⟨b, c, a, hbc, hca', hab, hb, hc, ha,
          by rw [hval]; ext x; simp; tauto, h3, by omega⟩
      · exact ⟨c, b, a, hbc.symm, hab.symm, hac, hc, hb, ha,
          by rw [hval]; ext x; simp; tauto, by omega, by omega⟩

/-- Exact `DDS` face count from deep-subgraph Euler identity (`d = 1` or general `d ≥ 2`). -/
theorem deep_dds_count_euler {D : RadialStrictVoronoiCover 30 radius}
    (hEuler : deepCount D = 1 ∨
      (deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card) :
    ((ddsFaces D).card : Int) = 2 * (deepCount D : Int) - 2 - ((dddFaces D).card : Int) := by
  rcases hEuler with hd1 | he
  · have hdds0 : (ddsFaces D).card = 0 := by rw [ddsFaces_empty_of_deepCount_eq_one D hd1]; simp
    have hddd0 : (dddFaces D).card = 0 := by
      rw [DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces_empty_of_deepCount_le_two D (by omega)]; simp
    rw [hd1, hdds0, hddd0]; norm_num
  · have h2 := (deep_edge_face_double_count D).2 he
    omega

/-! ## Section 3: Pure Combinatorial Completeness Predicate (`K4TransitionComplete`) -/

/-- Exact pure combinatorial completeness predicate for a flow-duality slice
certificate `cert: K4SliceCert` relative to schema `S: K4AutomatonSchema`.
Depends ONLY on `(cert, S)`—zero dependence on `D`, `E`, `P`, or `O`—and states
that `cert.condB`, `cert.condC`, `cert.intCoreRows`, `cert.psiBlocks`,
`cert.fc6Certs`, and `cert.edges` contain every legal core row and single-step
transition of the canonical K4 boundary-corridor automaton. -/
structure K4TransitionComplete (cert : K4SliceCert) (S : K4AutomatonSchema) : Prop where
  /-- Generic `condB` completeness (`useIntCore = false`, `0 < fHi`). -/
  condB_complete :
    cert.useIntCore = false → 0 < cert.fHi →
    ∀ t0 t1 t2 : Nat,
      t0 ≤ t1 → t1 ≤ t2 → t2 < cert.Z.size →
      ⟨t0, t1, t2, S.dddSlot t0 t1 t2⟩ ∈ cert.condB.toList
  /-- Generic `condC` completeness (`useIntCore = false`). -/
  condC_complete :
    cert.useIntCore = false →
    ∀ tauIdx tVal bVal rVal : Nat,
      tauIdx < cert.pTau.size → tauIdx < cert.X.size →
      tauIdx < cert.Y.size → tauIdx < cert.Z.size →
      tVal ≤ cert.K + cert.a →
      (cert.d = 1 → bVal = 0 ∧ rVal = 0 ∧ 5 ≤ tVal) →
      (2 ≤ cert.d → 4 ≤ tVal + 2 * bVal + rVal ∧ bVal + rVal < cert.d) →
      ⟨tauIdx, tVal, bVal, rVal⟩ ∈ cert.condC.toList
  /-- Integer deep-core completeness (`useIntCore = true`), covering all
  non-excluded canonical core tuples and all admissible `mTau` roles. -/
  intCore_complete :
    cert.useIntCore = true →
    ∀ (ct : IntCoreTuple) (dddIdxs : List Nat) (specs : List K4DeepSpec),
      cert.fLo ≤ ct.dddFaces → ct.dddFaces ≤ cert.fHi →
      specs.length = cert.d →
      dddIdxs.length = ct.dddFaces →
      ct ∉ cert.exclCoreTuples →
      ∃ row ∈ cert.intCoreRows.toList,
        row.tuple = ct ∧
        row.fVal = ct.dddFaces ∧
        row.dddFaces.toList.Perm dddIdxs ∧
        row.deepSpecs.toList.Perm specs ∧
        (cert.mTau = true → ∀ tauIdx : Nat, ∀ isXb0 : Bool,
          (∃ ds ∈ specs, ds.tauIdx = tauIdx ∧ (if isXb0 then 2 else 1) ≤ ds.tVal) →
          S.mAlphaIdxOf tauIdx isXb0 ∈ row.admAlphas.toList)
  /-- `A1` (Layer 0 → Layer 1) outer-fan transition completeness. -/
  a1_complete :
    ∀ (pb : Bool) (sig : K4ShellSig) (tauIdx gbP gbN : Nat)
      (cutKinds : List K4CutKind) (pL pR : K4CutPair) (ai : Option Nat),
      tauIdx < cert.pTau.size →
      cutKinds.length = sig.fanBlocks →
      (cert.a = 0 → sig.isLp = false) →
      (let nc1 := (cutKinds.filter (· == .ear1)).length
       let nc2 := (cutKinds.filter (· == .quad2)).length
       nc1 ≤ cert.e1 → nc2 ≤ cert.e2 →
       (cert.mTau = true → nc1 = 1 → ai = some (S.mAlphaIdxOf tauIdx (sig.xb == 0))) →
       let (fIdxs, bIdxs, pIdxs) := S.a1Slots sig gbP gbN cutKinds pL pR
       { src := S.stateId ⟨.l0, pb, sig, tauIdx, gbP, pL⟩
         dst := S.stateId ⟨.l1, pb, sig, tauIdx, gbN, pR⟩
         kind := .a1
         faceIdxs := fIdxs.toArray
         bndIdxs := bIdxs.toArray
         padIdxs := pIdxs.toArray
         piAngleNum := -2 * S.pShellNum sig
         extraConst := a1ExtraConst cert sig.fanBlocks sig.leafCount nc1 nc2 ai
         cXb0 := false
         pbIn := false } ∈ cert.edges.toList)
  /-- `A2 (xb = 0)` (Layer 1 → Layer 2) transition completeness. -/
  a2_xb0_complete :
    ∀ (pb : Bool) (sig : K4ShellSig) (tauIdx gbN : Nat) (pR : K4CutPair),
      sig.xb = 0 → tauIdx < cert.pTau.size →
      { src := S.stateId ⟨.l1, pb, sig, tauIdx, gbN, pR⟩
        dst := S.stateId ⟨.l2, cert.useN3, sig, tauIdx, gbN, pR⟩
        kind := .a2Xb0
        faceIdxs := #[]
        bndIdxs := #[]
        padIdxs := #[]
        piAngleNum := 0
        extraConst := 0
        cXb0 := true
        pbIn := pb } ∈ cert.edges.toList
  /-- `A2 (xb = 1)` (Layer 1 → Layer 2) single-`DDS` transition completeness. -/
  a2_xb1_complete :
    ∀ (pb : Bool) (sig : K4ShellSig) (tL tR gbN : Nat) (pR : K4CutPair),
      sig.xb = 1 → tL < cert.Y.size → tR < cert.Y.size →
      { src := S.stateId ⟨.l1, pb, sig, tL, gbN, pR⟩
        dst := S.stateId ⟨.l2, false, sig, tR, gbN, pR⟩
        kind := .a2Xb1
        faceIdxs := #[S.ddsSlot sig 0 tL tR]
        bndIdxs := #[]
        padIdxs := #[]
        piAngleNum := 0
        extraConst := a2Xb1ExtraConst cert tL tR
        cXb0 := false
        pbIn := false } ∈ cert.edges.toList
  /-- `A2_psi (xb = 2)` (Layer 1 → Layer 2) multi-`DDS` transition & `Psi`-block completeness. -/
  a2_psi_complete :
    ∀ (pb : Bool) (sig : K4ShellSig) (tL tR gbN : Nat) (pR : K4CutPair),
      sig.xb = 2 → tL < cert.Y.size → tR < cert.Y.size →
      let blkIdx := S.psiBlkOf sig
      blkIdx < cert.psiBlocks.size ∧
        let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
        ({ src := S.stateId ⟨.l1, pb, sig, tL, gbN, pR⟩
           dst := S.stateId ⟨.l2, false, sig, tR, gbN, pR⟩
           kind := .a2Psi blkIdx tL tR
           faceIdxs := #[]
           bndIdxs := #[]
           padIdxs := #[]
           piAngleNum := 0
           extraConst := 0
           cXb0 := false
           pbIn := false } ∈ cert.edges.toList) ∧
        (∀ ta tb : Nat, ta < cert.Y.size → tb < cert.Y.size →
          (ta, tb, cert.faceBounds.getD (S.ddsSlot sig 1 ta tb) 0 -
            cert.Cs - cert.Y.getD ta 0 - cert.Y.getD tb 0) ∈ blk.firstEdges.toList ∧
          (ta, tb, cert.faceBounds.getD (S.ddsSlot sig 2 ta tb) 0 -
            cert.Cs - cert.Y.getD ta 0 - cert.Y.getD tb 0) ∈ blk.midEdges.toList ∧
          (ta, tb, cert.faceBounds.getD (S.ddsSlot sig 3 ta tb) 0 -
            cert.Cs - cert.Y.getD ta 0 - cert.Y.getD tb 0) ∈ blk.lastEdges.toList)
  /-- `A3` (Layer 2 → Layer 0) direct-`SSO` corridor transition completeness. -/
  a3_complete :
    ∀ (pb : Bool) (s1 s2 : K4ShellSig) (tauIdx : Nat) (pR : K4CutPair),
      tauIdx < cert.X.size →
      (cert.no00 = true →
        ¬(s1.isLp = false ∧ s2.isLp = false ∧ s1.xb = 0 ∧ s2.xb = 0 ∧ s1.g = 0 ∧ s2.g = 0)) →
      let (fDss, fSso) := S.a3Slots s1 s2 tauIdx
      { src := S.stateId ⟨.l2, pb, s1, tauIdx, s2.gbL cert.a, pR⟩
        dst := S.stateId ⟨.l0, pb, s2, tauIdx, s1.gbR cert.a, pR⟩
        kind := .a3
        faceIdxs := #[fDss, fSso]
        bndIdxs := #[]
        padIdxs := #[]
        piAngleNum := 0
        extraConst := a3ExtraConst cert tauIdx
        cXb0 := false
        pbIn := false } ∈ cert.edges.toList
  /-- `A3_ear` (Layer 2 → Layer 0) single-pocket corridor transition completeness. -/
  a3_ear_complete :
    cert.allowS1 = true →
    ∀ (pb : Bool) (s1 s2 tipSig : K4ShellSig) (tauIdx : Nat)
      (cutKinds : List K4CutKind) (pL pR : K4CutPair) (ai : Option Nat),
      tauIdx < cert.X.size →
      cutKinds.length = tipSig.fanBlocks →
      (cert.a = 0 → tipSig.isLp = false) →
      (let nc1 := (cutKinds.filter (· == .ear1)).length
       let nc2 := (cutKinds.filter (· == .quad2)).length
       nc1 ≤ cert.e1 → nc2 ≤ cert.e2 →
       (cert.mTau = true → nc1 = 1 → ai = some (S.mAlphaIdxOf tauIdx false)) →
       let (fIdxs, bIdxs, pIdxs) := S.a3EarSlots s1 s2 tauIdx tipSig cutKinds pL pR
       { src := S.stateId ⟨.l2, pb, s1, tauIdx, tipSig.gbL cert.a, pL⟩
         dst := S.stateId ⟨.l0, pb, s2, tauIdx, tipSig.gbR cert.a, pR⟩
         kind := .a3Ear
         faceIdxs := fIdxs.toArray
         bndIdxs := bIdxs.toArray
         padIdxs := pIdxs.toArray
         piAngleNum := -2 * S.pTipNum tipSig
         extraConst := a3EarExtraConst cert tauIdx tipSig.fanBlocks tipSig.leafCount nc1 nc2 ai
         cXb0 := false
         pbIn := false } ∈ cert.edges.toList)
  /-- `A3_ear2` (Layer 2 → Layer 0) double-pocket completeness (both unfactored
  and factored-`C6` Bellman-layer modes). -/
  a3_ear2_complete :
    cert.maxC2 = true →
    ∀ (pb : Bool) (s1 s2 : K4ShellSig) (tauIdx : Nat) (orient : K4Ear2Orient)
      (gT gM : Nat) (cutKinds : List K4CutKind) (cutBits : List Bool)
      (pL pR : K4CutPair),
      1 ≤ gT → tauIdx < cert.X.size →
      cutKinds.length = gT + gM →
      cutBits.length = gT + gM →
      (let nc1 := (cutKinds.filter (· == .ear1)).length
       let nc2 := (cutKinds.filter (· == .quad2)).length
       nc1 ≤ cert.e1 → nc2 ≤ cert.e2 →
       let (fIdxs, bIdxs) := S.a3Ear2Slots s1 s2 tauIdx orient gT gM cutKinds pL pR
       match S.fc6IdxOf s1 s2 orient gT gM pL pR with
       | none =>
           { src := S.stateId ⟨.l2, pb, s1, tauIdx, orient.ga1 gT gM, pL⟩
             dst := S.stateId ⟨.l0, pb, s2, tauIdx, orient.gb2 gT gM, pR⟩
             kind := .a3Ear2 none
             faceIdxs := fIdxs.toArray
             bndIdxs := bIdxs.toArray
             padIdxs := #[]
             piAngleNum := -2 * S.pEar2Num orient gT gM
             extraConst := a3Ear2UnfactoredExtraConst cert tauIdx gT gM nc1 nc2
             cXb0 := false
             pbIn := false } ∈ cert.edges.toList
       | some fc6Idx =>
           fc6Idx < cert.fc6Certs.size ∧
             let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
             ({ src := S.stateId ⟨.l2, pb, s1, tauIdx, orient.ga1 gT gM, pL⟩
                dst := S.stateId ⟨.l0, pb, s2, tauIdx, orient.gb2 gT gM, pR⟩
                kind := .a3Ear2 (some fc6Idx)
                faceIdxs := fIdxs.toArray
                bndIdxs := #[]
                padIdxs := #[]
                piAngleNum := -2 * S.pEar2Num orient gT gM
                extraConst := a3Ear2FactoredExtraConst cert tauIdx gT gM
                cXb0 := false
                pbIn := false } ∈ cert.edges.toList) ∧
             ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty) ∧
             fc.stepLayers.size = gT + gM - 1 ∧
             (let c1At (t : Nat) : Nat := ((cutKinds.take (t + 1)).filter (· == .ear1)).length
              let c2At (t : Nat) : Nat := ((cutKinds.take (t + 1)).filter (· == .quad2)).length
              let bitAt (t : Nat) : Bool :=
                if t < cutBits.length then cutBits.getD t false else pR.2
              let stateAt (t : Nat) : Nat :=
                fc6StateIdx cert.e1 cert.e2 (bitAt t) (bitAt (t + 1)) (c1At t) (c2At t)
              let weightAt (t : Nat) : Int :=
                cert.bndBounds.getD (bIdxs.getD t 0) 0 - (cutKinds.getD t .ord).mPen cert
              (stateAt 0, weightAt 0) ∈ fc.initWeights.toList ∧
              fc.halfNeg < weightAt 0 ∧
              ∀ (t : Nat), t < gT + gM - 1 →
                (stateAt t, stateAt (t + 1), weightAt (t + 1)) ∈
                  (fc.stepLayers.getD t #[]).toList ∧
                fc.halfNeg < weightAt (t + 1)))

/-! ## Section 4: Geometric Corridor Decomposition, Guards & Oracle Alignment -/

/-- Pocket, single-ear, fan-threshold, and double-pocket price guards matching a
`K4SliceCert` on raw `D` (discharged unconditionally from `DomainBox` membership
via `K4ForwardRealization.matchesK4Family_of_domainBox`). -/
structure K4PocketAndFanGuards (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) : Prop where
  sMin_le : cert.sMin ≤ singlePocketCount D
  exactS_eq : cert.exactS = true → singlePocketCount D = 1
  allowS1_false : cert.allowS1 = false → singlePocketCount D = 0
  gThr_witness : 0 < cert.gThrPrice → ∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s
  c2_price_guard : cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2

/-- Unconditional constructor of `K4PocketAndFanGuards` from a checked `DomainBox`. -/
theorem k4PocketAndFanGuards_of_domainBox (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert} {box : DomainBox}
    (hchk : checkK4Slice cert = true)
    (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (hC2Price : cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2) :
    K4PocketAndFanGuards D cert := by
  have hm := matchesK4Family_of_domainBox D hT hchk hBox hMem
  exact
    { sMin_le := hm.2.2.2.2.1
      exactS_eq := hm.2.2.2.2.2.1
      allowS1_false := hm.2.2.2.2.2.2.1
      gThr_witness := hm.2.2.2.2.2.2.2.1
      c2_price_guard := hC2Price }

/-- Pocket, single-ear, fan-threshold, and double-pocket price guards indexed at
exact surviving pocket counts `(sCount, c2Count)` (additive contract, zero `Nat.sub`). -/
structure K4PocketGuardsAt (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (sCount c2Count : ℕ) : Prop where
  sMin_le : cert.sMin ≤ sCount
  exactS_eq : cert.exactS = true → sCount = 1
  allowS1_false : cert.allowS1 = false → sCount = 0
  c2_zero : cert.maxC2 = false → c2Count = 0
  c2_le_one : cert.maxC2 = true → c2Count ≤ 1
  gThr_witness : 0 < cert.gThrPrice →
    (∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∨
    (cert.a = 0 ∧ ∃ s ∈ ShellSites D,
      (neighbors D.center s ∩ D.interiorSites).card + 1 + cert.gThrPrice ≤ siteDegree D s)
  c2_price_guard : cert.maxC2 = true → c2Count = 0 → 0 ≤ cert.M2

theorem K4PocketGuardsAt.castCounts {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {s1 c1 s2 c2 : ℕ}
    (h : K4PocketGuardsAt D cert s1 c1) (hs : s2 = s1) (hc : c2 = c1) :
    K4PocketGuardsAt D cert s2 c2 := by
  subst hs hc; exact h

theorem K4PocketAndFanGuards.toAt {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hGuards : K4PocketAndFanGuards D cert)
    (hMatch : MatchesK4Family D cert) (ha0 : cert.a = 0) :
    K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D) where
  sMin_le := hGuards.sMin_le
  exactS_eq := hGuards.exactS_eq
  allowS1_false := hGuards.allowS1_false
  c2_zero := fun h => hMatch.c2_zero h ha0
  c2_le_one := hMatch.c2_le_one
  gThr_witness := fun hg => Or.inl (hGuards.gThr_witness hg)
  c2_price_guard := hGuards.c2_price_guard

/-- One corridor step between consecutive core-ring shell sites `(core j, core (next j))`. -/
inductive K4CorridorStep (D : RadialStrictVoronoiCover 30 radius) (B0 : ℕ) where
  | directSSO (fSso : D.Face)
  | singlePocket
      (tip : Fin D.m) (tipSig : K4ShellSig)
      (fSss fSsoL fSsoR : D.Face)
      (tipFanFaces : List D.Face)
      (tipFanBnds : List (Fin B0))
      (tipFanPads : List (Fin B0))
  | doublePocket
      (orient : K4Ear2Orient) (sT sM : Fin D.m) (gT gM : Nat) (hgT : 1 ≤ gT)
      (fSss1 fSss2 fSso1 fSso2 fSso3 : D.Face)
      (pairFanFaces : List D.Face)
      (pairFanBnds : List (Fin B0))

def K4CorridorStep.isDirectSSO {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → Bool
  | .directSSO _ => true
  | _ => false

def K4CorridorStep.isSinglePocket {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → Bool
  | .singlePocket .. => true
  | _ => false

def K4CorridorStep.isDoublePocket {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → Bool
  | .doublePocket .. => true
  | _ => false

def K4CorridorStep.shellSites {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → List (Fin D.m)
  | .directSSO _ => []
  | .singlePocket tip .. => [tip]
  | .doublePocket _ sT sM .. => [sT, sM]

def K4CorridorStep.nonDssFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → List D.Face
  | .directSSO fSso => [fSso]
  | .singlePocket _ _ fSss fSsoL fSsoR fanF _ _ => [fSss, fSsoL, fSsoR] ++ fanF
  | .doublePocket _ _ _ _ _ _ f1 f2 s1 s2 s3 fanF _ => [f1, f2, s1, s2, s3] ++ fanF

def K4CorridorStep.fanBnds {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → List (Fin B0)
  | .directSSO _ => []
  | .singlePocket _ _ _ _ _ _ fanB _ => fanB
  | .doublePocket _ _ _ _ _ _ _ _ _ _ _ _ fanB => fanB

def K4CorridorStep.fanPads {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ} :
    K4CorridorStep D B0 → List (Fin B0)
  | .directSSO _ => []
  | .singlePocket _ _ _ _ _ _ _ fanP => fanP
  | .doublePocket .. => []

def K4CorridorStep.gbFromPrev {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (a : Nat) (nextCoreSig : K4ShellSig) : K4CorridorStep D B0 → Nat
  | .directSSO _ => nextCoreSig.gbL a
  | .singlePocket _ tipSig .. => tipSig.gbL a
  | .doublePocket orient _ _ gT gM .. => orient.ga1 gT gM

def K4CorridorStep.gbToNext {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (a : Nat) (prevCoreSig : K4ShellSig) : K4CorridorStep D B0 → Nat
  | .directSSO _ => prevCoreSig.gbR a
  | .singlePocket _ tipSig .. => tipSig.gbR a
  | .doublePocket orient _ _ gT gM .. => orient.gb2 gT gM

def K4CorridorStep.triggersG {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (gThr : Nat) : K4CorridorStep D B0 → Bool
  | .directSSO _ => false
  | .singlePocket _ tipSig .. => decide (0 < gThr ∧ gThr ≤ tipSig.fanBlocks)
  | .doublePocket _ _ _ gT gM .. => decide (0 < gThr ∧ (gThr ≤ gT ∨ gThr ≤ gM))

/-- Pure geometric cyclic boundary-corridor decomposition of `(D, E)` around
`DeepSites D` (zero mention of `cert.edges`, potentials `Pi`, `Psi`, `fc6`, or
price tables `P`/`O`). -/
structure K4CorridorDecomp (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0) where
  R : ℕ
  hR_pos : 0 < R
  core : Fin R → Fin D.m
  core_surv : ∀ j : Fin R, core j ∈ E.survivingShell
  core_sig : Fin R → K4ShellSig
  deepLeft : Fin R → Fin D.m
  deepRight : Fin R → Fin D.m
  deepLeft_mem : ∀ j : Fin R, deepLeft j ∈ DeepSites D
  deepRight_mem : ∀ j : Fin R, deepRight j ∈ DeepSites D
  deep_chained : ∀ j : Fin R, deepRight j = deepLeft (finRotate R j)
  ddsChain : Fin R → List D.Face
  ddsVerts : Fin R → List (Fin D.m)
  ddsVerts_len : ∀ j : Fin R, (ddsVerts j).length = (ddsChain j).length + 1
  ddsVerts_mem : ∀ j : Fin R, ∀ v ∈ ddsVerts j, v ∈ DeepSites D
  ddsVerts_head : ∀ j : Fin R, (ddsVerts j).head? = some (deepLeft j)
  ddsVerts_last : ∀ j : Fin R, (ddsVerts j).getLast? = some (deepRight j)
  ddsChain_face_verts : ∀ (j : Fin R) (r : Nat) (hr : r < (ddsChain j).length),
    ((ddsChain j)[r]'hr).val =
      {core j,
       (ddsVerts j)[r]'(by rw [ddsVerts_len j]; omega),
       (ddsVerts j)[r + 1]'(by rw [ddsVerts_len j]; omega)}
  core_xb_eq : ∀ j : Fin R, (core_sig j).xb = min (ddsChain j).length 2
  dds_perm : ((List.finRange R).flatMap ddsChain).Perm (ddsFaces D).toList
  dssFace : Fin R → D.Face
  dssFace_verts : ∀ j : Fin R, (dssFace j).val = {deepRight j, core j, core (finRotate R j)}
  dss_perm : ((List.finRange R).map dssFace).Perm (dssFaces D).toList
  coreFanFaces : Fin R → List D.Face
  coreFanBnds : Fin R → List (Fin cert.B0)
  coreFanPads : Fin R → List (Fin cert.B0)
  coreFanBnds_len : ∀ j : Fin R, (coreFanBnds j).length = (core_sig j).fanBlocks
  coreFanPads_len : ∀ j : Fin R, (coreFanPads j).length = (core_sig j).leafCount
  step : Fin R → K4CorridorStep D cert.B0
  step_len_ok : ∀ j : Fin R, match step j with
    | .directSSO _ => True
    | .singlePocket _ tipSig _ _ _ _ fanB fanP =>
        fanB.length = tipSig.fanBlocks ∧ fanP.length = tipSig.leafCount ∧
        (cert.a = 0 → tipSig.isLp = false)
    | .doublePocket _ _ _ gT gM _ _ _ _ _ _ _ fanB =>
        fanB.length = gT + gM
  core_lp_guard : cert.a = 0 → ∀ j : Fin R, (core_sig j).isLp = false
  ddd_surv : dddFaces D ⊆ E.survivingFaces
  shell_perm :
    ((List.finRange R).flatMap fun j => core j :: (step j).shellSites).Perm
      E.survivingShell.toList
  sCount : ℕ
  c2Count : ℕ
  singlePocket_count_eq :
    ((List.finRange R).filter fun j => (step j).isSinglePocket).length = sCount
  doublePocket_count_eq :
    ((List.finRange R).filter fun j => (step j).isDoublePocket).length = c2Count
  faces_perm :
    ((List.finRange R).flatMap fun j =>
      coreFanFaces j ++ ddsChain j ++ (dssFace j :: (step j).nonDssFaces)).Perm
      (E.survivingFaces \ dddFaces D).toList
  bnds_start : Fin cert.B0
  bnds_cyclic :
    ((List.finRange R).flatMap fun j => coreFanBnds j ++ (step j).fanBnds) =
      (List.finRange cert.B0).map fun t => (finRotate cert.B0)^[t.val] bnds_start
  pads_perm :
    ((List.finRange R).flatMap fun j => coreFanPads j ++ (step j).fanPads).Perm
      (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).toList
  ear1_blocks_count :
    (Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true).card = cert.e1
  quad2_blocks_count :
    (Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true).card = cert.e2
  leaf_blocks_count :
    (Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true).card = cert.a
  deep_euler :
    cert.d = 1 ∨
    ((deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card ∧
     ∀ v ∈ DeepSites D, 1 ≤ deepDegree D v)
  no00_guard :
    cert.no00 = true → ∀ j : Fin R, (step j).isDirectSSO = true →
      ¬((core_sig j).isLp = false ∧ (core_sig (finRotate R j)).isLp = false ∧
        (core_sig j).xb = 0 ∧ (core_sig (finRotate R j)).xb = 0 ∧
        (core_sig j).g = 0 ∧ (core_sig (finRotate R j)).g = 0)
  gThr_surv :
    0 < cert.gThrPrice →
    ∃ j : Fin R, cert.gThrPrice ≤ (core_sig j).fanBlocks ∨
      (step j).triggersG cert.gThrPrice = true

/-- Boundary cut-pair `(bPrev, bCur)` immediately before position `pos: Fin B0`. -/
def cutPairAt {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (pos : Fin B0) : K4CutPair :=
  (E.cutBit ((finRotate B0).symm pos), E.cutBit pos)

/-- Prefix boundary-block offset of `core j` inside `CD.bnds_cyclic`. -/
def K4CorridorDecomp.coreBndOffset {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Nat :=
  (((List.finRange CD.R).take j.val).map fun j' =>
    (CD.coreFanBnds j').length + ((CD.step j').fanBnds).length).sum

def K4CorridorDecomp.coreStartPos {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Fin cert.B0 :=
  (finRotate cert.B0)^[CD.coreBndOffset j] CD.bnds_start

def K4CorridorDecomp.stepStartPos {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Fin cert.B0 :=
  (finRotate cert.B0)^[CD.coreBndOffset j + (CD.coreFanBnds j).length] CD.bnds_start

def K4CorridorDecomp.gbPrev {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Nat :=
  (CD.step ((finRotate CD.R).symm j)).gbToNext cert.a (CD.core_sig ((finRotate CD.R).symm j))

def K4CorridorDecomp.gbNext {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Nat :=
  (CD.step j).gbFromPrev cert.a (CD.core_sig (finRotate CD.R j))

/-- Deep-core oracle alignment linking `O.faceIdxOf` on `dddFaces D` to `S.dddSlot`
and supplying the canonical integer deep-core tuple when `cert.useIntCore = true`. -/
structure K4CoreOracleAlignment (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema) where
  ddd_slot_eq : ∀ f ∈ dddFaces D, ∀ v0 v1 v2 : Fin D.m,
    v0 ≠ v1 → v1 ≠ v2 → v2 ≠ v0 → f.val = {v0, v1, v2} →
    P.tauOf v0 ≤ P.tauOf v1 → P.tauOf v1 ≤ P.tauOf v2 →
    O.faceIdxOf f = S.dddSlot (P.tauOf v0) (P.tauOf v1) (P.tauOf v2)
  coreTupleOpt : Option IntCoreTuple
  coreTuple_spec : cert.useIntCore = true →
    ∃ ct : IntCoreTuple, coreTupleOpt = some ct ∧ ct.dddFaces = (dddFaces D).card

/-- Full oracle-to-schema slot alignment between `(P, O)` and `(S, CD)`:
connects rational shell angle prices `P.pShell` and oracle slot indices
`(O.faceIdxOf, O.bndIdxOf, O.padIdxOf)` to `S`'s canonical schema slots. -/
structure K4OracleSlotAlignment (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E) where
  coreAlign : K4CoreOracleAlignment D cert E P O S
  padBlocks_eq :
    O.padBlocks = Finset.univ.filter fun i : Fin cert.B0 => isLeafBlock (E.blocks i) = true
  pShell_core_eq : ∀ j : Fin CD.R,
    P.pShell (CD.core j) = (S.pShellNum (CD.core_sig j) : ℝ) / (cert.den : ℝ)
  pShell_step_eq : ∀ j : Fin CD.R, match CD.step j with
    | .directSSO _ => True
    | .singlePocket tip tipSig .. =>
        P.pShell tip = (S.pTipNum tipSig : ℝ) / (cert.den : ℝ)
    | .doublePocket orient sT sM gT gM .. =>
        P.pShell sT + P.pShell sM = (S.pEar2Num orient gT gM : ℝ) / (cert.den : ℝ)
  a1_slots_eq : ∀ j : Fin CD.R,
    let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
    let pL := cutPairAt E (CD.coreStartPos j)
    let pR := cutPairAt E (CD.stepStartPos j)
    let (fIdxs, bIdxs, pIdxs) := S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR
    (CD.coreFanFaces j).map O.faceIdxOf = fIdxs ∧
    (CD.coreFanBnds j).map O.bndIdxOf = bIdxs ∧
    (CD.coreFanPads j).map O.padIdxOf = pIdxs
  dds_slots_eq : ∀ (j : Fin CD.R) (r : Nat) (hr : r < (CD.ddsChain j).length),
    let stage : Nat :=
      if (CD.ddsChain j).length = 1 then 0
      else if r = 0 then 1
      else if r + 1 = (CD.ddsChain j).length then 3
      else 2
    let ta := P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))
    let tb := P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))
    O.faceIdxOf ((CD.ddsChain j)[r]'hr) = S.ddsSlot (CD.core_sig j) stage ta tb
  step_slots_eq : ∀ j : Fin CD.R,
    let s1 := CD.core_sig j
    let s2 := CD.core_sig (finRotate CD.R j)
    let tau := P.tauOf (CD.deepRight j)
    let pL := cutPairAt E (CD.stepStartPos j)
    let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
    match CD.step j with
    | .directSSO fSso =>
        let (fDss, fSsoS) := S.a3Slots s1 s2 tau
        O.faceIdxOf (CD.dssFace j) = fDss ∧ O.faceIdxOf fSso = fSsoS
    | .singlePocket _ tipSig fSss fSsoL fSsoR fanF fanB fanP =>
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let (fIdxs, bIdxs, pIdxs) := S.a3EarSlots s1 s2 tau tipSig ck pL pR
        ((CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map O.faceIdxOf) = fIdxs ∧
        fanB.map O.bndIdxOf = bIdxs ∧
        fanP.map O.padIdxOf = pIdxs
    | .doublePocket orient _ _ gT gM _ f1 f2 s1f s2f s3f fanF fanB =>
        let ck := fanB.map fun i => blockCutKind (E.blocks i)
        let (fIdxs, bIdxs) := S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR
        ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map O.faceIdxOf) = fIdxs ∧
        fanB.map O.bndIdxOf = bIdxs

/-! ## Section 5: Deep-Core Binding & Unconditional Cyclic `DSS`-Run `(n_2, n_3)` Slack -/

/-- Extract the exact `K4DeepCoreBinding D cert E P O` unconditionally from
`D`, `E`, `P`, `O`, `hComplete`, and `hCoreAlign` (handling generic `condB`/`condC`,
`d = 1`, integer deep-core rows, and per-role `mTau` with optional anchor). -/
noncomputable def k4DeepCoreBinding_of_excised
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (hDddSurv : dddFaces D ⊆ E.survivingFaces)
    (hCoreAlign : K4CoreOracleAlignment D cert E P O S)
    (mTauAnchor : Option (Fin D.m × Bool))
    (hAnchor : cert.mTau = true →
      ∃ v isXb0, mTauAnchor = some (v, isXb0) ∧ v ∈ DeepSites D ∧
        (if isXb0 then 2 else 1) ≤ deepDssCount D v)
    (hNotExcl : ∀ ct, hCoreAlign.coreTupleOpt = some ct → ct ∉ cert.exclCoreTuples) :
    K4DeepCoreBinding D cert E P O := by
  have hG := checkK4Slice_full_guards hchk
  by_cases hIC : cert.useIntCore = true
  · -- Integer deep-core mode (`useIntCore = true`)
    have hctSpec := hCoreAlign.coreTuple_spec hIC
    let ct : IntCoreTuple := hctSpec.choose
    have hctEq : hCoreAlign.coreTupleOpt = some ct := hctSpec.choose_spec.1
    have hctF : ct.dddFaces = (dddFaces D).card := hctSpec.choose_spec.2
    have hctNotEx : ct ∉ cert.exclCoreTuples := hNotExcl ct hctEq
    let dddIdxs : List Nat := (dddFaces D).toList.map O.faceIdxOf
    let specs : List K4DeepSpec :=
      (DeepSites D).toList.map fun v => ⟨P.tauOf v, deepDssCount D v, deepBranchCount D v⟩
    have hspecsLen : specs.length = cert.d := by
      simp [specs, Finset.length_toList, DeepSites_card, hMatch.d_eq]
    have hdddLen : dddIdxs.length = ct.dddFaces := by
      simp [dddIdxs, Finset.length_toList, hctF]
    have hrowEx := hComplete.intCore_complete hIC ct dddIdxs specs
      (hctF ▸ hMatch.f_ge) (hctF ▸ hMatch.f_le) hspecsLen hdddLen hctNotEx
    let row : K4IntCoreRow := hrowEx.choose
    have hrowSp := hrowEx.choose_spec
    let aiOpt : Option Nat :=
      if cert.mTau then
        mTauAnchor.map fun p => S.mAlphaIdxOf (P.tauOf p.1) p.2
      else none
    refine K4DeepCoreBinding.intCore hIC hDddSurv ct row aiOpt (hrowSp.2.2.1.trans hctF)
      (fun _ => hrowSp.1) ?_ hrowSp.2.2.2.1 hrowSp.2.2.2.2.1
    intro hmTau
    obtain ⟨v, isXb0, hAnchEq, hvDeep, hvT⟩ := hAnchor hmTau
    refine ⟨S.mAlphaIdxOf (P.tauOf v) isXb0, by simp [aiOpt, hmTau, hAnchEq], ?_⟩
    apply hrowSp.2.2.2.2.2 hmTau (P.tauOf v) isXb0
    refine ⟨⟨P.tauOf v, deepDssCount D v, deepBranchCount D v⟩, ?_, rfl, hvT⟩
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hvDeep, rfl⟩
  · -- Generic `condB` / `condC` mode (`useIntCore = false`, including `d = 1`)
    have hNoIC : cert.useIntCore = false := Bool.eq_false_iff.mpr hIC
    let bRowOf : D.Face → K4CondB := fun f =>
      if hf : f ∈ dddFaces D then
        let h3 := dddFace_sorted_tau_triple P hf
        let v0 := h3.choose
        let v1 := h3.choose_spec.choose
        let v2 := h3.choose_spec.choose_spec.choose
        ⟨P.tauOf v0, P.tauOf v1, P.tauOf v2, O.faceIdxOf f⟩
      else ⟨0, 0, 0, 0⟩
    let cRowOf : Fin D.m → K4CondC := fun v =>
      ⟨P.tauOf v, deepDssCount D v, deepBranchCount D v, deepDddCount D v⟩
    refine K4DeepCoreBinding.condBC hNoIC hDddSurv bRowOf ?_ ?_ ?_ cRowOf ?_ ?_
    · intro f hf
      have hfHiPos : 0 < cert.fHi := by
        have hpos : 0 < (dddFaces D).card := Finset.card_pos.mpr ⟨f, hf⟩
        have := hMatch.f_le; omega
      have h3 := dddFace_sorted_tau_triple P hf
      set v0 := h3.choose
      set v1 := h3.choose_spec.choose
      set v2 := h3.choose_spec.choose_spec.choose
      have hsp := h3.choose_spec.choose_spec.choose_spec
      have hfaceEq : O.faceIdxOf f = S.dddSlot (P.tauOf v0) (P.tauOf v1) (P.tauOf v2) :=
        hCoreAlign.ddd_slot_eq f hf v0 v1 v2 hsp.1 hsp.2.1 hsp.2.2.1
          hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2
      have hlt2 : P.tauOf v2 < cert.Z.size := (P.tau_lt v2 hsp.2.2.2.2.2.1).2.2.2
      have hmem := hComplete.condB_complete hNoIC hfHiPos (P.tauOf v0) (P.tauOf v1) (P.tauOf v2)
        hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2 hlt2
      have hbeq : bRowOf f = ⟨P.tauOf v0, P.tauOf v1, P.tauOf v2, O.faceIdxOf f⟩ := by
        simp only [bRowOf, hf, ↓reduceDIte]; rfl
      rw [hbeq, hfaceEq]
      exact hmem
    · intro f hf
      simp only [bRowOf, hf, ↓reduceDIte]
    · intro f hf
      have h3 := dddFace_sorted_tau_triple P hf
      set v0 := h3.choose
      set v1 := h3.choose_spec.choose
      set v2 := h3.choose_spec.choose_spec.choose
      have hsp := h3.choose_spec.choose_spec.choose_spec
      refine ⟨v0, v1, v2, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.2.2.1, ?_, ?_, ?_⟩ <;>
        (simp only [bRowOf, hf, ↓reduceDIte]; rfl)
    · intro v hv
      have hlt := P.tau_lt v hv
      have htLe : deepDssCount D v ≤ cert.K + cert.a := by
        rw [← hMatch.K_eq]
        have hpart := (deep_dss_run_n2_n3_on_cover D hv).2.2.1
        have hdegSplit := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deep_site_degree_split D hv).2
        have hdeepDeg := (deep_dss_run_n2_n3_on_cover D hv).2.1
        have hshLe : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellNeighborDegree D v ≤ shellCount D := by
          unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.shellNeighborDegree
          rw [← ShellSites_card]
          exact Finset.card_le_card Finset.inter_subset_right
        omega
      refine hComplete.condC_complete hNoIC (P.tauOf v) (deepDssCount D v)
        (deepBranchCount D v) (deepDddCount D v) hlt.1 hlt.2.1 hlt.2.2.1 hlt.2.2.2 htLe ?_ ?_
      · intro hd1
        have hdd1 : deepCount D = 1 := hMatch.d_eq.trans hd1
        have hdds0 : deepDdsCount D v = 0 := by
          unfold deepDdsCount; rw [ddsFaces_empty_of_deepCount_eq_one D hdd1]; simp
        have hb0 : deepBranchCount D v = 0 := by unfold deepBranchCount; rw [hdds0]
        have hr0 : deepDddCount D v = 0 := by
          unfold deepDddCount
          rw [DiskCovering.N30.Lower.Residual.FlowDuality.Realization.dddFaces_empty_of_deepCount_le_two D (by omega)]; simp
        have hdeg5 := (one_deep_degree_bounds D hT hdd1 hv).1
        have hpart := (deep_dss_run_n2_n3_on_cover D hv).2.2.1
        exact ⟨hb0, hr0, by omega⟩
      · intro _
        have hpart := (deep_dss_run_n2_n3_on_cover D hv).2.2.1
        have hdeg4 : 4 ≤ siteDegree D v := interior_degree_ge_four D (DeepSites_subset_interior D hv)
        have hbr := (deep_dss_run_n2_n3_on_cover D hv).2.1
        have hddLt := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.deepDegree_lt_deepCount D hv
        rw [hMatch.d_eq] at hddLt
        exact ⟨by omega, by omega⟩
    · intro v _
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem k4DeepCoreBinding_of_excised_coreTuple
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (hDddSurv : dddFaces D ⊆ E.survivingFaces)
    (hCoreAlign : K4CoreOracleAlignment D cert E P O S)
    (mTauAnchor : Option (Fin D.m × Bool))
    (hAnchor : cert.mTau = true →
      ∃ v isXb0, mTauAnchor = some (v, isXb0) ∧ v ∈ DeepSites D ∧
        (if isXb0 then 2 else 1) ≤ deepDssCount D v)
    (hNotExcl : ∀ ct, hCoreAlign.coreTupleOpt = some ct → ct ∉ cert.exclCoreTuples) :
    (k4DeepCoreBinding_of_excised D hT hchk hMatch E P O S hComplete hDddSurv
      hCoreAlign mTauAnchor hAnchor hNotExcl).coreTuple =
    if cert.useIntCore then hCoreAlign.coreTupleOpt else none := by
  unfold k4DeepCoreBinding_of_excised
  by_cases hIC : cert.useIntCore = true
  · simp only [hIC, ↓reduceDIte, ↓reduceIte, K4DeepCoreBinding.coreTuple]
    exact (hCoreAlign.coreTuple_spec hIC).choose_spec.1.symm
  · simp [hIC, K4DeepCoreBinding.coreTuple]

/-! #### Unconditional Cyclic `DSS`-Run `(n_2, n_3)` Slack Along `Fin CD.R` -/

private theorem dss_unique_deep_vertex {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) (v : Fin D.m)
    (hv : v ∈ DeepSites D) :
    v ∈ (CD.dssFace j).val ↔ CD.deepRight j = v := by
  rw [CD.dssFace_verts j]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h1 : v ≠ CD.core j := by
    intro h; subst h
    have hs : CD.core j ∈ ShellSites D := (Finset.mem_sdiff.mp (CD.core_surv j)).1
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs hv
  have h2 : v ≠ CD.core (finRotate CD.R j) := by
    intro h; subst h
    have hs : CD.core (finRotate CD.R j) ∈ ShellSites D :=
      (Finset.mem_sdiff.mp (CD.core_surv (finRotate CD.R j))).1
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs hv
  constructor
  · rintro (rfl | h | h)
    · rfl
    · exact (h1 h).elim
    · exact (h2 h).elim
  · rintro rfl; exact Or.inl rfl

theorem deepDssCount_eq_filter_card {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) {v : Fin D.m} (hv : v ∈ DeepSites D) :
    deepDssCount D v = (Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v).card := by
  have hperm := CD.dss_perm
  have hnodup : ((List.finRange CD.R).map CD.dssFace).Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hinj : Function.Injective CD.dssFace := by
    intro a b hab
    have hnodup_fr : (List.finRange CD.R).Nodup := List.nodup_finRange CD.R
    by_contra hne
    have hidx := List.nodup_map_iff_inj_on hnodup_fr |>.mp hnodup
    exact hne (hidx a (List.mem_finRange a) b (List.mem_finRange b) hab)
  have himg : (Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v).image CD.dssFace =
      incidentFaces D v ∩ dssFaces D := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, incidentFaces, actualDelaunayFaces]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(dss_unique_deep_vertex CD j v hv).mpr hj, ?_⟩
      exact Finset.mem_toList.mp (hperm.subset (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    · rintro ⟨hvf, hfdss⟩
      have hmem : f ∈ (List.finRange CD.R).map CD.dssFace :=
        hperm.symm.subset (Finset.mem_toList.mpr hfdss)
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      exact ⟨j, (dss_unique_deep_vertex CD j v hv).mp hvf, rfl⟩
  unfold deepDssCount
  rw [← himg, Finset.card_image_of_injective _ hinj]

private theorem deepBranchCount_eq_zero_imp_dss_zero {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {v : Fin D.m} (hv : v ∈ DeepSites D)
    (hdeg : 1 ≤ deepDegree D v) (hb0 : deepBranchCount D v = 0) :
    deepDssCount D v = 0 := by
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (mem_interiorSites_iff D v).mp hv_int
  let k := siteDegree D v
  have hk4 : 4 ≤ k := interior_degree_ge_four D hv_int
  obtain ⟨u, F, hcyc⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle (k := k)
      D.normalizedCover hv_nb rfl
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
    intro i j hij
    have hu_eq : u i = u j := Subtype.ext hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, hu_eq]
    exact F.injective hF
  have hu_image : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
  have hverts (i : Fin k) : (F i).val.val = {v, (u i).val, (u (finRotate k i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hv_nb (u i)).complete_faces, (hcyc i).1]
  have hdds0 : deepDdsCount D v = 0 := by
    have := (deep_dss_run_n2_n3_on_cover D hv).1; omega
  -- If `u i ∈ DeepSites D`, then `u (finRotate k i) ∈ DeepSites D`, else `F i ∈ ddsFaces D`
  have hstep : ∀ i : Fin k, (u i).val ∈ DeepSites D → (u (finRotate k i)).val ∈ DeepSites D := by
    intro i hi
    by_contra hni
    have hfdds : (F i).val ∈ incidentFaces D v ∩ ddsFaces D := by
      simp only [Finset.mem_inter, incidentFaces, actualDelaunayFaces, ddsFaces,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(F i).property, ?_⟩
      have hne1 : v ≠ (u i).val := (u i).property.1
      have hne2 : v ≠ (u (finRotate k i)).val := (u (finRotate k i)).property.1
      have hne3 : (u i).val ≠ (u (finRotate k i)).val := by
        intro h; have := hu_inj h
        have hval := congrArg Fin.val this
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hval
        have := i.isLt
        by_cases h1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hval; omega
        · rw [show i.val + 1 = k by omega, Nat.mod_self] at hval; omega
      have hset : (F i).val.val ∩ DeepSites D = {v, (u i).val} := by
        rw [hverts i]
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hni hz).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv⟩
          · exact ⟨Or.inr (Or.inl rfl), hi⟩
      rw [hset, Finset.card_pair hne1]
    have hpos : 0 < deepDdsCount D v := Finset.card_pos.mpr ⟨(F i).val, hfdds⟩
    omega
  -- By `1 ≤ deepDegree D v`, some `i0` has `u i0 ∈ DeepSites D`; hence ALL `u j ∈ DeepSites D`
  have hex : ∃ i0 : Fin k, (u i0).val ∈ DeepSites D := by
    have hne : (neighbors D.center v ∩ DeepSites D).Nonempty := Finset.card_pos.mp hdeg
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hwn, hwd⟩ := Finset.mem_inter.mp hw
    rw [← hu_image] at hwn
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hwn
    exact ⟨i0, hwd⟩
  obtain ⟨i0, hi0⟩ := hex
  have hiter_deep : ∀ r : ℕ, (u ((finRotate k)^[r] i0)).val ∈ DeepSites D := by
    intro r; induction r with
    | zero => exact hi0
    | succ r ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hall_deep : ∀ j : Fin k, (u j).val ∈ DeepSites D := by
    intro j
    have hval_iter : ∀ r (z : Fin k), ((finRotate k)^[r] z).val = (z.val + r) % k := by
      intro r; induction r with
      | zero => intro z; simp [Nat.mod_eq_of_lt z.isLt]
      | succ r ih =>
        intro z
        rw [Function.iterate_succ_apply',
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          ih, Nat.mod_add_mod, Nat.add_assoc]
    let r := (j.val + k - i0.val) % k
    have hreach : (finRotate k)^[r] i0 = j := by
      apply Fin.ext; rw [hval_iter]
      have hj := j.isLt; have hi := i0.isLt
      dsimp [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i0.val + (j.val + k - i0.val) = j.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [← hreach]; exact hiter_deep r
  have hdegAll : deepDegree D v = siteDegree D v := by
    unfold deepDegree
    have hsub : neighbors D.center v ⊆ DeepSites D := by
      intro w hw; rw [← hu_image] at hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact hall_deep j
    rw [Finset.inter_eq_left.mpr hsub]; rfl
  have hsplit1 := (deep_dss_run_n2_n3_on_cover D hv).2.1
  have hsplit2 := (deep_dss_run_n2_n3_on_cover D hv).2.2.1
  omega

/-- Canonical per-deep-site `n2` count on `Fin CD.R` (`isXb0 j = true`). -/
noncomputable def corridorN2Of {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (v : Fin D.m) : ℕ :=
  (Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v ∧ (CD.ddsChain j).isEmpty = true).card

/-- Canonical per-deep-site `n3` count on `Fin CD.R` (`isXb0 (prev j) = true ∧ isXb0 j = true`). -/
noncomputable def corridorN3Of {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (v : Fin D.m) : ℕ :=
  (Finset.univ.filter fun j : Fin CD.R =>
    CD.deepRight j = v ∧
    (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty = true ∧
    (CD.ddsChain j).isEmpty = true).card

/-- **Unconditional Cyclic `DSS`-Run `(n_2, n_3)` Dual Slack Theorem on `Fin CD.R`**:
proves `0 ≤ (mu2Lo - mu2Hi) * corridorN2Of CD v + (mu3Lo - mu3Hi) * corridorN3Of CD v +
evalN23Term ... (deepDssCount D v) (deepBranchCount D v)` directly from `CD` and
`checkK4Slice cert = true` for EVERY `v ∈ DeepSites D`. -/
theorem corridor_n23_slack {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (hchk : checkK4Slice cert = true)
    (CD : K4CorridorDecomp D cert E) :
    ∀ v ∈ DeepSites D,
      0 ≤ (cert.mu2Lo - cert.mu2Hi) * (corridorN2Of CD v : Int) +
          (cert.mu3Lo - cert.mu3Hi) * (corridorN3Of CD v : Int) +
          evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
            (deepDssCount D v) (deepBranchCount D v) := by
  have hG := checkK4Slice_full_guards hchk
  rcases CD.deep_euler with hd1 | ⟨_, hallDeg⟩
  · exact deepN23_slack_of_d1 hchk hd1 (corridorN2Of CD) (corridorN3Of CD)
  · intro v hv
    by_cases hb0 : deepBranchCount D v = 0
    · have ht0 : deepDssCount D v = 0 :=
        deepBranchCount_eq_zero_imp_dss_zero D hv (hallDeg v hv) hb0
      have hJ0 : (Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v).card = 0 := by
        rw [← deepDssCount_eq_filter_card CD hv, ht0]
      have hn20 : corridorN2Of CD v = 0 := by
        unfold corridorN2Of
        have hle : (Finset.univ.filter fun j : Fin CD.R =>
            CD.deepRight j = v ∧ (CD.ddsChain j).isEmpty = true).card ≤
            (Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
        omega
      have hn30 : corridorN3Of CD v = 0 := by
        unfold corridorN3Of
        have hle : (Finset.univ.filter fun j : Fin CD.R =>
            CD.deepRight j = v ∧
            (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty = true ∧
            (CD.ddsChain j).isEmpty = true).card ≤
            (Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
        omega
      simp [ht0, hb0, hn20, hn30, evalN23Term, n23Bounds]
    · have hb_pos : 1 ≤ deepBranchCount D v := Nat.pos_of_ne_zero hb0
      let isXb0 : Fin CD.R → Bool := fun j => (CD.ddsChain j).isEmpty
      have hxb0_eq : ∀ j : Fin CD.R, isXb0 j = true → CD.deepLeft j = CD.deepRight j := by
        intro j hj
        have hnil : CD.ddsChain j = [] := List.isEmpty_iff.mp hj
        have hlen1 : (CD.ddsVerts j).length = 1 := by rw [CD.ddsVerts_len j, hnil]; rfl
        cases hvL : CD.ddsVerts j with
        | nil => simp [hvL] at hlen1
        | cons w rest =>
          cases rest with
          | cons _ _ => simp [hvL] at hlen1
          | nil =>
            have hh := CD.ddsVerts_head j; have hl := CD.ddsVerts_last j
            rw [hvL] at hh hl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
            exact hh.symm.trans hl
      let J := Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v
      let Start := Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v ∧ isXb0 j = false
      let End := Finset.univ.filter fun j : Fin CD.R => CD.deepLeft j = v ∧ isXb0 j = false
      let N2 := Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = v ∧ isXb0 j = true
      let N3 := Finset.univ.filter fun j : Fin CD.R =>
        CD.deepRight j = v ∧ isXb0 ((finRotate CD.R).symm j) = true ∧ isXb0 j = true
      let N2Drop := Finset.univ.filter fun j : Fin CD.R =>
        CD.deepRight j = v ∧ isXb0 ((finRotate CD.R).symm j) = false ∧ isXb0 j = true
      have hJ_card : J.card = deepDssCount D v := (deepDssCount_eq_filter_card CD hv).symm
      have hJ_part : J.card = Start.card + N2.card := by
        have hu : Start ∪ N2 = J := by
          ext j; simp only [Start, N2, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          cases isXb0 j <;> simp
        have hd : Disjoint Start N2 := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1.2] at h2; cases h2.2
        rw [← hu, Finset.card_union_of_disjoint hd]
      have hN2_part : N2.card = N3.card + N2Drop.card := by
        have hu : N3 ∪ N2Drop = N2 := by
          ext j; simp only [N3, N2Drop, N2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          cases isXb0 ((finRotate CD.R).symm j) <;> cases isXb0 j <;> simp
        have hd : Disjoint N3 N2Drop := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1.2.1] at h2; cases h2.2.1
        rw [← hu, Finset.card_union_of_disjoint hd]
      -- Step 1: `Start.card = End.card`
      have hStart_eq_End : Start.card = End.card := by
        let BL := Finset.univ.filter fun j : Fin CD.R => CD.deepLeft j = v
        have hJB : J.card = BL.card := by
          apply Finset.card_bij (fun j _ => finRotate CD.R j)
          · intro j hj
            simp only [J, BL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rw [← CD.deep_chained j]; exact hj
          · intro a _ b _ h; exact (finRotate CD.R).injective h
          · intro b hb
            refine ⟨(finRotate CD.R).symm b, ?_, (finRotate CD.R).apply_symm_apply b⟩
            simp only [J, BL, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            rw [CD.deep_chained ((finRotate CD.R).symm b), (finRotate CD.R).apply_symm_apply b]
            exact hb
        have hBL_part : BL.card = End.card + N2.card := by
          have hu : End ∪ N2 = BL := by
            ext j; simp only [End, N2, BL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
              · exact h1
              · rw [hxb0_eq j h2]; exact h1
            · intro h1
              cases hxb : isXb0 j with
              | false => exact Or.inl ⟨h1, rfl⟩
              | true => exact Or.inr ⟨(hxb0_eq j hxb).symm.trans h1, rfl⟩
          have hd : Disjoint End N2 := by
            rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← hu, Finset.card_union_of_disjoint hd]
        omega
      -- Step 2: `Start.card ≤ deepBranchCount D v` via disjoint `f_last(Start)` and `f_first(End)`
      have hStart_le_b : Start.card ≤ deepBranchCount D v := by
        have hNodupFlat : ((List.finRange CD.R).flatMap CD.ddsChain).Nodup :=
          CD.dds_perm.nodup_iff.mpr (Finset.nodup_toList _)
        have hChainNonempty : ∀ j : Fin CD.R, isXb0 j = false → 0 < (CD.ddsChain j).length := by
          intro j hj
          cases hc : CD.ddsChain j with
          | nil => simp [isXb0, hc] at hj
          | cons _ _ => simp
        let fLast : (j : Fin CD.R) → j ∈ Start → D.Face := fun j hj =>
          have hpos := hChainNonempty j (Finset.mem_filter.mp hj).2.2
          (CD.ddsChain j)[(CD.ddsChain j).length - 1]'(by omega)
        let fFirst : (j : Fin CD.R) → j ∈ End → D.Face := fun j hj =>
          have hpos := hChainNonempty j (Finset.mem_filter.mp hj).2.2
          (CD.ddsChain j)[0]'hpos
        have hPairDisj : ∀ (j1 j2 : Fin CD.R) (r1 : Nat) (hr1 : r1 < (CD.ddsChain j1).length)
            (r2 : Nat) (hr2 : r2 < (CD.ddsChain j2).length),
            (CD.ddsChain j1)[r1]'hr1 = (CD.ddsChain j2)[r2]'hr2 → j1 = j2 ∧ r1 = r2 := by
          intro j1 j2 r1 hr1 r2 hr2 heq
          have hpw := List.nodup_flatMap.mp hNodupFlat
          by_cases hj : j1 = j2
          · subst hj
            have hnd := hpw.1 j1 (List.mem_finRange j1)
            exact ⟨rfl, (List.Nodup.getElem_inj_iff hnd).mp heq⟩
          · exfalso
            have hdisj := List.pairwise_iff_getElem.mp hpw.2
            have hm1 : (CD.ddsChain j1)[r1]'hr1 ∈ CD.ddsChain j1 := List.getElem_mem hr1
            have hm2 : (CD.ddsChain j2)[r2]'hr2 ∈ CD.ddsChain j2 := List.getElem_mem hr2
            have hmem : ∀ a b : Fin CD.R, a ≠ b → List.Disjoint (CD.ddsChain a) (CD.ddsChain b) := by
              intro a b hab
              have hlt_or : a.val < b.val ∨ b.val < a.val := by
                have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
              rcases hlt_or with hlt | hlt
              · have := hdisj a.val b.val (by simp) (by simp) hlt
                simpa [List.getElem_finRange] using this
              · have := hdisj b.val a.val (by simp) (by simp) hlt
                exact List.disjoint_symm (by simpa [List.getElem_finRange] using this)
            exact hmem j1 j2 hj hm1 (heq ▸ hm2)
        -- Map `Start` and `End` into `incidentFaces D v ∩ ddsFaces D`
        let imgLast : Finset D.Face := Start.attach.image (fun x => fLast x.val x.property)
        let imgFirst : Finset D.Face := End.attach.image (fun x => fFirst x.val x.property)
        have hLast_sub : imgLast ⊆ incidentFaces D v ∩ ddsFaces D := by
          intro f hf
          obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hf
          have hjS := (Finset.mem_filter.mp hj).2
          have hpos := hChainNonempty j hjS.2
          have hr : (CD.ddsChain j).length - 1 < (CD.ddsChain j).length := by omega
          have hmemDds : fLast j hj ∈ ddsFaces D :=
            Finset.mem_toList.mp (CD.dds_perm.subset (List.mem_flatMap.mpr
              ⟨j, List.mem_finRange j, List.getElem_mem hr⟩))
          have hvMem : v ∈ (fLast j hj).val := by
            have hfv := CD.ddsChain_face_verts j ((CD.ddsChain j).length - 1) hr
            have hlast : (CD.ddsVerts j)[(CD.ddsChain j).length - 1 + 1]'(by rw [CD.ddsVerts_len j]; omega) =
                CD.deepRight j := by
              have hl := CD.ddsVerts_last j
              rw [List.getLast?_eq_getElem?] at hl
              have hidx : (CD.ddsVerts j).length - 1 = (CD.ddsChain j).length - 1 + 1 := by
                rw [CD.ddsVerts_len j]; omega
              rw [hidx, List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hl
              exact Option.some.inj hl
            change v ∈ ((CD.ddsChain j)[(CD.ddsChain j).length - 1]'hr).val
            rw [hfv, hlast, hjS.1]; simp
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvMem⟩, hmemDds⟩
        have hFirst_sub : imgFirst ⊆ incidentFaces D v ∩ ddsFaces D := by
          intro f hf
          obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hf
          have hjE := (Finset.mem_filter.mp hj).2
          have hpos := hChainNonempty j hjE.2
          have hmemDds : fFirst j hj ∈ ddsFaces D :=
            Finset.mem_toList.mp (CD.dds_perm.subset (List.mem_flatMap.mpr
              ⟨j, List.mem_finRange j, List.getElem_mem hpos⟩))
          have hvMem : v ∈ (fFirst j hj).val := by
            have hfv := CD.ddsChain_face_verts j 0 hpos
            have hhead : (CD.ddsVerts j)[0]'(by rw [CD.ddsVerts_len j]; omega) = CD.deepLeft j := by
              have hh := CD.ddsVerts_head j
              rw [List.head?_eq_getElem?,
                List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hh
              exact Option.some.inj hh
            change v ∈ ((CD.ddsChain j)[0]'hpos).val
            rw [hfv, hhead, hjE.1]; simp
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvMem⟩, hmemDds⟩
        have hLast_card : imgLast.card = Start.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro ⟨a, ha⟩ ⟨b, hb⟩ heq
            have := hPairDisj a b _ _ _ _ heq
            exact Subtype.ext this.1
        have hFirst_card : imgFirst.card = End.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro ⟨a, ha⟩ ⟨b, hb⟩ heq
            have := hPairDisj a b _ _ _ _ heq
            exact Subtype.ext this.1
        have hDisjLF : Disjoint imgLast imgFirst := by
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          obtain ⟨⟨j1, hj1⟩, _, rfl⟩ := Finset.mem_image.mp hf1
          obtain ⟨⟨j2, hj2⟩, _, heq⟩ := Finset.mem_image.mp hf2
          have hp := hPairDisj j2 j1 0 _ ((CD.ddsChain j1).length - 1) _ heq
          rcases hp with ⟨rfl, hr0⟩
          have hpos := hChainNonempty j2 (Finset.mem_filter.mp hj1).2.2
          have hlen1 : (CD.ddsChain j2).length = 1 := by omega
          -- Then face 0 has vertices `{core j2, deepLeft j2, deepRight j2}` with `deepLeft = v = deepRight`
          have hfv := CD.ddsChain_face_verts j2 0 hpos
          have hhead : (CD.ddsVerts j2)[0]'(by rw [CD.ddsVerts_len j2]; omega) = CD.deepLeft j2 := by
            have hh := CD.ddsVerts_head j2
            rw [List.head?_eq_getElem?,
              List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j2]; omega)] at hh
            exact Option.some.inj hh
          have hlast : (CD.ddsVerts j2)[1]'(by rw [CD.ddsVerts_len j2]; omega) = CD.deepRight j2 := by
            have hl := CD.ddsVerts_last j2
            rw [List.getLast?_eq_getElem?,
              show (CD.ddsVerts j2).length - 1 = 1 by rw [CD.ddsVerts_len j2, hlen1],
              List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j2]; omega)] at hl
            exact Option.some.inj hl
          have hfc := ((CD.ddsChain j2)[0]'hpos).card
          rw [hfv, hhead, hlast, (Finset.mem_filter.mp hj1).2.1,
            (Finset.mem_filter.mp hj2).2.1] at hfc
          have hle2 : ({CD.core j2, v, v} : Finset (Fin D.m)).card ≤ 2 := by
            calc ({CD.core j2, v, v} : Finset (Fin D.m)).card
                = ({CD.core j2, v} : Finset (Fin D.m)).card := by congr 1; ext x; simp
              _ ≤ 2 := Finset.card_le_two
          omega
        have hunion_le := Finset.card_le_card (Finset.union_subset hLast_sub hFirst_sub)
        rw [Finset.card_union_of_disjoint hDisjLF, hLast_card, hFirst_card, hStart_eq_End] at hunion_le
        have h2b := (deep_dss_run_n2_n3_on_cover D hv).1
        change End.card + End.card ≤ deepDdsCount D v at hunion_le
        omega
      -- Step 3: `N2Drop.card ≤ Start.card`
      have hN2Drop_le : N2Drop.card ≤ Start.card := by
        have hsub : N2Drop.image (finRotate CD.R).symm ⊆ Start := by
          intro k hk
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          have hjs := (Finset.mem_filter.mp hj).2
          simp only [Start, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hjs.2.1⟩
          rw [CD.deep_chained ((finRotate CD.R).symm j), (finRotate CD.R).apply_symm_apply j,
            hxb0_eq j hjs.2.2]
          exact hjs.1
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ (finRotate CD.R).symm.injective] at hc
      -- Step 4: Since `1 ≤ b`, there exists some `j_non` with `isXb0 j_non = false`
      have hexNon : ∃ j0 : Fin CD.R, isXb0 j0 = false := by
        have hne : (ddsFaces D).Nonempty := by
          have hpos : 0 < deepDdsCount D v := by
            have := (deep_dss_run_n2_n3_on_cover D hv).1; omega
          obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
          exact ⟨f, (Finset.mem_inter.mp hf).2⟩
        obtain ⟨f, hf⟩ := hne
        have hmem : f ∈ (List.finRange CD.R).flatMap CD.ddsChain :=
          CD.dds_perm.symm.subset (Finset.mem_toList.mpr hf)
        obtain ⟨j0, _, hfj⟩ := List.mem_flatMap.mp hmem
        refine ⟨j0, ?_⟩
        cases hc : CD.ddsChain j0 with
        | nil => rw [hc] at hfj; cases hfj
        | cons _ _ => simp [isXb0, hc]
      -- Step 5: Walking backward along `prev` finds a `Start` element whenever `J` is nonempty,
      -- and an `N2Drop` element whenever `N3` is nonempty.
      have hreach_prev : ∀ x y : Fin CD.R, ∃ r ≤ CD.R, ((finRotate CD.R).symm)^[r] x = y := by
        intro x y
        have hiter : ∀ r (z : Fin CD.R), ((finRotate CD.R)^[r] z).val = (z.val + r) % CD.R := by
          intro r; induction r with
          | zero => intro z; simp [Nat.mod_eq_of_lt z.isLt]
          | succ r ih =>
            intro z
            rw [Function.iterate_succ_apply',
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
              ih, Nat.mod_add_mod, Nat.add_assoc]
        let r := (x.val + CD.R - y.val) % CD.R
        have hfwd : (finRotate CD.R)^[r] y = x := by
          apply Fin.ext; rw [hiter]
          have hx := x.isLt; have hy := y.isLt
          dsimp [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show y.val + (x.val + CD.R - y.val) = x.val + CD.R by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have hinv : ∀ m (z : Fin CD.R),
            ((finRotate CD.R).symm)^[m] ((finRotate CD.R)^[m] z) = z := by
          intro m; induction m with
          | zero => intro z; rfl
          | succ m ih =>
            intro z
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
              (finRotate CD.R).symm_apply_apply]
        exact ⟨r, le_of_lt (Nat.mod_lt _ CD.hR_pos), by rw [← hfwd, hinv]⟩
      have hHasStart : J.Nonempty → 1 ≤ Start.card := by
        rintro ⟨j1, hj1⟩
        obtain ⟨j0, hj0⟩ := hexNon
        have hwalk : ∀ m : ℕ, ∀ x : Fin CD.R, CD.deepRight x = v →
            (∃ r ≤ m, isXb0 (((finRotate CD.R).symm)^[r] x) = false) → Start.Nonempty := by
          intro m; induction m with
          | zero =>
            intro x hx ⟨r, hr, hf⟩
            have hr0 : r = 0 := by omega
            subst hr0; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hf⟩⟩
          | succ m ih =>
            intro x hx ⟨r, hr, hf⟩
            by_cases hxb : isXb0 x = false
            · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxb⟩⟩
            · have hxbt : isXb0 x = true := Bool.eq_true_of_not_eq_false hxb
              have hr_pos : 1 ≤ r := by
                by_contra h0; have hr0 : r = 0 := by omega
                subst hr0; simp [hxbt] at hf
              have hprev_v : CD.deepRight ((finRotate CD.R).symm x) = v := by
                rw [CD.deep_chained ((finRotate CD.R).symm x), (finRotate CD.R).apply_symm_apply x,
                  hxb0_eq x hxbt, hx]
              refine ih ((finRotate CD.R).symm x) hprev_v ⟨r - 1, by omega, ?_⟩
              have hr1 : r = (r - 1) + 1 := by omega
              rw [hr1, Function.iterate_succ_apply ((finRotate CD.R).symm) (r - 1) x] at hf
              exact hf
        obtain ⟨r, hr, hreq⟩ := hreach_prev j1 j0
        exact Finset.card_pos.mpr
          (hwalk CD.R j1 (Finset.mem_filter.mp hj1).2 ⟨r, hr, hreq.symm ▸ hj0⟩)
      have hHasDrop : N3.Nonempty → 1 ≤ N2Drop.card := by
        rintro ⟨j1, hj1⟩
        obtain ⟨j0, hj0⟩ := hexNon
        have hwalk : ∀ m : ℕ, ∀ x : Fin CD.R, CD.deepRight x = v → isXb0 x = true →
            (∃ r ≤ m, isXb0 (((finRotate CD.R).symm)^[r] x) = false) → N2Drop.Nonempty := by
          intro m; induction m with
          | zero =>
            intro x _ hxt ⟨r, hr, hf⟩
            have hr0 : r = 0 := by omega
            subst hr0; simp [hxt] at hf
          | succ m ih =>
            intro x hx hxt ⟨r, hr, hf⟩
            by_cases hp : isXb0 ((finRotate CD.R).symm x) = false
            · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hp, hxt⟩⟩
            · have hpt : isXb0 ((finRotate CD.R).symm x) = true := Bool.eq_true_of_not_eq_false hp
              have hr_pos : 1 ≤ r := by
                by_contra h0; have hr0 : r = 0 := by omega
                subst hr0; simp [hxt] at hf
              have hprev_v : CD.deepRight ((finRotate CD.R).symm x) = v := by
                rw [CD.deep_chained ((finRotate CD.R).symm x), (finRotate CD.R).apply_symm_apply x,
                  hxb0_eq x hxt, hx]
              refine ih ((finRotate CD.R).symm x) hprev_v hpt ⟨r - 1, by omega, ?_⟩
              have hr1 : r = (r - 1) + 1 := by omega
              rw [hr1, Function.iterate_succ_apply ((finRotate CD.R).symm) (r - 1) x] at hf
              exact hf
        obtain ⟨r, hr, hreq⟩ := hreach_prev j1 j0
        have hj1s := (Finset.mem_filter.mp hj1).2
        exact Finset.card_pos.mpr
          (hwalk CD.R j1 hj1s.1 hj1s.2.2 ⟨r, hr, hreq.symm ▸ hj0⟩)
      -- Step 6: Conclude `0 ≤ slack` from the four bounds
      have hl2 : ((deepDssCount D v - deepBranchCount D v : ℕ) : Int) ≤ (corridorN2Of CD v : Int) := by
        change ((deepDssCount D v - deepBranchCount D v : ℕ) : Int) ≤ (N2.card : Int)
        exact_mod_cast (show deepDssCount D v - deepBranchCount D v ≤ N2.card by omega)
      have hu2 : (corridorN2Of CD v : Int) ≤ ((deepDssCount D v - 1 : ℕ) : Int) := by
        change (N2.card : Int) ≤ ((deepDssCount D v - 1 : ℕ) : Int)
        have : N2.card ≤ deepDssCount D v - 1 := by
          by_cases ht0 : deepDssCount D v = 0
          · omega
          · have h1 := hHasStart (Finset.card_pos.mp (by omega)); omega
        exact_mod_cast this
      have hl3 : ((deepDssCount D v - 2 * deepBranchCount D v : ℕ) : Int) ≤ (corridorN3Of CD v : Int) := by
        change ((deepDssCount D v - 2 * deepBranchCount D v : ℕ) : Int) ≤ (N3.card : Int)
        exact_mod_cast (show deepDssCount D v - 2 * deepBranchCount D v ≤ N3.card by omega)
      have hu3 : (corridorN3Of CD v : Int) ≤ ((deepDssCount D v - 2 : ℕ) : Int) := by
        change (N3.card : Int) ≤ ((deepDssCount D v - 2 : ℕ) : Int)
        have : N3.card ≤ deepDssCount D v - 2 := by
          by_cases hn30 : N3.card = 0
          · omega
          · have h1 := hHasStart (Finset.card_pos.mp (by omega))
            have h2 := hHasDrop (Finset.card_pos.mp (by omega)); omega
        exact_mod_cast this
      unfold evalN23Term n23Bounds
      dsimp only
      have hterm2 : 0 ≤ cert.mu2Lo * ((corridorN2Of CD v : Int) - ((deepDssCount D v - deepBranchCount D v : ℕ) : Int)) +
          cert.mu2Hi * (((deepDssCount D v - 1 : ℕ) : Int) - (corridorN2Of CD v : Int)) := by
        nlinarith only [hG.mu2Lo_nonneg, hG.mu2Hi_nonneg, hl2, hu2]
      have hterm3 : 0 ≤ cert.mu3Lo * ((corridorN3Of CD v : Int) - ((deepDssCount D v - 2 * deepBranchCount D v : ℕ) : Int)) +
          cert.mu3Hi * (((deepDssCount D v - 2 : ℕ) : Int) - (corridorN3Of CD v : Int)) := by
        nlinarith only [hG.mu3Lo_nonneg, hG.mu3Hi_nonneg, hl3, hu3]
      linarith only [hterm2, hterm3]

/-! ## Section 6: Cyclic Automaton Walk (`k4CorridorBinding_of_excised`) & Exclusion Theorems -/

/-! #### General List / Chain / Cycle Folding Helpers -/

theorem foldl_consecutive_chain (nodes : Nat → Nat) (ws : Nat → Int) :
    ∀ (m : Nat) (s0 : Nat),
      ((List.range m).map fun k => (nodes (s0 + k), nodes (s0 + k + 1), ws (s0 + k))).foldl
        (fun cur e => if cur == some e.1 then some e.2.1 else none)
        (some (nodes s0)) = some (nodes (s0 + m)) := by
  intro m
  induction m with
  | zero => intro s0; simp
  | succ m ih =>
    intro s0
    rw [List.range_succ, List.map_append, List.foldl_append, ih s0]
    simp [Nat.add_assoc]

theorem foldl_flatMap_finRange_cycle {R : Nat} (hR : 0 < R)
    (step : Fin R → List K4TransEdge) (node : Fin R → Nat)
    (hstep : ∀ j : Fin R,
      (step j).foldl (fun cur e => if cur == some e.src then some e.dst else none)
        (some (node j)) = some (node (finRotate R j))) :
    ((List.finRange R).flatMap step).foldl
      (fun cur e => if cur == some e.src then some e.dst else none)
      (some (node ⟨0, hR⟩)) = some (node ⟨0, hR⟩) := by
  suffices hinv : ∀ k (hk : k ≤ R),
      (((List.finRange R).take k).flatMap step).foldl
        (fun cur e => if cur == some e.src then some e.dst else none)
        (some (node ⟨0, hR⟩)) = some (node ⟨k % R, Nat.mod_lt _ hR⟩) by
    have h := hinv R le_rfl
    have htakeR : (List.finRange R).take R = List.finRange R :=
      List.take_of_length_le (by simp)
    have hzero : (⟨R % R, Nat.mod_lt _ hR⟩ : Fin R) = ⟨0, hR⟩ := Fin.ext (Nat.mod_self R)
    rw [htakeR, hzero] at h
    exact h
  intro k
  induction k with
  | zero => intro _; simp [Nat.zero_mod]
  | succ k ih =>
    intro hk
    have hlt : k < R := hk
    have htake : (List.finRange R).take (k + 1) =
        (List.finRange R).take k ++ [⟨k, hlt⟩] := by
      have := List.take_succ_eq_append_getElem (l := List.finRange R) (i := k) (by simpa using hlt)
      simpa [List.getElem_finRange] using this
    rw [htake, List.flatMap_append, List.foldl_append, ih (Nat.le_of_succ_le hk)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hmod : (⟨k % R, Nat.mod_lt _ hR⟩ : Fin R) = ⟨k, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [hmod, hstep ⟨k, hlt⟩]
    congr 2
    exact Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val ⟨k, hlt⟩)

theorem finRotate_iterate_val {B0 : ℕ} (k0 : Fin B0) :
    ∀ r : ℕ, ((finRotate B0)^[r] k0).val = (k0.val + r) % B0 := by
  intro r
  induction r with
  | zero => simp [Nat.mod_eq_of_lt k0.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply',
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      ih, Nat.mod_add_mod, Nat.add_assoc]

theorem finRotate_iterate_self {B0 : ℕ} (k0 : Fin B0) :
    (finRotate B0)^[B0] k0 = k0 := by
  apply Fin.ext
  rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]

theorem finRotate_map_finRange_perm {B0 : ℕ} (k0 : Fin B0) :
    ((List.finRange B0).map fun t => (finRotate B0)^[t.val] k0).Perm
      (Finset.univ : Finset (Fin B0)).toList := by
  have hinj : Function.Injective (fun t : Fin B0 => (finRotate B0)^[t.val] k0) := by
    intro a b hab
    have hv := congrArg Fin.val hab
    rw [finRotate_iterate_val, finRotate_iterate_val] at hv
    have ha := a.isLt; have hb := b.isLt; have hk := k0.isLt
    have hmod (x : ℕ) (hx : x < B0) :
        (k0.val + x) % B0 = if k0.val + x < B0 then k0.val + x else k0.val + x - B0 := by
      split_ifs with h1
      · exact Nat.mod_eq_of_lt h1
      · rw [← Nat.mod_eq_of_lt (show k0.val + x - B0 < B0 by omega),
          ← Nat.add_mod_right (k0.val + x - B0) B0, show k0.val + x - B0 + B0 = k0.val + x by omega]
    rw [hmod a.val ha, hmod b.val hb] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  have hbij : Function.Bijective (fun t : Fin B0 => (finRotate B0)^[t.val] k0) :=
    (Finite.injective_iff_bijective).mp hinj
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
  · exact (List.nodup_finRange B0).map hinj
  · simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ,
      iff_true]
    exact hbij.2 x

theorem sum_finRange_eq_sum_univ {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  have hperm : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n) (Finset.nodup_toList _)).mpr
      (fun x => by simp)
  rw [(hperm.map f).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem list_sum_int_div_S (l : List Int) :
    (l.map fun (x : Int) => (x : ℝ) / (S : ℝ)).sum = ((l.sum : Int) : ℝ) / (S : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Int.cast_add, add_div]

theorem list_map_sum_le_real {α : Type*} (l : List α) (f g : α → ℝ)
    (hle : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hle x List.mem_cons_self, ih (fun y hy => hle y (List.mem_cons_of_mem x hy))]

theorem flatMap_length_eq_sum_map {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem coreStartPos_next {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    (finRotate cert.B0)^[(CD.step j).fanBnds.length] (CD.stepStartPos j) =
      CD.coreStartPos (finRotate CD.R j) := by
  have htot : ((List.finRange CD.R).map fun j' =>
      (CD.coreFanBnds j').length + ((CD.step j').fanBnds).length).sum = cert.B0 := by
    have hlen := congrArg List.length CD.bnds_cyclic
    rw [flatMap_length_eq_sum_map] at hlen
    simp only [List.length_append, List.length_map, List.length_finRange] at hlen
    exact hlen
  unfold K4CorridorDecomp.stepStartPos K4CorridorDecomp.coreStartPos
  rw [← Function.iterate_add_apply, Nat.add_comm ((CD.step j).fanBnds).length]
  by_cases hlast : j.val + 1 < CD.R
  · have hrot : (finRotate CD.R j).val = j.val + 1 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        Nat.mod_eq_of_lt hlast]
    have htake : (List.finRange CD.R).take (j.val + 1) =
        (List.finRange CD.R).take j.val ++ [j] := by
      have := List.take_succ_eq_append_getElem (l := List.finRange CD.R) (i := j.val) (by simp)
      simpa [List.getElem_finRange] using this
    unfold K4CorridorDecomp.coreBndOffset
    rw [hrot, htake, List.map_append, List.sum_append]
    simp [Nat.add_assoc]
  · have hEqR : j.val + 1 = CD.R := by have := j.isLt; omega
    have hrot : (finRotate CD.R j).val = 0 := by
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hEqR, Nat.mod_self]
    have htake : (List.finRange CD.R).take j.val ++ [j] = List.finRange CD.R := by
      have := List.take_succ_eq_append_getElem (l := List.finRange CD.R) (i := j.val) (by simp)
      rw [hEqR, List.take_of_length_le (by simp)] at this
      simpa [List.getElem_finRange] using this.symm
    have hsumAll : CD.coreBndOffset j + ((CD.coreFanBnds j).length + ((CD.step j).fanBnds).length) =
        cert.B0 := by
      unfold K4CorridorDecomp.coreBndOffset
      calc _ = (((List.finRange CD.R).take j.val ++ [j]).map fun j' =>
                (CD.coreFanBnds j').length + ((CD.step j').fanBnds).length).sum := by
              rw [List.map_append, List.sum_append]; simp
        _ = cert.B0 := by rw [htake]; exact htot
    rw [Nat.add_assoc, hsumAll, finRotate_iterate_self]
    unfold K4CorridorDecomp.coreBndOffset
    rw [hrot]
    simp

theorem finset_filter_card_of_perm_list {α : Type*} [DecidableEq α]
    (l : List α) (s : Finset α) (p : α → Bool) (hperm : l.Perm s.toList) :
    (l.filter p).length = (s.filter fun x => p x = true).card := by
  have hpf := hperm.filter p
  rw [hpf.length_eq]
  have hsub : (s.toList.filter p).Perm (s.filter fun x => p x = true).toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList s).filter p)
      (Finset.nodup_toList _)).mpr fun x => by simp
  rw [hsub.length_eq, Finset.length_toList]

theorem list_filter_length_flatMap {α β : Type*} (l : List α)
    (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.filter_append, ih]

theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α)
    (f : α → List β) : (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem list_map_add_int {α : Type*} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

theorem list_map_sub_int {α : Type*} (l : List α) (f g : α → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

theorem list_flatMap_congr {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_append, ih]

theorem list_range_map_const_sum (n : Nat) (c : Int) :
    ((List.range n).map fun _ => c).sum = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp; ring

theorem list_map_mul_const_int {α : Type*} (l : List α) (f : α → Int) (c : Int) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Locate the unique `mTau` single-ear anchor `(v, isXb0)` along `Fin CD.R`
whenever `cert.mTau = true` (where `cert.e1 = 1, cert.maxC2 = false`), proving
`(if isXb0 then 2 else 1) ≤ deepDssCount D v` unconditionally. -/
theorem exists_unique_mTau_anchor {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    (hchk : checkK4Slice cert = true)
    (CD : K4CorridorDecomp D cert E) (hmTau : cert.mTau = true) :
    ∃ (j0 : Fin CD.R) (inCore : Bool),
      (∀ j : Fin CD.R,
        (((CD.coreFanBnds j).filter fun i => isSingleEarBlock (E.blocks i)).length =
          if inCore && j == j0 then 1 else 0) ∧
        ((((CD.step j).fanBnds).filter fun i => isSingleEarBlock (E.blocks i)).length =
          if !inCore && j == j0 then 1 else 0)) ∧
      let v := if inCore then CD.deepLeft j0 else CD.deepRight j0
      let isXb0 := inCore && (CD.ddsChain j0).isEmpty
      v ∈ DeepSites D ∧
      (if isXb0 then 2 else 1) ≤ deepDssCount D v := by
  have hG := checkK4Slice_full_guards hchk
  have he1 : cert.e1 = 1 := (hG.mTau_true hmTau).2.1
  have hBndsPerm : ((List.finRange CD.R).flatMap fun j =>
      CD.coreFanBnds j ++ (CD.step j).fanBnds).Perm
      (Finset.univ : Finset (Fin cert.B0)).toList := by
    rw [CD.bnds_cyclic]; exact finRotate_map_finRange_perm CD.bnds_start
  have hSumEar1 : ((List.finRange CD.R).map fun j =>
      ((CD.coreFanBnds j).filter fun i => isSingleEarBlock (E.blocks i)).length +
      (((CD.step j).fanBnds).filter fun i => isSingleEarBlock (E.blocks i)).length).sum = 1 := by
    have h1 := finset_filter_card_of_perm_list _ Finset.univ
      (fun i => isSingleEarBlock (E.blocks i)) hBndsPerm
    rw [CD.ear1_blocks_count, he1, list_filter_length_flatMap] at h1
    simpa [List.filter_append] using h1
  -- Extract the unique `(j0, inCore)` carrying count 1
  have hex : ∃ j0 : Fin CD.R,
      ((CD.coreFanBnds j0).filter fun i => isSingleEarBlock (E.blocks i)).length +
      (((CD.step j0).fanBnds).filter fun i => isSingleEarBlock (E.blocks i)).length = 1 ∧
      ∀ j : Fin CD.R, j ≠ j0 →
        ((CD.coreFanBnds j).filter fun i => isSingleEarBlock (E.blocks i)).length +
        (((CD.step j).fanBnds).filter fun i => isSingleEarBlock (E.blocks i)).length = 0 := by
    let g : Fin CD.R → Nat := fun j =>
      ((CD.coreFanBnds j).filter fun i => isSingleEarBlock (E.blocks i)).length +
      (((CD.step j).fanBnds).filter fun i => isSingleEarBlock (E.blocks i)).length
    have hsumFin : ∑ j : Fin CD.R, g j = 1 := by
      rw [← sum_finRange_eq_sum_univ]; exact hSumEar1
    have hex1 : ∃ j0 : Fin CD.R, 0 < g j0 := by
      by_contra h0; push Not at h0
      have hz : ∑ j : Fin CD.R, g j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h0 j)
      omega
    obtain ⟨j0, hj0⟩ := hex1
    have hrest : ∑ j ∈ Finset.univ.erase j0, g j + g j0 = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ j0)]; exact hsumFin
    have hgj0 : g j0 = 1 := by omega
    have hzero : ∑ x ∈ Finset.univ.erase j0, g x = 0 := by omega
    refine ⟨j0, hgj0, fun j hj => ?_⟩
    exact (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  obtain ⟨j0, hj0, hother⟩ := hex
  have hRge2 : 2 ≤ CD.R := by
    have hfv := CD.dssFace_verts j0
    have hfc := (CD.dssFace j0).card
    rw [hfv] at hfc
    have hne : CD.core j0 ≠ CD.core (finRotate CD.R j0) := by
      intro h; rw [h] at hfc
      have hle2 : ({CD.deepRight j0, CD.core (finRotate CD.R j0),
          CD.core (finRotate CD.R j0)} : Finset (Fin D.m)).card ≤ 2 := by
        calc _ = ({CD.deepRight j0, CD.core (finRotate CD.R j0)} : Finset (Fin D.m)).card := by
              congr 1; ext x; simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hjne : j0 ≠ finRotate CD.R j0 := fun h => hne (congrArg CD.core h)
    by_contra hlt
    have hR1 : CD.R = 1 := by have := CD.hR_pos; omega
    apply hjne
    apply Fin.ext
    have := j0.isLt; have := (finRotate CD.R j0).isLt; omega
  by_cases hInC : ((CD.coreFanBnds j0).filter fun i => isSingleEarBlock (E.blocks i)).length = 1
  · refine ⟨j0, true, fun j => ?_, CD.deepLeft_mem j0, ?_⟩
    · by_cases hjj : j = j0
      · subst hjj
        simp only [Bool.true_and, Bool.not_true, Bool.false_and, beq_self_eq_true, ↓reduceIte,
          Bool.false_eq_true]
        exact ⟨hInC, by omega⟩
      · have hbeq : (j == j0) = false := beq_false_of_ne hjj
        have ho := hother j hjj
        simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
    · simp only [Bool.true_and, ↓reduceIte]
      have hcnt := deepDssCount_eq_filter_card CD (CD.deepLeft_mem j0)
      rw [hcnt]
      have hprevMem : (finRotate CD.R).symm j0 ∈
          Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = CD.deepLeft j0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [CD.deep_chained, (finRotate CD.R).apply_symm_apply]
      by_cases hxb : (CD.ddsChain j0).isEmpty = true
      · simp only [hxb, ↓reduceIte]
        have hlr : CD.deepLeft j0 = CD.deepRight j0 := by
          have hnil : CD.ddsChain j0 = [] := List.isEmpty_iff.mp hxb
          have hlen1 : (CD.ddsVerts j0).length = 1 := by rw [CD.ddsVerts_len j0, hnil]; rfl
          cases hvL : CD.ddsVerts j0 with
          | nil => simp [hvL] at hlen1
          | cons w rest =>
            cases rest with
            | cons _ _ => simp [hvL] at hlen1
            | nil =>
              have hh := CD.ddsVerts_head j0; have hl := CD.ddsVerts_last j0
              rw [hvL] at hh hl
              simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
              exact hh.symm.trans hl
        have hj0Mem : j0 ∈ Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = CD.deepLeft j0 := by
          simp [hlr]
        have hnePrev : (finRotate CD.R).symm j0 ≠ j0 := by
          intro h
          have h1 := congrArg (finRotate CD.R) h
          rw [(finRotate CD.R).apply_symm_apply] at h1
          have hv := congrArg Fin.val h1
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
          have := j0.isLt
          by_cases hlt : j0.val + 1 < CD.R
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · rw [show j0.val + 1 = CD.R by omega, Nat.mod_self] at hv; omega
        have hsub : ({(finRotate CD.R).symm j0, j0} : Finset (Fin CD.R)) ⊆
            Finset.univ.filter fun j : Fin CD.R => CD.deepRight j = CD.deepLeft j0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hnePrev] at hc
      · simp only [hxb]
        exact Finset.card_pos.mpr ⟨(finRotate CD.R).symm j0, hprevMem⟩
  · have hInS : (((CD.step j0).fanBnds).filter fun i => isSingleEarBlock (E.blocks i)).length = 1 := by
      omega
    refine ⟨j0, false, fun j => ?_, CD.deepRight_mem j0, ?_⟩
    · by_cases hjj : j = j0
      · subst hjj
        simp only [Bool.false_and, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          Bool.false_eq_true]
        exact ⟨by omega, hInS⟩
      · have hbeq : (j == j0) = false := beq_false_of_ne hjj
        have ho := hother j hjj
        simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [deepDssCount_eq_filter_card CD (CD.deepRight_mem j0)]
      exact Finset.card_pos.mpr ⟨j0, by simp⟩

/-! #### Modular Single-Layer Trace Builders (`A1`, `A2 / A2_psi`, `A3 / A3_ear / A3_ear2`) -/

def corridorPbIn {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Bool :=
  cert.useN3 && (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty

def corridorPbOut {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Bool :=
  cert.useN3 && (CD.ddsChain j).isEmpty

def corridorNc1Of {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (l : List (Fin B0)) : Nat :=
  ((l.map fun i => blockCutKind (E.blocks i)).filter (· == .ear1)).length

def corridorNc2Of {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (l : List (Fin B0)) : Nat :=
  ((l.map fun i => blockCutKind (E.blocks i)).filter (· == .quad2)).length

def corridorTrigCore {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Nat :=
  if 0 < cert.gThrPrice && cert.gThrPrice ≤ (CD.core_sig j).fanBlocks then 1 else 0

def corridorTrigStep {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Nat :=
  if (CD.step j).triggersG cert.gThrPrice then 1 else 0

noncomputable def corridorMCostA1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (P : K4DualPriceData D cert)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Int :=
  let nc1 := corridorNc1Of E (CD.coreFanBnds j)
  let ai : Option Nat :=
    if cert.mTau && nc1 == 1 then
      some (S.mAlphaIdxOf (P.tauOf (CD.deepLeft j)) ((CD.core_sig j).xb == 0))
    else none
  mAlphaCost cert nc1 ai

noncomputable def corridorMCostA3 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (P : K4DualPriceData D cert)
    (S : K4AutomatonSchema) (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Int :=
  match CD.step j with
  | .directSSO _ => 0
  | .singlePocket _ _ _ _ _ _ fanB _ =>
    let nc1 := corridorNc1Of E fanB
    let ai : Option Nat :=
      if cert.mTau && nc1 == 1 then some (S.mAlphaIdxOf (P.tauOf (CD.deepRight j)) false)
      else none
    mAlphaCost cert nc1 ai
  | .doublePocket _ _ _ _ _ _ _ _ _ _ _ _ fanB => (corridorNc1Of E fanB : Int) * cert.M

noncomputable def corridorA2Ysum {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (P : K4DualPriceData D cert)
    (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) : Int :=
  ((List.range (CD.ddsChain j).length).map fun r =>
    if hr : r < (CD.ddsChain j).length then
      cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))) 0 +
      cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))) 0
    else 0).sum

theorem corridorBndsPerm {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) :
    ((List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds).Perm
      (Finset.univ : Finset (Fin cert.B0)).toList := by
  rw [CD.bnds_cyclic]; exact finRotate_map_finRange_perm CD.bnds_start

theorem corridorCoreNodup {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    (CD.coreFanBnds j).Nodup := by
  have hBndsNodup := (corridorBndsPerm CD).nodup_iff.mpr (Finset.nodup_toList _)
  have hnd := (List.nodup_flatMap.mp hBndsNodup).1 j (List.mem_finRange j)
  exact (List.nodup_append.mp hnd).1

theorem corridorStepNodup {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E) (j : Fin CD.R) :
    ((CD.step j).fanBnds).Nodup := by
  have hBndsNodup := (corridorBndsPerm CD).nodup_iff.mpr (Finset.nodup_toList _)
  have hnd := (List.nodup_flatMap.mp hBndsNodup).1 j (List.mem_finRange j)
  exact (List.nodup_append.mp hnd).2.1

theorem corridorEar1Le {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (l : List (Fin cert.B0)) (hnd : l.Nodup) :
    corridorNc1Of E l ≤ cert.e1 := by
  have hfilt : corridorNc1Of E l = (l.filter fun i => isSingleEarBlock (E.blocks i)).length := by
    unfold corridorNc1Of
    rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr
    intro i _; dsimp only [Function.comp_apply]; cases E.blocks i <;> rfl
  rw [hfilt, ← CD.ear1_blocks_count]
  have hsub : (l.filter fun i => isSingleEarBlock (E.blocks i)).toFinset ⊆
      Finset.univ.filter fun i : Fin cert.B0 => isSingleEarBlock (E.blocks i) = true := by
    intro i hi; simp only [List.mem_toFinset, List.mem_filter] at hi
    simp [hi.2]
  have hlen : (l.filter fun i => isSingleEarBlock (E.blocks i)).length =
      (l.filter fun i => isSingleEarBlock (E.blocks i)).toFinset.card :=
    (List.toFinset_card_of_nodup (hnd.filter _)).symm
  rw [hlen]; exact Finset.card_le_card hsub

theorem corridorQuad2Le {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} (CD : K4CorridorDecomp D cert E)
    (l : List (Fin cert.B0)) (hnd : l.Nodup) :
    corridorNc2Of E l ≤ cert.e2 := by
  have hfilt : corridorNc2Of E l = (l.filter fun i => isQuadBlock (E.blocks i)).length := by
    unfold corridorNc2Of
    rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr
    intro i _; dsimp only [Function.comp_apply]; cases E.blocks i <;> rfl
  rw [hfilt, ← CD.quad2_blocks_count]
  have hsub : (l.filter fun i => isQuadBlock (E.blocks i)).toFinset ⊆
      Finset.univ.filter fun i : Fin cert.B0 => isQuadBlock (E.blocks i) = true := by
    intro i hi; simp only [List.mem_toFinset, List.mem_filter] at hi
    simp [hi.2]
  have hlen : (l.filter fun i => isQuadBlock (E.blocks i)).length =
      (l.filter fun i => isQuadBlock (E.blocks i)).toFinset.card :=
    (List.toFinset_card_of_nodup (hnd.filter _)).symm
  rw [hlen]; exact Finset.card_le_card hsub

noncomputable def k4TraceA1
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) : K4CycleEdgeTrace D cert E P O :=
  let ck := (CD.coreFanBnds j).map fun i => blockCutKind (E.blocks i)
  let pL := cutPairAt E (CD.coreStartPos j)
  let pR := cutPairAt E (CD.stepStartPos j)
  let tau := P.tauOf (CD.deepLeft j)
  let nc1 := corridorNc1Of E (CD.coreFanBnds j)
  let nc2 := corridorNc2Of E (CD.coreFanBnds j)
  let ai : Option Nat :=
    if cert.mTau && nc1 == 1 then some (S.mAlphaIdxOf tau ((CD.core_sig j).xb == 0)) else none
  have hckLen : ck.length = (CD.core_sig j).fanBlocks := by
    simp [ck, CD.coreFanBnds_len j]
  have hmem := hComplete.a1_complete (corridorPbIn CD j) (CD.core_sig j) tau
    (CD.gbPrev j) (CD.gbNext j) ck pL pR ai (P.tau_lt _ (CD.deepLeft_mem j)).1 hckLen
    (fun ha0 => CD.core_lp_guard ha0 j)
    (corridorEar1Le CD _ (corridorCoreNodup CD j))
    (corridorQuad2Le CD _ (corridorCoreNodup CD j))
    (fun hm h1 => by
      have hnc1 : nc1 = 1 := h1
      simp [ai, hm, hnc1])
  have hal := hAlign.a1_slots_eq j
  { edge :=
      { src := S.stateId ⟨.l0, corridorPbIn CD j, CD.core_sig j, tau, CD.gbPrev j, pL⟩
        dst := S.stateId ⟨.l1, corridorPbIn CD j, CD.core_sig j, tau, CD.gbNext j, pR⟩
        kind := .a1
        faceIdxs := (S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).1.toArray
        bndIdxs := (S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.1.toArray
        padIdxs := (S.a1Slots (CD.core_sig j) (CD.gbPrev j) (CD.gbNext j) ck pL pR).2.2.toArray
        piAngleNum := -2 * S.pShellNum (CD.core_sig j)
        extraConst := a1ExtraConst cert (CD.core_sig j).fanBlocks (CD.core_sig j).leafCount
          nc1 nc2 ai
        cXb0 := false
        pbIn := false }
    edge_mem := hmem
    directFaces := CD.coreFanFaces j
    directFaces_idx := by simpa using hal.1
    directBnds := CD.coreFanBnds j
    directBnds_idx := by simpa using hal.2.1
    directPads := CD.coreFanPads j
    directPads_idx := by simpa using hal.2.2
    blockFaces := []
    blockBnds := []
    blockConst := 0
    blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
    block_bound := by simp [K4EdgeBlockWitness.weight] }

noncomputable def k4TraceA2Psi
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) (hm2 : 2 ≤ (CD.ddsChain j).length) : K4CycleEdgeTrace D cert E P O :=
  have hOracleValid : K4OracleValid cert O.faceVal O.bndVal O.padVal := O.toOracleValid hT.1
  let pR := cutPairAt E (CD.stepStartPos j)
  let tL := P.tauOf (CD.deepLeft j)
  let tR := P.tauOf (CD.deepRight j)
  have hxb2 : (CD.core_sig j).xb = 2 := by rw [CD.core_xb_eq j]; omega
  have hPsiSpec := hComplete.a2_psi_complete (corridorPbIn CD j) (CD.core_sig j) tL tR
    (CD.gbNext j) pR hxb2
    (P.tau_lt _ (CD.deepLeft_mem j)).2.2.1 (P.tau_lt _ (CD.deepRight_mem j)).2.2.1
  let blkIdx := S.psiBlkOf (CD.core_sig j)
  have hBlkLt : blkIdx < cert.psiBlocks.size := hPsiSpec.1
  let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
  let m := (CD.ddsChain j).length
  let tauAt : Nat → Nat := fun r =>
    if hr : r < (CD.ddsVerts j).length then P.tauOf ((CD.ddsVerts j)[r]'hr) else 0
  have htauAt_lt : ∀ r ≤ m, tauAt r < cert.Y.size := by
    intro r hr
    have hrv : r < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
    simp only [tauAt, hrv, ↓reduceDIte]
    exact (P.tau_lt _ (CD.ddsVerts_mem j _ (List.getElem_mem hrv))).2.2.1
  have htau0 : tauAt 0 = tL := by
    have hrv : 0 < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
    have hh := CD.ddsVerts_head j
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hrv] at hh
    simp [tauAt, hrv, Option.some.inj hh, tL]
  have htaum : tauAt m = tR := by
    have hrv : m < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
    have hl := CD.ddsVerts_last j
    rw [List.getLast?_eq_getElem?,
      show (CD.ddsVerts j).length - 1 = m by rw [CD.ddsVerts_len j]; omega,
      List.getElem?_eq_getElem hrv] at hl
    simp [tauAt, hrv, Option.some.inj hl, tR]
  let fStepW : Nat → Int := fun r =>
    if hr : r < m then
      cert.faceBounds.getD (O.faceIdxOf ((CD.ddsChain j)[r]'hr)) 0 -
        cert.Cs - cert.Y.getD (tauAt r) 0 - cert.Y.getD (tauAt (r + 1)) 0
    else 0
  have hStepSlot : ∀ r (hr : r < m),
      O.faceIdxOf ((CD.ddsChain j)[r]'hr) =
        S.ddsSlot (CD.core_sig j) (if r = 0 then 1 else if r + 1 = m then 3 else 2)
          (tauAt r) (tauAt (r + 1)) := by
    intro r hr
    have hs := hAlign.dds_slots_eq j r hr
    have hne1 : m ≠ 1 := by omega
    have hr0 : r < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
    have hr1 : r + 1 < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
    simpa [m, hne1, tauAt, hr0, hr1] using hs
  let pw : K4PsiPathWitness blk tL tR :=
    { u := tauAt 1
      v := tauAt (m - 1)
      wFirst := fStepW 0
      wLast := fStepW (m - 1)
      midPath := (List.range (m - 2)).map fun k =>
        (tauAt (1 + k), tauAt (1 + k + 1), fStepW (1 + k))
      hFirst := by
        have h0lt : 0 < m := by omega
        have h1 := (hPsiSpec.2.2 (tauAt 0) (tauAt 1)
          (htauAt_lt 0 (by omega)) (htauAt_lt 1 (by omega))).1
        rw [htau0] at h1
        have hsl := hStepSlot 0 h0lt
        simp only [↓reduceIte] at hsl
        simpa [blk, blkIdx, fStepW, h0lt, htau0, hsl] using h1
      hMid := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have hklt := List.mem_range.mp hk
        have hr : 1 + k < m := by omega
        have h2 := (hPsiSpec.2.2 (tauAt (1 + k)) (tauAt (1 + k + 1))
          (htauAt_lt (1 + k) (by omega)) (htauAt_lt (1 + k + 1) (by omega))).2.1
        have hsl := hStepSlot (1 + k) hr
        have hne0 : 1 + k ≠ 0 := by omega
        have hnem : 1 + k + 1 ≠ m := by omega
        simp only [hne0, hnem, ↓reduceIte] at hsl
        simpa [blk, blkIdx, fStepW, hr, hsl] using h2
      hWalk := by
        have hw := foldl_consecutive_chain tauAt fStepW (m - 2) 1
        rwa [show 1 + (m - 2) = m - 1 by omega] at hw
      hLast := by
        have hmlt : m - 1 < m := by omega
        have h3 := (hPsiSpec.2.2 (tauAt (m - 1)) (tauAt m)
          (htauAt_lt (m - 1) (by omega)) (htauAt_lt m le_rfl)).2.2
        rw [htaum] at h3
        have hsl := hStepSlot (m - 1) hmlt
        have hne0 : m - 1 ≠ 0 := by omega
        have heqm : m - 1 + 1 = m := by omega
        simp only [hne0, heqm, ↓reduceIte] at hsl
        simpa [blk, blkIdx, fStepW, hmlt, heqm, htaum, hsl] using h3 }
  let blkConst : Int :=
    ((List.range m).map fun r =>
      -(cert.Cs + cert.Y.getD (tauAt r) 0 + cert.Y.getD (tauAt (r + 1)) 0)).sum
  have hpwWeight : pw.weight =
      ((CD.ddsChain j).map fun f => cert.faceBounds.getD (O.faceIdxOf f) 0).sum + blkConst := by
    have hrange_split : ∀ (f : Nat → Int),
        ((List.range m).map f).sum =
          f 0 + ((List.range (m - 2)).map fun k => f (1 + k)).sum + f (m - 1) := by
      intro f
      have hmEq : m = (m - 1) + 1 := by omega
      have hm1Eq : m - 1 = 1 + (m - 2) := by omega
      conv_lhs => rw [hmEq, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 1
      rw [hm1Eq, List.range_add, List.map_append, List.sum_append]
      simp [List.range_one, List.map_map, Function.comp_def]
    have hmapF : ((CD.ddsChain j).map fun f => cert.faceBounds.getD (O.faceIdxOf f) 0) =
        (List.range m).map fun r =>
          if hr : r < m then cert.faceBounds.getD (O.faceIdxOf ((CD.ddsChain j)[r]'hr)) 0 else 0 := by
      apply List.ext_getElem (by simp [m])
      intro r hr1 hr2
      have hrm : r < m := by simpa [m] using hr1
      simp [hrm]
    unfold K4PsiPathWitness.weight
    dsimp only [pw, blkConst]
    rw [List.map_map, show (fun x => (x : Nat × Nat × Int).2.2) ∘
        (fun k => (tauAt (1 + k), tauAt (1 + k + 1), fStepW (1 + k))) =
        fun k => fStepW (1 + k) by rfl, ← hrange_split fStepW, hmapF, ← list_map_add_int]
    congr 1
    apply List.map_congr_left
    intro r hr
    have hrm : r < m := List.mem_range.mp hr
    simp only [fStepW, hrm, ↓reduceDIte]
    ring
  { edge :=
      { src := S.stateId ⟨.l1, corridorPbIn CD j, CD.core_sig j, tL, CD.gbNext j, pR⟩
        dst := S.stateId ⟨.l2, false, CD.core_sig j, tR, CD.gbNext j, pR⟩
        kind := .a2Psi blkIdx tL tR
        faceIdxs := #[]
        bndIdxs := #[]
        padIdxs := #[]
        piAngleNum := 0
        extraConst := 0
        cXb0 := false
        pbIn := false }
    edge_mem := hPsiSpec.2.1
    directFaces := []
    directFaces_idx := rfl
    directBnds := []
    directBnds_idx := rfl
    directPads := []
    directPads_idx := rfl
    blockFaces := CD.ddsChain j
    blockBnds := []
    blockConst := blkConst
    blockWitness := .psi hBlkLt pw
    block_bound := by
      simp only [List.map_nil, List.sum_nil, add_zero, K4EdgeBlockWitness.weight, hpwWeight,
        Int.cast_add, add_div]
      have hle : ((CD.ddsChain j).map fun f => O.faceVal (O.faceIdxOf f)).sum ≤
          (((CD.ddsChain j).map fun f => cert.faceBounds.getD (O.faceIdxOf f) 0).sum : ℝ) /
            (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by
        rw [← list_sum_int_div_S, List.map_map]
        refine list_map_sum_le_real (CD.ddsChain j) _ _ fun f hf => ?_
        have hsurv : f ∈ E.survivingFaces := by
          have hmem : f ∈ (E.survivingFaces \ dddFaces D).toList :=
            CD.faces_perm.subset (List.mem_flatMap.mpr
              ⟨j, List.mem_finRange j, List.mem_append_left _ (List.mem_append_right _ hf)⟩)
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hmem)).1
        exact hOracleValid.face_le (O.faceIdxOf f) (O.faceIdx_lt f hsurv)
      linarith only [hle] }

noncomputable def k4TraceA2
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) : K4CycleEdgeTrace D cert E P O :=
  let pR := cutPairAt E (CD.stepStartPos j)
  let tL := P.tauOf (CD.deepLeft j)
  let tR := P.tauOf (CD.deepRight j)
  if h0 : (CD.ddsChain j).length = 0 then
    have hxb0 : (CD.core_sig j).xb = 0 := by rw [CD.core_xb_eq j, h0]; rfl
    have hmem := hComplete.a2_xb0_complete (corridorPbIn CD j) (CD.core_sig j) tL
      (CD.gbNext j) pR hxb0 (P.tau_lt _ (CD.deepLeft_mem j)).1
    { edge :=
        { src := S.stateId ⟨.l1, corridorPbIn CD j, CD.core_sig j, tL, CD.gbNext j, pR⟩
          dst := S.stateId ⟨.l2, cert.useN3, CD.core_sig j, tL, CD.gbNext j, pR⟩
          kind := .a2Xb0
          faceIdxs := #[]
          bndIdxs := #[]
          padIdxs := #[]
          piAngleNum := 0
          extraConst := 0
          cXb0 := true
          pbIn := corridorPbIn CD j }
      edge_mem := hmem
      directFaces := []
      directFaces_idx := rfl
      directBnds := []
      directBnds_idx := rfl
      directPads := []
      directPads_idx := rfl
      blockFaces := []
      blockBnds := []
      blockConst := 0
      blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      block_bound := by simp [K4EdgeBlockWitness.weight] }
  else if h1 : (CD.ddsChain j).length = 1 then
    have hxb1 : (CD.core_sig j).xb = 1 := by rw [CD.core_xb_eq j, h1]; rfl
    have hmem := hComplete.a2_xb1_complete (corridorPbIn CD j) (CD.core_sig j) tL tR
      (CD.gbNext j) pR hxb1
      (P.tau_lt _ (CD.deepLeft_mem j)).2.2.1 (P.tau_lt _ (CD.deepRight_mem j)).2.2.1
    have hf0_slot : O.faceIdxOf ((CD.ddsChain j)[0]'(by omega)) =
        S.ddsSlot (CD.core_sig j) 0 tL tR := by
      have hs := hAlign.dds_slots_eq j 0 (by omega)
      have hhead : (CD.ddsVerts j)[0]'(by rw [CD.ddsVerts_len j]; omega) = CD.deepLeft j := by
        have hh := CD.ddsVerts_head j
        rw [List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hh
        exact Option.some.inj hh
      have hlast : (CD.ddsVerts j)[1]'(by rw [CD.ddsVerts_len j]; omega) = CD.deepRight j := by
        have hl := CD.ddsVerts_last j
        rw [List.getLast?_eq_getElem?,
          show (CD.ddsVerts j).length - 1 = 1 by rw [CD.ddsVerts_len j, h1],
          List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j]; omega)] at hl
        exact Option.some.inj hl
      simpa [h1, hhead, hlast, tL, tR] using hs
    { edge :=
        { src := S.stateId ⟨.l1, corridorPbIn CD j, CD.core_sig j, tL, CD.gbNext j, pR⟩
          dst := S.stateId ⟨.l2, false, CD.core_sig j, tR, CD.gbNext j, pR⟩
          kind := .a2Xb1
          faceIdxs := #[S.ddsSlot (CD.core_sig j) 0 tL tR]
          bndIdxs := #[]
          padIdxs := #[]
          piAngleNum := 0
          extraConst := a2Xb1ExtraConst cert tL tR
          cXb0 := false
          pbIn := false }
      edge_mem := hmem
      directFaces := CD.ddsChain j
      directFaces_idx := by
        cases hc : CD.ddsChain j with
        | nil => simp [hc] at h1
        | cons f rest =>
          cases rest with
          | cons _ _ => simp [hc] at h1
          | nil => simpa [hc] using hf0_slot
      directBnds := []
      directBnds_idx := rfl
      directPads := []
      directPads_idx := rfl
      blockFaces := []
      blockBnds := []
      blockConst := 0
      blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      block_bound := by simp [K4EdgeBlockWitness.weight] }
  else
    k4TraceA2Psi hT hComplete CD hAlign j (by omega)

noncomputable def k4TraceA3Direct
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) (fSso : D.Face) (hst : CD.step j = .directSSO fSso) :
    K4CycleEdgeTrace D cert E P O :=
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  have hmem := hComplete.a3_complete (corridorPbOut CD j) s1 s2 tau pL
    (P.tau_lt _ (CD.deepRight_mem j)).2.1
    (fun hno => CD.no00_guard hno j (by simp [hst, K4CorridorStep.isDirectSSO]))
  have hal :
      O.faceIdxOf (CD.dssFace j) = (S.a3Slots s1 s2 tau).1 ∧
      O.faceIdxOf fSso = (S.a3Slots s1 s2 tau).2 := by
    have h := hAlign.step_slots_eq j
    dsimp only at h
    rw [hst] at h
    exact h
  { edge :=
      { src := S.stateId ⟨.l2, corridorPbOut CD j, s1, tau, s2.gbL cert.a, pL⟩
        dst := S.stateId ⟨.l0, corridorPbOut CD j, s2, tau, s1.gbR cert.a, pL⟩
        kind := .a3
        faceIdxs := #[(S.a3Slots s1 s2 tau).1, (S.a3Slots s1 s2 tau).2]
        bndIdxs := #[]
        padIdxs := #[]
        piAngleNum := 0
        extraConst := a3ExtraConst cert tau
        cXb0 := false
        pbIn := false }
    edge_mem := hmem
    directFaces := [CD.dssFace j, fSso]
    directFaces_idx := by simp [hal.1, hal.2]
    directBnds := []
    directBnds_idx := rfl
    directPads := []
    directPads_idx := rfl
    blockFaces := []
    blockBnds := []
    blockConst := 0
    blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
    block_bound := by simp [K4EdgeBlockWitness.weight] }

noncomputable def k4TraceA3Single
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R)
    (tip : Fin D.m) (tipSig : K4ShellSig) (fSss fSsoL fSsoR : D.Face)
    (fanF : List D.Face) (fanB fanP : List (Fin cert.B0))
    (hst : CD.step j = .singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP) :
    K4CycleEdgeTrace D cert E P O :=
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  have hAllow : cert.allowS1 = true := by
    cases ha : cert.allowS1 with
    | true => rfl
    | false =>
      exfalso
      have h0 : CD.sCount = 0 := hGuards.allowS1_false ha
      have hpos : 0 < CD.sCount := by
        rw [← CD.singlePocket_count_eq]
        exact List.length_pos_of_mem (List.mem_filter.mpr
          ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isSinglePocket]⟩)
      omega
  have hlenOk : fanB.length = tipSig.fanBlocks ∧ fanP.length = tipSig.leafCount ∧
      (cert.a = 0 → tipSig.isLp = false) := by
    have h := CD.step_len_ok j
    simpa [hst] using h
  let ck := fanB.map fun i => blockCutKind (E.blocks i)
  have hckLen : ck.length = tipSig.fanBlocks := by simp [ck, hlenOk.1]
  have hnd : fanB.Nodup := by
    have := corridorStepNodup CD j; rwa [hst] at this
  let nc1 := corridorNc1Of E fanB
  let nc2 := corridorNc2Of E fanB
  let ai : Option Nat := if cert.mTau && nc1 == 1 then some (S.mAlphaIdxOf tau false) else none
  have hmem := hComplete.a3_ear_complete hAllow (corridorPbOut CD j) s1 s2 tipSig tau ck pL pR ai
    (P.tau_lt _ (CD.deepRight_mem j)).2.1 hckLen hlenOk.2.2
    (corridorEar1Le CD _ hnd) (corridorQuad2Le CD _ hnd)
    (fun hm h1 => by
      have hnc1 : nc1 = 1 := h1
      simp [ai, hm, hnc1])
  have hal :
      ((CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF).map O.faceIdxOf) =
        (S.a3EarSlots s1 s2 tau tipSig ck pL pR).1 ∧
      fanB.map O.bndIdxOf = (S.a3EarSlots s1 s2 tau tipSig ck pL pR).2.1 ∧
      fanP.map O.padIdxOf = (S.a3EarSlots s1 s2 tau tipSig ck pL pR).2.2 := by
    have h := hAlign.step_slots_eq j
    dsimp only at h
    rw [hst] at h
    exact h
  { edge :=
      { src := S.stateId ⟨.l2, corridorPbOut CD j, s1, tau, tipSig.gbL cert.a, pL⟩
        dst := S.stateId ⟨.l0, corridorPbOut CD j, s2, tau, tipSig.gbR cert.a, pR⟩
        kind := .a3Ear
        faceIdxs := (S.a3EarSlots s1 s2 tau tipSig ck pL pR).1.toArray
        bndIdxs := (S.a3EarSlots s1 s2 tau tipSig ck pL pR).2.1.toArray
        padIdxs := (S.a3EarSlots s1 s2 tau tipSig ck pL pR).2.2.toArray
        piAngleNum := -2 * S.pTipNum tipSig
        extraConst := a3EarExtraConst cert tau tipSig.fanBlocks tipSig.leafCount nc1 nc2 ai
        cXb0 := false
        pbIn := false }
    edge_mem := hmem
    directFaces := CD.dssFace j :: fSss :: fSsoL :: fSsoR :: fanF
    directFaces_idx := by simpa using hal.1
    directBnds := fanB
    directBnds_idx := by simpa using hal.2.1
    directPads := fanP
    directPads_idx := by simpa using hal.2.2
    blockFaces := []
    blockBnds := []
    blockConst := 0
    blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
    block_bound := by simp [K4EdgeBlockWitness.weight] }

noncomputable def k4TraceA3DoubleNone
    {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R)
    (orient : K4Ear2Orient) (sT sM : Fin D.m) (gT gM : Nat) (hgT : 1 ≤ gT)
    (f1 f2 s1f s2f s3f : D.Face) (fanF : List D.Face) (fanB : List (Fin cert.B0))
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB)
    (hfc : S.fc6IdxOf (CD.core_sig j) (CD.core_sig (finRotate CD.R j)) orient gT gM
      (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))) = none) :
    K4CycleEdgeTrace D cert E P O :=
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  have hMaxC2 : cert.maxC2 = true := by
    cases hc : cert.maxC2 with
    | true => rfl
    | false =>
      exfalso
      have h0 : CD.c2Count = 0 := hGuards.c2_zero hc
      have hpos : 0 < CD.c2Count := by
        rw [← CD.doublePocket_count_eq]
        exact List.length_pos_of_mem (List.mem_filter.mpr
          ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩)
      omega
  have hlenOk : fanB.length = gT + gM := by
    have h := CD.step_len_ok j
    simpa [hst] using h
  let ck := fanB.map fun i => blockCutKind (E.blocks i)
  let cb := fanB.map fun i => E.cutBit i
  have hckLen : ck.length = gT + gM := by simp [ck, hlenOk]
  have hcbLen : cb.length = gT + gM := by simp [cb, hlenOk]
  have hnd : fanB.Nodup := by
    have := corridorStepNodup CD j; rwa [hst] at this
  let nc1 := corridorNc1Of E fanB
  let nc2 := corridorNc2Of E fanB
  have hC2Spec := hComplete.a3_ear2_complete hMaxC2 (corridorPbOut CD j) s1 s2 tau orient gT gM
    ck cb pL pR hgT (P.tau_lt _ (CD.deepRight_mem j)).2.1 hckLen hcbLen
    (corridorEar1Le CD _ hnd) (corridorQuad2Le CD _ hnd)
  have hal :
      ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map O.faceIdxOf) =
        (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1 ∧
      fanB.map O.bndIdxOf = (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).2 := by
    have h := hAlign.step_slots_eq j
    dsimp only at h
    rw [hst] at h
    exact h
  have hEdgeMem :
      { src := S.stateId ⟨.l2, corridorPbOut CD j, s1, tau, orient.ga1 gT gM, pL⟩
        dst := S.stateId ⟨.l0, corridorPbOut CD j, s2, tau, orient.gb2 gT gM, pR⟩
        kind := .a3Ear2 none
        faceIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1.toArray
        bndIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).2.toArray
        padIdxs := #[]
        piAngleNum := -2 * S.pEar2Num orient gT gM
        extraConst := a3Ear2UnfactoredExtraConst cert tau gT gM nc1 nc2
        cXb0 := false
        pbIn := false } ∈ cert.edges.toList := by
    dsimp only at hC2Spec
    rw [hfc] at hC2Spec
    exact hC2Spec
  { edge :=
      { src := S.stateId ⟨.l2, corridorPbOut CD j, s1, tau, orient.ga1 gT gM, pL⟩
        dst := S.stateId ⟨.l0, corridorPbOut CD j, s2, tau, orient.gb2 gT gM, pR⟩
        kind := .a3Ear2 none
        faceIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1.toArray
        bndIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).2.toArray
        padIdxs := #[]
        piAngleNum := -2 * S.pEar2Num orient gT gM
        extraConst := a3Ear2UnfactoredExtraConst cert tau gT gM nc1 nc2
        cXb0 := false
        pbIn := false }
    edge_mem := hEdgeMem
    directFaces := CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF
    directFaces_idx := by simpa using hal.1
    directBnds := fanB
    directBnds_idx := by simpa using hal.2
    directPads := []
    directPads_idx := rfl
    blockFaces := []
    blockBnds := []
    blockConst := 0
    blockWitness := .plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
    block_bound := by simp [K4EdgeBlockWitness.weight] }

noncomputable def k4TraceA3DoubleFc6
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R)
    (orient : K4Ear2Orient) (sT sM : Fin D.m) (gT gM : Nat) (hgT : 1 ≤ gT)
    (f1 f2 s1f s2f s3f : D.Face) (fanF : List D.Face) (fanB : List (Fin cert.B0))
    (hst : CD.step j = .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB)
    (fc6Idx : Nat)
    (hfc : S.fc6IdxOf (CD.core_sig j) (CD.core_sig (finRotate CD.R j)) orient gT gM
      (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))) =
      some fc6Idx) :
    K4CycleEdgeTrace D cert E P O :=
  have hOracleValid : K4OracleValid cert O.faceVal O.bndVal O.padVal := O.toOracleValid hT.1
  let s1 := CD.core_sig j
  let s2 := CD.core_sig (finRotate CD.R j)
  let tau := P.tauOf (CD.deepRight j)
  let pL := cutPairAt E (CD.stepStartPos j)
  let pR := cutPairAt E (CD.coreStartPos (finRotate CD.R j))
  have hMaxC2 : cert.maxC2 = true := by
    cases hc : cert.maxC2 with
    | true => rfl
    | false =>
      exfalso
      have h0 : CD.c2Count = 0 := hGuards.c2_zero hc
      have hpos : 0 < CD.c2Count := by
        rw [← CD.doublePocket_count_eq]
        exact List.length_pos_of_mem (List.mem_filter.mpr
          ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩)
      omega
  have hlenOk : fanB.length = gT + gM := by
    have h := CD.step_len_ok j
    simpa [hst] using h
  let ck := fanB.map fun i => blockCutKind (E.blocks i)
  let cb := fanB.map fun i => E.cutBit i
  have hckLen : ck.length = gT + gM := by simp [ck, hlenOk]
  have hcbLen : cb.length = gT + gM := by simp [cb, hlenOk]
  have hnd : fanB.Nodup := by
    have := corridorStepNodup CD j; rwa [hst] at this
  let nc1 := corridorNc1Of E fanB
  let nc2 := corridorNc2Of E fanB
  have hC2Spec := hComplete.a3_ear2_complete hMaxC2 (corridorPbOut CD j) s1 s2 tau orient gT gM
    ck cb pL pR hgT (P.tau_lt _ (CD.deepRight_mem j)).2.1 hckLen hcbLen
    (corridorEar1Le CD _ hnd) (corridorQuad2Le CD _ hnd)
  have hal :
      ((CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF).map O.faceIdxOf) =
        (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1 ∧
      fanB.map O.bndIdxOf = (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).2 := by
    have h := hAlign.step_slots_eq j
    dsimp only at h
    rw [hst] at h
    exact h
  let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
  let bIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).2
  let c1At (t : Nat) : Nat := ((ck.take (t + 1)).filter (· == .ear1)).length
  let c2At (t : Nat) : Nat := ((ck.take (t + 1)).filter (· == .quad2)).length
  let bitAt (t : Nat) : Bool := if t < cb.length then cb.getD t false else pR.2
  let stateAt (t : Nat) : Nat :=
    fc6StateIdx cert.e1 cert.e2 (bitAt t) (bitAt (t + 1)) (c1At t) (c2At t)
  let weightAt (t : Nat) : Int :=
    cert.bndBounds.getD (bIdxs.getD t 0) 0 - (ck.getD t .ord).mPen cert
  have hC2Some :
      fc6Idx < cert.fc6Certs.size ∧
      ({ src := S.stateId ⟨.l2, corridorPbOut CD j, s1, tau, orient.ga1 gT gM, pL⟩
         dst := S.stateId ⟨.l0, corridorPbOut CD j, s2, tau, orient.gb2 gT gM, pR⟩
         kind := .a3Ear2 (some fc6Idx)
         faceIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1.toArray
         bndIdxs := #[]
         padIdxs := #[]
         piAngleNum := -2 * S.pEar2Num orient gT gM
         extraConst := a3Ear2FactoredExtraConst cert tau gT gM
         cXb0 := false
         pbIn := false } ∈ cert.edges.toList) ∧
      ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty) ∧
      fc.stepLayers.size = gT + gM - 1 ∧
      (stateAt 0, weightAt 0) ∈ fc.initWeights.toList ∧
      fc.halfNeg < weightAt 0 ∧
      (∀ (t : Nat), t < gT + gM - 1 →
        (stateAt t, stateAt (t + 1), weightAt (t + 1)) ∈
          (fc.stepLayers.getD t #[]).toList ∧
        fc.halfNeg < weightAt (t + 1)) := by
    dsimp only at hC2Spec
    rw [hfc] at hC2Spec
    exact hC2Spec
  have hFcLt : fc6Idx < cert.fc6Certs.size := hC2Some.1
  have hFcSp := hC2Some.2
  let cw : K4FactoredC6PathWitness fc :=
    { hNonempty := hFcSp.2.1
      s0 := stateAt 0
      w0 := weightAt 0
      sEnd := stateAt (gT + gM - 1)
      steps := (List.range (gT + gM - 1)).map fun t =>
        (stateAt t, stateAt (t + 1), weightAt (t + 1))
      hInit := hFcSp.2.2.2.1
      hw0 := hFcSp.2.2.2.2.1
      hLen := by simp [hFcSp.2.2.1]
      hMem := fun t ht => by
        have htLt : t < gT + gM - 1 := by simpa using ht
        simpa [htLt] using hFcSp.2.2.2.2.2 t htLt
      hWalk := by
        have hw := foldl_consecutive_chain stateAt (fun t => weightAt (t + 1))
          (gT + gM - 1) 0
        simpa [Nat.zero_add] using hw }
  let blkConst : Int := -((nc1 : Int) * cert.M + (nc2 : Int) * cert.Me2)
  have hcwWeight : cw.weight =
      (fanB.map fun i => cert.bndBounds.getD (O.bndIdxOf i) 0).sum + blkConst := by
    have hsumRange : weightAt 0 +
        ((List.range (gT + gM - 1)).map fun t => weightAt (t + 1)).sum =
        ((List.range (gT + gM)).map weightAt).sum := by
      have heq : gT + gM = 1 + (gT + gM - 1) := by omega
      conv_rhs => rw [heq, List.range_add, List.map_append, List.sum_append]
      simp [List.range_one, List.map_map, Function.comp_def, Nat.add_comm]
    have hpenSum : ((List.range (gT + gM)).map fun t => (ck.getD t .ord).mPen cert).sum =
        (nc1 : Int) * cert.M + (nc2 : Int) * cert.Me2 := by
      have hmapCk : ((List.range (gT + gM)).map fun t => (ck.getD t .ord).mPen cert) =
          ck.map (K4CutKind.mPen cert) := by
        apply List.ext_getElem (by simp [hckLen])
        intro t ht1 ht2
        have htLt : t < ck.length := by simpa [hckLen] using ht1
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ htLt]
      rw [hmapCk]
      have haux : ∀ l : List K4CutKind,
          (l.map (K4CutKind.mPen cert)).sum =
            ((l.filter (· == .ear1)).length : Int) * cert.M +
            ((l.filter (· == .quad2)).length : Int) * cert.Me2 := by
        intro l; induction l with
        | nil => simp
        | cons k ks ih =>
          cases k <;> simp [K4CutKind.mPen, ih] <;> ring
      exact haux ck
    have hbndSum : ((List.range (gT + gM)).map fun t =>
        cert.bndBounds.getD (bIdxs.getD t 0) 0) =
        fanB.map fun i => cert.bndBounds.getD (O.bndIdxOf i) 0 := by
      apply List.ext_getElem (by simp [hlenOk])
      intro t ht1 ht2
      have htLt : t < fanB.length := by simpa [hlenOk] using ht1
      have hbEq : bIdxs = fanB.map O.bndIdxOf := hal.2.symm
      have htB : t < bIdxs.length := by rw [hbEq, List.length_map]; exact htLt
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ htB]
      simp [hbEq]
    unfold K4FactoredC6PathWitness.weight
    dsimp only [cw, blkConst]
    rw [List.map_map, show (fun x => (x : Nat × Nat × Int).2.2) ∘
        (fun t => (stateAt t, stateAt (t + 1), weightAt (t + 1))) =
        fun t => weightAt (t + 1) by rfl, hsumRange]
    have hsplitW : ((List.range (gT + gM)).map weightAt).sum =
        ((List.range (gT + gM)).map fun t => cert.bndBounds.getD (bIdxs.getD t 0) 0).sum -
        ((List.range (gT + gM)).map fun t => (ck.getD t .ord).mPen cert).sum :=
      list_map_sub_int _ _ _
    rw [hsplitW, hbndSum, hpenSum]
    ring
  { edge :=
      { src := S.stateId ⟨.l2, corridorPbOut CD j, s1, tau, orient.ga1 gT gM, pL⟩
        dst := S.stateId ⟨.l0, corridorPbOut CD j, s2, tau, orient.gb2 gT gM, pR⟩
        kind := .a3Ear2 (some fc6Idx)
        faceIdxs := (S.a3Ear2Slots s1 s2 tau orient gT gM ck pL pR).1.toArray
        bndIdxs := #[]
        padIdxs := #[]
        piAngleNum := -2 * S.pEar2Num orient gT gM
        extraConst := a3Ear2FactoredExtraConst cert tau gT gM
        cXb0 := false
        pbIn := false }
    edge_mem := hFcSp.1
    directFaces := CD.dssFace j :: f1 :: f2 :: s1f :: s2f :: s3f :: fanF
    directFaces_idx := by simpa using hal.1
    directBnds := []
    directBnds_idx := rfl
    directPads := []
    directPads_idx := rfl
    blockFaces := []
    blockBnds := fanB
    blockConst := blkConst
    blockWitness := .fc6 hFcLt cw
    block_bound := by
      simp only [List.map_nil, List.sum_nil, zero_add, K4EdgeBlockWitness.weight, hcwWeight,
        Int.cast_add, add_div]
      have hle : (fanB.map fun i => O.bndVal (O.bndIdxOf i)).sum ≤
          ((fanB.map fun i => cert.bndBounds.getD (O.bndIdxOf i) 0).sum : ℝ) /
            (DiskCovering.N30.Lower.Exact.FixedInterval.S : ℝ) := by
        rw [← list_sum_int_div_S, List.map_map]
        refine list_map_sum_le_real fanB _ _ fun i _ =>
          hOracleValid.bnd_le (O.bndIdxOf i) (O.bndIdx_lt i)
      linarith only [hle] }

noncomputable def k4TraceA3
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) : K4CycleEdgeTrace D cert E P O :=
  match hst : CD.step j with
  | .directSSO fSso =>
      k4TraceA3Direct hComplete CD hAlign j fSso hst
  | .singlePocket tip tipSig fSss fSsoL fSsoR fanF fanB fanP =>
      k4TraceA3Single hComplete CD hGuards hAlign j tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
  | .doublePocket orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB =>
      match hfc : S.fc6IdxOf (CD.core_sig j) (CD.core_sig (finRotate CD.R j)) orient gT gM
          (cutPairAt E (CD.stepStartPos j)) (cutPairAt E (CD.coreStartPos (finRotate CD.R j))) with
      | none =>
          k4TraceA3DoubleNone hComplete CD hGuards hAlign j orient sT sM gT gM hgT
            f1 f2 s1f s2f s3f fanF fanB hst hfc
      | some fc6Idx =>
          k4TraceA3DoubleFc6 hT hComplete CD hGuards hAlign j orient sT sM gT gM hgT
            f1 f2 s1f s2f s3f fanF fanB hst fc6Idx hfc

/-! #### Fast O(1) Projection Lemmas on `k4TraceA1`, `k4TraceA2`, `k4TraceA3` -/

theorem k4TraceA2_src_dst
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) :
    (k4TraceA2 hT hComplete CD hAlign j).edge.src =
      (k4TraceA1 hComplete CD hAlign j).edge.dst ∧
    (k4TraceA2 hT hComplete CD hAlign j).edge.dst =
      S.stateId ⟨.l2, corridorPbOut CD j, CD.core_sig j, P.tauOf (CD.deepRight j),
        CD.gbNext j, cutPairAt E (CD.stepStartPos j)⟩ := by
  constructor
  · unfold k4TraceA1 k4TraceA2; dsimp only; split_ifs <;> rfl
  · unfold k4TraceA2; dsimp only
    split_ifs with h0 h1
    · have hlr : CD.deepLeft j = CD.deepRight j := by
        have hlen1 : (CD.ddsVerts j).length = 1 := by rw [CD.ddsVerts_len j, h0]
        cases hvL : CD.ddsVerts j with
        | nil => simp [hvL] at hlen1
        | cons w rest =>
          cases rest with
          | cons _ _ => simp [hvL] at hlen1
          | nil =>
            have hh := CD.ddsVerts_head j; have hl := CD.ddsVerts_last j
            rw [hvL] at hh hl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
            exact hh.symm.trans hl
      have hisEmp : (CD.ddsChain j).isEmpty = true :=
        List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0)
      simp [corridorPbOut, hisEmp, hlr]
    · have hisEmp : (CD.ddsChain j).isEmpty = false := by
        cases hc : CD.ddsChain j with | nil => simp [hc] at h1 | cons _ _ => rfl
      simp [corridorPbOut, hisEmp]
    · have hisEmp : (CD.ddsChain j).isEmpty = false := by
        cases hc : CD.ddsChain j with | nil => simp [hc] at h0 | cons _ _ => rfl
      simp [k4TraceA2Psi, corridorPbOut, hisEmp]

theorem k4TraceA2_contents
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) :
    (k4TraceA2 hT hComplete CD hAlign j).directFaces ++
        (k4TraceA2 hT hComplete CD hAlign j).blockFaces = CD.ddsChain j ∧
    (k4TraceA2 hT hComplete CD hAlign j).directBnds ++
        (k4TraceA2 hT hComplete CD hAlign j).blockBnds = [] ∧
    (k4TraceA2 hT hComplete CD hAlign j).directPads = [] ∧
    (k4TraceA2 hT hComplete CD hAlign j).edge.piAngleNum = 0 ∧
    (k4TraceA2 hT hComplete CD hAlign j).edge.cXb0 = (CD.ddsChain j).isEmpty ∧
    ((k4TraceA2 hT hComplete CD hAlign j).edge.cXb0 = true →
      (k4TraceA2 hT hComplete CD hAlign j).edge.pbIn = corridorPbIn CD j) := by
  unfold k4TraceA2; dsimp only
  split_ifs with h0 h1
  · refine ⟨by simp [List.eq_nil_of_length_eq_zero h0], rfl, rfl, rfl,
      by simp [List.eq_nil_of_length_eq_zero h0], fun _ => rfl⟩
  · have hne : (CD.ddsChain j).isEmpty = false := by
      cases hc : CD.ddsChain j with | nil => simp [hc] at h1 | cons _ _ => rfl
    exact ⟨by simp, rfl, rfl, rfl, hne.symm, fun h => by cases h⟩
  · have hne : (CD.ddsChain j).isEmpty = false := by
      cases hc : CD.ddsChain j with | nil => simp [hc] at h0 | cons _ _ => rfl
    exact ⟨by simp [k4TraceA2Psi], rfl, rfl, rfl, hne.symm, fun h => by cases h⟩

theorem k4TraceA2_const
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) :
    (k4TraceA2 hT hComplete CD hAlign j).edge.extraConst +
        (k4TraceA2 hT hComplete CD hAlign j).blockConst =
      -((CD.ddsChain j).length : Int) * cert.Cs - corridorA2Ysum P CD j := by
  unfold k4TraceA2 corridorA2Ysum; dsimp only
  split_ifs with h0 h1
  · simp [h0]
  · simp only [a2Xb1ExtraConst, h1, List.range_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.zero_lt_one, ↓reduceDIte, Nat.cast_one]
    have hhead : (CD.ddsVerts j)[0]'(by rw [CD.ddsVerts_len j, h1]; omega) = CD.deepLeft j := by
      have hh := CD.ddsVerts_head j
      rw [List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j, h1]; omega)] at hh
      exact Option.some.inj hh
    have hlast : (CD.ddsVerts j)[1]'(by rw [CD.ddsVerts_len j, h1]; omega) = CD.deepRight j := by
      have hl := CD.ddsVerts_last j
      rw [List.getLast?_eq_getElem?,
        show (CD.ddsVerts j).length - 1 = 1 by rw [CD.ddsVerts_len j, h1],
        List.getElem?_eq_getElem (by rw [CD.ddsVerts_len j, h1]; omega)] at hl
      exact Option.some.inj hl
    rw [hhead, hlast]; ring
  · dsimp only [k4TraceA2Psi]
    rw [zero_add]
    have hcongr : ((List.range (CD.ddsChain j).length).map fun r =>
        -(cert.Cs +
          cert.Y.getD (if hr : r < (CD.ddsVerts j).length then P.tauOf ((CD.ddsVerts j)[r]'hr) else 0) 0 +
          cert.Y.getD (if hr : r + 1 < (CD.ddsVerts j).length then P.tauOf ((CD.ddsVerts j)[r + 1]'hr) else 0) 0)) =
        (List.range (CD.ddsChain j).length).map fun r =>
          -cert.Cs -
          (if hr : r < (CD.ddsChain j).length then
            cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))) 0 +
            cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))) 0
          else 0) := by
      apply List.map_congr_left
      intro r hr
      have hrm : r < (CD.ddsChain j).length := List.mem_range.mp hr
      have hr0 : r < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
      have hr1 : r + 1 < (CD.ddsVerts j).length := by rw [CD.ddsVerts_len j]; omega
      simp only [hrm, hr0, hr1, ↓reduceDIte]
      ring
    rw [hcongr, list_map_sub_int]
    congr 1
    rw [list_range_map_const_sum]
    ring

theorem k4TraceA3_src_dst
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) :
    (k4TraceA3 hT hComplete CD hGuards hAlign j).edge.src =
      S.stateId ⟨.l2, corridorPbOut CD j, CD.core_sig j, P.tauOf (CD.deepRight j),
        CD.gbNext j, cutPairAt E (CD.stepStartPos j)⟩ ∧
    (k4TraceA3 hT hComplete CD hGuards hAlign j).edge.dst =
      (k4TraceA1 hComplete CD hAlign (finRotate CD.R j)).edge.src := by
  have hpb : corridorPbOut CD j = corridorPbIn CD (finRotate CD.R j) := by
    simp only [corridorPbOut, corridorPbIn, Equiv.symm_apply_apply]
  have htau : P.tauOf (CD.deepRight j) = P.tauOf (CD.deepLeft (finRotate CD.R j)) :=
    congrArg P.tauOf (CD.deep_chained j)
  have hgbP : (CD.step j).gbToNext cert.a (CD.core_sig j) = CD.gbPrev (finRotate CD.R j) := by
    simp only [K4CorridorDecomp.gbPrev, Equiv.symm_apply_apply]
  unfold k4TraceA3 k4TraceA1 K4CorridorDecomp.gbNext
  split
  · rename_i fSso hst
    have hstep0 := coreStartPos_next CD j
    rw [hst] at hstep0 hgbP
    simp only [K4CorridorStep.fanBnds, List.length_nil, Function.iterate_zero, id_eq] at hstep0
    refine ⟨by simp only [k4TraceA3Direct, hst, K4CorridorStep.gbFromPrev], ?_⟩
    simp only [k4TraceA3Direct, hpb, htau, ← hgbP, K4CorridorStep.gbToNext, hstep0]
  · rename_i tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
    rw [hst] at hgbP
    refine ⟨by simp only [k4TraceA3Single, hst, K4CorridorStep.gbFromPrev], ?_⟩
    simp only [k4TraceA3Single, hpb, htau, ← hgbP, K4CorridorStep.gbToNext]
  · rename_i orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB hst
    rw [hst] at hgbP
    split
    · refine ⟨by simp only [k4TraceA3DoubleNone, hst, K4CorridorStep.gbFromPrev], ?_⟩
      simp only [k4TraceA3DoubleNone, hpb, htau, ← hgbP, K4CorridorStep.gbToNext]
    · refine ⟨by simp only [k4TraceA3DoubleFc6, hst, K4CorridorStep.gbFromPrev], ?_⟩
      simp only [k4TraceA3DoubleFc6, hpb, htau, ← hgbP, K4CorridorStep.gbToNext]

theorem k4TraceA3_contents
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) :
    (k4TraceA3 hT hComplete CD hGuards hAlign j).directFaces ++
        (k4TraceA3 hT hComplete CD hGuards hAlign j).blockFaces =
      CD.dssFace j :: (CD.step j).nonDssFaces ∧
    (k4TraceA3 hT hComplete CD hGuards hAlign j).directBnds ++
        (k4TraceA3 hT hComplete CD hGuards hAlign j).blockBnds = (CD.step j).fanBnds ∧
    (k4TraceA3 hT hComplete CD hGuards hAlign j).directPads = (CD.step j).fanPads ∧
    ((k4TraceA3 hT hComplete CD hGuards hAlign j).edge.piAngleNum : ℝ) / (cert.den : ℝ) =
      -2 * (((CD.step j).shellSites).map P.pShell).sum ∧
    (k4TraceA3 hT hComplete CD hGuards hAlign j).edge.cXb0 = false := by
  have hps := hAlign.pShell_step_eq j
  unfold k4TraceA3
  split
  · rename_i fSso hst
    simp only [hst]
    exact ⟨rfl, rfl, rfl, by simp [k4TraceA3Direct, K4CorridorStep.shellSites], rfl⟩
  · rename_i tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
    rw [hst] at hps
    simp only [hst]
    refine ⟨by simp [k4TraceA3Single, K4CorridorStep.nonDssFaces],
      by simp [k4TraceA3Single, K4CorridorStep.fanBnds], rfl, ?_, rfl⟩
    simp only [k4TraceA3Single, K4CorridorStep.shellSites, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hps]
    push_cast; ring
  · rename_i orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB hst
    rw [hst] at hps
    simp only [hst]
    split
    · refine ⟨by simp [k4TraceA3DoubleNone, K4CorridorStep.nonDssFaces],
        by simp [k4TraceA3DoubleNone, K4CorridorStep.fanBnds], rfl, ?_, rfl⟩
      simp only [k4TraceA3DoubleNone, K4CorridorStep.shellSites, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hps]
      push_cast; ring
    · refine ⟨by simp [k4TraceA3DoubleFc6, K4CorridorStep.nonDssFaces],
        by simp [k4TraceA3DoubleFc6, K4CorridorStep.fanBnds], rfl, ?_, rfl⟩
      simp only [k4TraceA3DoubleFc6, K4CorridorStep.shellSites, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hps]
      push_cast; ring

theorem k4TraceA3_const
    {D : RadialStrictVoronoiCover 30 radius} (hT : ResidualTarget D) {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P} {S : K4AutomatonSchema}
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (j : Fin CD.R) :
    (k4TraceA3 hT hComplete CD hGuards hAlign j).edge.extraConst +
        (k4TraceA3 hT hComplete CD hGuards hAlign j).blockConst =
      (if (CD.step j).isSinglePocket then cert.lamEar else 0) +
      (corridorTrigStep CD j : Int) * cert.lamG -
      (cert.X.getD (P.tauOf (CD.deepRight j)) 0 +
       ((CD.step j).shellSites.length : Int) * cert.A +
       ((CD.step j).fanBnds.length : Int) * cert.Bp +
       ((CD.step j).fanPads.length : Int) * cert.Leaf +
       corridorMCostA3 P S CD j +
       (corridorNc2Of E (CD.step j).fanBnds : Int) * cert.Me2 +
       (if (CD.step j).isDoublePocket then cert.M2 else 0)) := by
  have hlenOk := CD.step_len_ok j
  unfold k4TraceA3 corridorTrigStep corridorMCostA3
  split
  · rename_i fSso hst
    simp only [hst]
    simp [k4TraceA3Direct, K4CorridorStep.isSinglePocket, K4CorridorStep.isDoublePocket,
      K4CorridorStep.triggersG, K4CorridorStep.shellSites, K4CorridorStep.fanBnds,
      K4CorridorStep.fanPads, a3ExtraConst, corridorNc2Of]
  · rename_i tip tipSig fSss fSsoL fSsoR fanF fanB fanP hst
    rw [hst] at hlenOk
    simp only [hst]
    simp only [k4TraceA3Single, K4CorridorStep.isSinglePocket, K4CorridorStep.isDoublePocket,
      K4CorridorStep.triggersG, K4CorridorStep.shellSites, K4CorridorStep.fanBnds,
      K4CorridorStep.fanPads, a3EarExtraConst, List.length_singleton, hlenOk.1, hlenOk.2.1,
      ↓reduceIte, Bool.false_eq_true, add_zero, Nat.cast_one, one_mul]
    by_cases htg : 0 < cert.gThrPrice ∧ cert.gThrPrice ≤ tipSig.fanBlocks
    · simp [htg.1, htg.2]
    · have hb : (decide (0 < cert.gThrPrice) && decide (cert.gThrPrice ≤ tipSig.fanBlocks)) = false := by
        by_cases h1 : 0 < cert.gThrPrice
        · have h2 : ¬(cert.gThrPrice ≤ tipSig.fanBlocks) := fun h => htg ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      simp [hb, htg]
  · rename_i orient sT sM gT gM hgT f1 f2 s1f s2f s3f fanF fanB hst
    rw [hst] at hlenOk
    simp only [hst]
    split
    · simp only [k4TraceA3DoubleNone, K4CorridorStep.isSinglePocket, K4CorridorStep.isDoublePocket,
        K4CorridorStep.triggersG, K4CorridorStep.shellSites, K4CorridorStep.fanBnds,
        K4CorridorStep.fanPads, a3Ear2UnfactoredExtraConst, List.length_cons, List.length_nil,
        hlenOk, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero, Nat.cast_zero, zero_mul]
      by_cases htg : 0 < cert.gThrPrice ∧ (cert.gThrPrice ≤ gT ∨ cert.gThrPrice ≤ gM)
      · simp [htg]
      · have hb : (decide (0 < cert.gThrPrice) &&
            (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = false := by
          by_cases h1 : 0 < cert.gThrPrice
          · have h2 : ¬(cert.gThrPrice ≤ gT) ∧ ¬(cert.gThrPrice ≤ gM) := by
              constructor <;> intro h <;> exact htg ⟨h1, by tauto⟩
            simp [h1, h2.1, h2.2]
          · simp [h1]
        simp [htg, hb]
    · simp only [k4TraceA3DoubleFc6, K4CorridorStep.isSinglePocket, K4CorridorStep.isDoublePocket,
        K4CorridorStep.triggersG, K4CorridorStep.shellSites, K4CorridorStep.fanBnds,
        K4CorridorStep.fanPads, a3Ear2FactoredExtraConst, List.length_cons, List.length_nil,
        hlenOk, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero, Nat.cast_zero, zero_mul]
      by_cases htg : 0 < cert.gThrPrice ∧ (cert.gThrPrice ≤ gT ∨ cert.gThrPrice ≤ gM)
      · simp [htg]; ring
      · have hb : (decide (0 < cert.gThrPrice) &&
            (decide (cert.gThrPrice ≤ gT) || decide (cert.gThrPrice ≤ gM))) = false := by
          by_cases h1 : 0 < cert.gThrPrice
          · have h2 : ¬(cert.gThrPrice ≤ gT) ∧ ¬(cert.gThrPrice ≤ gM) := by
              constructor <;> intro h <;> exact htg ⟨h1, by tauto⟩
            simp [h1, h2.1, h2.2]
          · simp [h1]
        simp [htg, hb]; ring

/-- **Master Corridor Binding Theorem (`k4CorridorBinding_of_excised`)**:
walks the cyclic `B0` surviving boundary blocks of `E` in CCW order around the
`R`-step core shell ring of `CD`, maps every transition (`A1`, `A2 (xb=0,1)`,
`A2_psi` with explicit `K4PsiPathWitness`, `A3`, `A3_ear`, and `A3_ear2` in both
unfactored and factored-`C6` `K4FactoredC6PathWitness` modes) to its exact legal
edge in `cert.edges`, proves `cycle_closed`, `faces_perm`, `bnds_perm`,
`pads_perm`, `shell_angle_sum`, cyclic `(n_2, n_3)` dual slack, and exact
18-multiplier `const_balance`, returning a genuine `K4CorridorBinding D cert`. -/
noncomputable def k4CorridorBinding_of_excised
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (hNotExcl : ∀ ct, hAlign.coreAlign.coreTupleOpt = some ct → ct ∉ cert.exclCoreTuples) :
    K4CorridorBinding D cert := by
  have hG := checkK4Slice_full_guards hchk
  -- 1. Resolve unique `mTau` anchor if `cert.mTau = true`
  let mTauData : Option (Fin CD.R × Bool) :=
    if hm : cert.mTau = true then
      let hex := exists_unique_mTau_anchor hchk CD hm
      some (hex.choose, hex.choose_spec.choose)
    else none
  let mTauAnchor : Option (Fin D.m × Bool) :=
    match mTauData with
    | some (j0, inCore) =>
        some (if inCore then CD.deepLeft j0 else CD.deepRight j0,
              inCore && (CD.ddsChain j0).isEmpty)
    | none => none
  have hAnchorSpec : cert.mTau = true →
      ∃ v isXb0, mTauAnchor = some (v, isXb0) ∧ v ∈ DeepSites D ∧
        (if isXb0 then 2 else 1) ≤ deepDssCount D v := by
    intro hm
    have hex := exists_unique_mTau_anchor hchk CD hm
    refine ⟨if hex.choose_spec.choose then CD.deepLeft hex.choose else CD.deepRight hex.choose,
      hex.choose_spec.choose && (CD.ddsChain hex.choose).isEmpty, ?_,
      hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2⟩
    simp [mTauAnchor, mTauData, hm]
  let coreBinding : K4DeepCoreBinding D cert E P O :=
    k4DeepCoreBinding_of_excised D hT hchk hMatch E P O S hComplete CD.ddd_surv
      hAlign.coreAlign mTauAnchor hAnchorSpec hNotExcl
  -- 2. Assemble the 3R-step cyclic trace list from modular builders
  let trA1 : Fin CD.R → K4CycleEdgeTrace D cert E P O := k4TraceA1 hComplete CD hAlign
  let trA2 : Fin CD.R → K4CycleEdgeTrace D cert E P O := k4TraceA2 hT hComplete CD hAlign
  let trA3 : Fin CD.R → K4CycleEdgeTrace D cert E P O :=
    k4TraceA3 hT hComplete CD hGuards hAlign
  let stepTraces : Fin CD.R → List (K4CycleEdgeTrace D cert E P O) :=
    fun j => [trA1 j, trA2 j, trA3 j]
  let traces : List (K4CycleEdgeTrace D cert E P O) :=
    (List.finRange CD.R).flatMap stepTraces
  let startState : Nat := (trA1 ⟨0, CD.hR_pos⟩).edge.src
  have hBndsPerm := corridorBndsPerm CD
  -- 3. Edge chaining & `cycle_closed`
  have hChain12 : ∀ j : Fin CD.R, (trA1 j).edge.dst = (trA2 j).edge.src :=
    fun j => (k4TraceA2_src_dst hT hComplete CD hAlign j).1.symm
  have hChain23 : ∀ j : Fin CD.R, (trA2 j).edge.dst = (trA3 j).edge.src := fun j =>
    (k4TraceA2_src_dst hT hComplete CD hAlign j).2.trans
      (k4TraceA3_src_dst hT hComplete CD hGuards hAlign j).1.symm
  have hChain31 : ∀ j : Fin CD.R, (trA3 j).edge.dst = (trA1 (finRotate CD.R j)).edge.src :=
    fun j => (k4TraceA3_src_dst hT hComplete CD hGuards hAlign j).2
  have hCycleClosed :
      (traces.map (·.edge)).foldl (fun cur e => if cur == some e.src then some e.dst else none)
        (some startState) = some startState := by
    have hmapFlat : traces.map (·.edge) =
        (List.finRange CD.R).flatMap fun j => [(trA1 j).edge, (trA2 j).edge, (trA3 j).edge] := by
      simp [traces, stepTraces, List.map_flatMap]
    rw [hmapFlat]
    exact foldl_flatMap_finRange_cycle CD.hR_pos
      (fun j => [(trA1 j).edge, (trA2 j).edge, (trA3 j).edge])
      (fun j => (trA1 j).edge.src)
      (fun j => by
        simp only [List.foldl_cons, List.foldl_nil, beq_self_eq_true, ↓reduceIte,
          hChain12 j, hChain23 j, hChain31 j])
  -- 4. `faces_perm`, `bnds_perm`, `pads_perm`
  have hFacesEq : ∀ j : Fin CD.R,
      ((stepTraces j).flatMap fun tr => tr.directFaces ++ tr.blockFaces) =
        CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces) := by
    intro j
    have hA1 : (trA1 j).directFaces ++ (trA1 j).blockFaces = CD.coreFanFaces j := by
      simp [trA1, k4TraceA1]
    have hA2 : (trA2 j).directFaces ++ (trA2 j).blockFaces = CD.ddsChain j :=
      (k4TraceA2_contents hT hComplete CD hAlign j).1
    have hA3 : (trA3 j).directFaces ++ (trA3 j).blockFaces =
        CD.dssFace j :: (CD.step j).nonDssFaces :=
      (k4TraceA3_contents hT hComplete CD hGuards hAlign j).1
    simp [stepTraces, hA1, hA2, hA3, List.append_assoc]
  have hFacesPerm :
      (traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).Perm
        (E.survivingFaces \ dddFaces D).toList := by
    have hflat : (traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces) =
        (List.finRange CD.R).flatMap fun j =>
          CD.coreFanFaces j ++ CD.ddsChain j ++ (CD.dssFace j :: (CD.step j).nonDssFaces) := by
      dsimp only [traces]
      rw [list_flatMap_flatMap]
      exact list_flatMap_congr _ _ _ fun j _ => hFacesEq j
    rw [hflat]; exact CD.faces_perm
  have hBndsEq : ∀ j : Fin CD.R,
      ((stepTraces j).flatMap fun tr => tr.directBnds ++ tr.blockBnds) =
        CD.coreFanBnds j ++ (CD.step j).fanBnds := by
    intro j
    have hA1 : (trA1 j).directBnds ++ (trA1 j).blockBnds = CD.coreFanBnds j := by
      simp [trA1, k4TraceA1]
    have hA2 : (trA2 j).directBnds ++ (trA2 j).blockBnds = [] :=
      (k4TraceA2_contents hT hComplete CD hAlign j).2.1
    have hA3 : (trA3 j).directBnds ++ (trA3 j).blockBnds = (CD.step j).fanBnds :=
      (k4TraceA3_contents hT hComplete CD hGuards hAlign j).2.1
    simp [stepTraces, hA1, hA2, hA3]
  have hBndsPermTraces :
      (traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).Perm
        (Finset.univ : Finset (Fin cert.B0)).toList := by
    have hflat : (traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds) =
        (List.finRange CD.R).flatMap fun j => CD.coreFanBnds j ++ (CD.step j).fanBnds := by
      dsimp only [traces]
      rw [list_flatMap_flatMap]
      exact list_flatMap_congr _ _ _ fun j _ => hBndsEq j
    rw [hflat]; exact hBndsPerm
  have hPadsEq : ∀ j : Fin CD.R,
      ((stepTraces j).flatMap fun tr => tr.directPads) =
        CD.coreFanPads j ++ (CD.step j).fanPads := by
    intro j
    have hA1 : (trA1 j).directPads = CD.coreFanPads j := rfl
    have hA2 : (trA2 j).directPads = [] :=
      (k4TraceA2_contents hT hComplete CD hAlign j).2.2.1
    have hA3 : (trA3 j).directPads = (CD.step j).fanPads :=
      (k4TraceA3_contents hT hComplete CD hGuards hAlign j).2.2.1
    simp [stepTraces, hA1, hA2, hA3]
  have hPadsPerm : (traces.flatMap fun tr => tr.directPads).Perm O.padBlocks.toList := by
    have hflat : (traces.flatMap fun tr => tr.directPads) =
        (List.finRange CD.R).flatMap fun j => CD.coreFanPads j ++ (CD.step j).fanPads := by
      dsimp only [traces]
      rw [list_flatMap_flatMap]
      exact list_flatMap_congr _ _ _ fun j _ => hPadsEq j
    rw [hflat, hAlign.padBlocks_eq]; exact CD.pads_perm
  -- 5. `shell_angle_sum`
  have hShellAngle :
      (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
        -2 * (∑ s ∈ E.survivingShell, (buildK4GlobalDualWeights D cert P).p s) := by
    have hStepAng : ∀ j : Fin CD.R,
        ((stepTraces j).map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
          -2 * ((CD.core j :: (CD.step j).shellSites).map P.pShell).sum := by
      intro j
      have h1 : ((trA1 j).edge.piAngleNum : ℝ) / (cert.den : ℝ) = -2 * P.pShell (CD.core j) := by
        dsimp only [trA1, k4TraceA1]
        rw [hAlign.pShell_core_eq j]
        push_cast; ring
      have h2 : ((trA2 j).edge.piAngleNum : ℝ) / (cert.den : ℝ) = 0 := by
        rw [(k4TraceA2_contents hT hComplete CD hAlign j).2.2.2.1]; simp
      have h3 : ((trA3 j).edge.piAngleNum : ℝ) / (cert.den : ℝ) =
          -2 * (((CD.step j).shellSites).map P.pShell).sum :=
        (k4TraceA3_contents hT hComplete CD hGuards hAlign j).2.2.2.1
      simp only [stepTraces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h1, h2, h3]
      ring
    have hW_p : ∀ s ∈ E.survivingShell, (buildK4GlobalDualWeights D cert P).p s = P.pShell s :=
      fun s hs => buildK4GlobalDualWeights_p_shell D cert P (Finset.mem_sdiff.mp hs).1
    rw [Finset.sum_congr rfl hW_p]
    have hsumShell :
        ((List.finRange CD.R).map fun j =>
          -2 * ((CD.core j :: (CD.step j).shellSites).map P.pShell).sum).sum =
        -2 * ∑ s ∈ E.survivingShell, P.pShell s := by
      have hmul : ∀ (l : List (Fin CD.R)) (f : Fin CD.R → ℝ),
          (l.map fun x => -2 * f x).sum = -2 * (l.map f).sum := by
        intro l f; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
      rw [hmul]
      congr 1
      have hfm : ((List.finRange CD.R).map fun j =>
          ((CD.core j :: (CD.step j).shellSites).map P.pShell).sum).sum =
          (((List.finRange CD.R).flatMap fun j => CD.core j :: (CD.step j).shellSites).map P.pShell).sum := by
        have haux : ∀ (l : List (Fin CD.R)),
            (l.map fun j => ((CD.core j :: (CD.step j).shellSites).map P.pShell).sum).sum =
            ((l.flatMap fun j => CD.core j :: (CD.step j).shellSites).map P.pShell).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append, ih]
        exact haux (List.finRange CD.R)
      rw [hfm, (CD.shell_perm.map P.pShell).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]
      rfl
    have htraceSum : (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
        ((List.finRange CD.R).map fun j =>
          ((stepTraces j).map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum).sum := by
      simp only [traces, List.map_flatMap, list_sum_flatMap]
    rw [htraceSum, List.map_congr_left fun j _ => hStepAng j]
    exact hsumShell
  -- 6. `n2_count_eq` and `n3_count_eq`
  have hA2_cXb0 : ∀ j : Fin CD.R, (trA2 j).edge.cXb0 = (CD.ddsChain j).isEmpty :=
    fun j => (k4TraceA2_contents hT hComplete CD hAlign j).2.2.2.2.1
  have hA2_pbIn : ∀ j : Fin CD.R, (trA2 j).edge.cXb0 = true → (trA2 j).edge.pbIn = corridorPbIn CD j :=
    fun j => (k4TraceA2_contents hT hComplete CD hAlign j).2.2.2.2.2
  have hA3_cXb0 : ∀ j : Fin CD.R, (trA3 j).edge.cXb0 = false :=
    fun j => (k4TraceA3_contents hT hComplete CD hGuards hAlign j).2.2.2.2
  have hN2Count : (traces.filter fun tr => tr.edge.cXb0).length =
      ∑ v ∈ DeepSites D, corridorN2Of CD v := by
    rw [show traces = (List.finRange CD.R).flatMap stepTraces from rfl, list_filter_length_flatMap]
    have hstepN2 : ∀ j : Fin CD.R,
        ((stepTraces j).filter fun tr => tr.edge.cXb0).length =
          if (CD.ddsChain j).isEmpty then 1 else 0 := by
      intro j
      simp only [stepTraces, List.filter_cons, List.filter_nil, show (trA1 j).edge.cXb0 = false from rfl,
        hA2_cXb0 j, hA3_cXb0 j, Bool.false_eq_true, ↓reduceIte]
      cases (CD.ddsChain j).isEmpty <;> simp
    rw [List.map_congr_left fun j _ => hstepN2 j, sum_finRange_eq_sum_univ]
    calc (∑ j : Fin CD.R, if (CD.ddsChain j).isEmpty = true then 1 else 0)
        = ∑ j : Fin CD.R, ∑ v ∈ DeepSites D,
            if CD.deepRight j = v ∧ (CD.ddsChain j).isEmpty = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases hxb : (CD.ddsChain j).isEmpty with
            | false => simp
            | true => simp [CD.deepRight_mem j]
      _ = ∑ v ∈ DeepSites D, ∑ j : Fin CD.R,
            if CD.deepRight j = v ∧ (CD.ddsChain j).isEmpty = true then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ DeepSites D, corridorN2Of CD v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [corridorN2Of, Finset.card_filter]
  have hN3Count : (cert.mu3Lo ≠ 0 ∨ cert.mu3Hi ≠ 0) →
      (traces.filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length =
        ∑ v ∈ DeepSites D, corridorN3Of CD v := by
    intro hmu3
    have hUseN3 : cert.useN3 = true := by
      apply hG.mu3_requires_useN3
      have h1 := hG.mu3Lo_nonneg; have h2 := hG.mu3Hi_nonneg
      rcases hmu3 with h | h <;> [left; right] <;> omega
    rw [show traces = (List.finRange CD.R).flatMap stepTraces from rfl, list_filter_length_flatMap]
    have hstepN3 : ∀ j : Fin CD.R,
        ((stepTraces j).filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length =
          if (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty then 1 else 0 := by
      intro j
      have h1 : (cert.useN3 && (trA1 j).edge.pbIn && (trA1 j).edge.cXb0) = false := by
        simp [trA1, k4TraceA1]
      have h3 : (cert.useN3 && (trA3 j).edge.pbIn && (trA3 j).edge.cXb0) = false := by
        simp [hA3_cXb0 j]
      have h2 : (cert.useN3 && (trA2 j).edge.pbIn && (trA2 j).edge.cXb0) =
          ((CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty) := by
        cases hxb : (CD.ddsChain j).isEmpty with
        | false => simp [hA2_cXb0 j, hxb]
        | true =>
          have hc : (trA2 j).edge.cXb0 = true := by rw [hA2_cXb0 j, hxb]
          rw [hc, hA2_pbIn j hc, hUseN3]
          simp [corridorPbIn, hUseN3]
      simp only [stepTraces, List.filter_cons, List.filter_nil, h1, h2, h3,
        Bool.false_eq_true, ↓reduceIte]
      cases ((CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty) <;> simp
    rw [List.map_congr_left fun j _ => hstepN3 j, sum_finRange_eq_sum_univ]
    calc (∑ j : Fin CD.R,
            if ((CD.ddsChain ((finRotate CD.R).symm j)).isEmpty && (CD.ddsChain j).isEmpty) = true
            then 1 else 0)
        = ∑ j : Fin CD.R, ∑ v ∈ DeepSites D,
            if CD.deepRight j = v ∧
              (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty = true ∧
              (CD.ddsChain j).isEmpty = true
            then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases h1 : (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty <;>
              cases h2 : (CD.ddsChain j).isEmpty <;>
              simp [CD.deepRight_mem j]
      _ = ∑ v ∈ DeepSites D, ∑ j : Fin CD.R,
            if CD.deepRight j = v ∧
              (CD.ddsChain ((finRotate CD.R).symm j)).isEmpty = true ∧
              (CD.ddsChain j).isEmpty = true
            then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ DeepSites D, corridorN3Of CD v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [corridorN3Of, Finset.card_filter]
  -- 7. Fan-trigger count `nTrig` and `trig_count_guard`
  let nTrig : ℕ :=
    ((List.finRange CD.R).map fun j => corridorTrigCore CD j + corridorTrigStep CD j).sum
  have hTrigGuard : 0 < cert.gThrPrice → 1 ≤ nTrig := by
    intro hgPos
    obtain ⟨j, hj⟩ := CD.gThr_surv hgPos
    have hpos : 1 ≤ corridorTrigCore CD j + corridorTrigStep CD j := by
      rcases hj with hc | hs
      · have : corridorTrigCore CD j = 1 := by simp [corridorTrigCore, hgPos, hc]
        omega
      · have : corridorTrigStep CD j = 1 := by simp [corridorTrigStep, hs]
        omega
    have hle : corridorTrigCore CD j + corridorTrigStep CD j ≤ nTrig := by
      change corridorTrigCore CD j + corridorTrigStep CD j ≤
        ((List.finRange CD.R).map fun j' => corridorTrigCore CD j' + corridorTrigStep CD j').sum
      rw [sum_finRange_eq_sum_univ]
      exact Finset.single_le_sum (f := fun j' => corridorTrigCore CD j' + corridorTrigStep CD j')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  -- 8. Exact 18-multiplier integer `const_balance`
  have hConstBalance :
      (traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum =
        -((cert.K : Int) * cert.A +
          (cert.B0 : Int) * cert.Bp +
          (2 * (cert.d : Int) - 2 - ((dddFaces D).card : Int)) * cert.Cs +
          coreBinding.mBudget +
          (cert.a : Int) * cert.Leaf +
          (cert.e2 : Int) * cert.Me2 +
          (if cert.maxC2 then (CD.c2Count : Int) * cert.M2 else 0) +
          ∑ v ∈ DeepSites D,
            ((deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 +
             2 * (deepBranchCount D v : Int) * cert.Y.getD (P.tauOf v) 0)) +
        (CD.sCount : Int) * cert.lamEar +
        (nTrig : Int) * cert.lamG := by
    have hC_A1 (j : Fin CD.R) :
        (trA1 j).edge.extraConst + (trA1 j).blockConst =
          (corridorTrigCore CD j : Int) * cert.lamG -
            (cert.A + ((CD.coreFanBnds j).length : Int) * cert.Bp +
             ((CD.coreFanPads j).length : Int) * cert.Leaf +
             corridorMCostA1 P S CD j + (corridorNc2Of E (CD.coreFanBnds j) : Int) * cert.Me2) := by
      dsimp only [trA1, k4TraceA1, a1ExtraConst, corridorTrigCore, corridorMCostA1]
      rw [CD.coreFanBnds_len j, CD.coreFanPads_len j]
      by_cases htg : (decide (0 < cert.gThrPrice) && decide (cert.gThrPrice ≤ (CD.core_sig j).fanBlocks)) = true
      · simp [htg]
      · have hf : (decide (0 < cert.gThrPrice) && decide (cert.gThrPrice ≤ (CD.core_sig j).fanBlocks)) = false :=
          Bool.eq_false_iff.mpr htg
        simp [hf]
    have hC_A2 (j : Fin CD.R) := k4TraceA2_const hT hComplete CD hAlign j
    have hC_A3 (j : Fin CD.R) := k4TraceA3_const hT hComplete CD hGuards hAlign j
    -- (a) Shell sites = `cert.K`
    have hSumK : ((List.finRange CD.R).map fun j =>
        (1 + ((CD.step j).shellSites.length : Int))).sum = (cert.K : Int) := by
      have hNat : ((List.finRange CD.R).map fun j => 1 + (CD.step j).shellSites.length).sum =
          cert.K := by
        have hlen := CD.shell_perm.length_eq
        rw [flatMap_length_eq_sum_map, Finset.length_toList] at hlen
        have hSurvCard : E.survivingShell.card = cert.K := by
          have hsub : E.excisedLeafSites ⊆ ShellSites D := by
            intro x hx; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
            exact E.leaves_subset_shell i hi
          have hLeafCard : E.excisedLeafSites.card = cert.a := by
            rw [K4ExcisedComplex.excisedLeafSites, Finset.card_biUnion E.leaves_disjoint]
            have h1 : ∀ i : Fin cert.B0, (E.blocks i).excisedLeaves.card =
                if isLeafBlock (E.blocks i) then 1 else 0 := by
              intro i; cases E.blocks i <;> simp [K4ExcisionBlock.excisedLeaves, isLeafBlock]
            rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.card_filter]
            exact CD.leaf_blocks_count
          have hdisj : Disjoint E.survivingShell E.excisedLeafSites := disjoint_sdiff_self_left
          have hunion : E.survivingShell ∪ E.excisedLeafSites = ShellSites D :=
            Finset.sdiff_union_of_subset hsub
          have hs := Finset.card_union_of_disjoint hdisj
          rw [hunion, ShellSites_card, hMatch.K_eq, hLeafCard] at hs
          omega
        rw [hSurvCard] at hlen
        simpa [Nat.add_comm] using hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => (1 + ((CD.step j).shellSites.length : Int))).sum =
          ((l.map fun j => 1 + (CD.step j).shellSites.length).sum : Int) := by
        intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    -- (b) Boundary blocks = `cert.B0`
    have hSumB0 : ((List.finRange CD.R).map fun j =>
        (((CD.coreFanBnds j).length : Int) + ((CD.step j).fanBnds.length : Int))).sum =
        (cert.B0 : Int) := by
      have hNat : ((List.finRange CD.R).map fun j =>
          (CD.coreFanBnds j).length + (CD.step j).fanBnds.length).sum = cert.B0 := by
        have hlen := hBndsPerm.length_eq
        rw [flatMap_length_eq_sum_map, Finset.length_toList, Finset.card_univ, Fintype.card_fin] at hlen
        simpa [List.length_append] using hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => (((CD.coreFanBnds j).length : Int) + ((CD.step j).fanBnds.length : Int))).sum =
          ((l.map fun j => (CD.coreFanBnds j).length + (CD.step j).fanBnds.length).sum : Int) := by
        intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    -- (c) Pads / leaves = `cert.a`
    have hSumA : ((List.finRange CD.R).map fun j =>
        (((CD.coreFanPads j).length : Int) + ((CD.step j).fanPads.length : Int))).sum =
        (cert.a : Int) := by
      have hNat : ((List.finRange CD.R).map fun j =>
          (CD.coreFanPads j).length + (CD.step j).fanPads.length).sum = cert.a := by
        have hlen := CD.pads_perm.length_eq
        rw [flatMap_length_eq_sum_map, Finset.length_toList, CD.leaf_blocks_count] at hlen
        simpa [List.length_append] using hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => (((CD.coreFanPads j).length : Int) + ((CD.step j).fanPads.length : Int))).sum =
          ((l.map fun j => (CD.coreFanPads j).length + (CD.step j).fanPads.length).sum : Int) := by
        intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    -- (d) Quad caps = `cert.e2`
    have hSumE2 : ((List.finRange CD.R).map fun j =>
        ((corridorNc2Of E (CD.coreFanBnds j) : Int) + (corridorNc2Of E (CD.step j).fanBnds : Int))).sum =
        (cert.e2 : Int) := by
      have hnc2Eq : ∀ l : List (Fin cert.B0),
          corridorNc2Of E l = (l.filter fun i => isQuadBlock (E.blocks i)).length := by
        intro l; unfold corridorNc2Of
        rw [List.filter_map, List.length_map]; congr 1
        apply List.filter_congr; intro i _; dsimp only [Function.comp_apply]; cases E.blocks i <;> rfl
      have hNat : ((List.finRange CD.R).map fun j =>
          corridorNc2Of E (CD.coreFanBnds j) + corridorNc2Of E (CD.step j).fanBnds).sum = cert.e2 := by
        have h1 := finset_filter_card_of_perm_list _ Finset.univ
          (fun i => isQuadBlock (E.blocks i)) hBndsPerm
        rw [CD.quad2_blocks_count, list_filter_length_flatMap] at h1
        simpa [hnc2Eq, List.filter_append] using h1
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => ((corridorNc2Of E (CD.coreFanBnds j) : Int) +
            (corridorNc2Of E (CD.step j).fanBnds : Int))).sum =
          ((l.map fun j => corridorNc2Of E (CD.coreFanBnds j) +
            corridorNc2Of E (CD.step j).fanBnds).sum : Int) := by
        intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat]
    -- (e) Single-ear / `mTau` budget = `coreBinding.mBudget`
    have hSumM : ((List.finRange CD.R).map fun j =>
        corridorMCostA1 P S CD j + corridorMCostA3 P S CD j).sum = coreBinding.mBudget := by
      have hnc1Eq : ∀ l : List (Fin cert.B0),
          corridorNc1Of E l = (l.filter fun i => isSingleEarBlock (E.blocks i)).length := by
        intro l; unfold corridorNc1Of
        rw [List.filter_map, List.length_map]; congr 1
        apply List.filter_congr; intro i _; dsimp only [Function.comp_apply]; cases E.blocks i <;> rfl
      by_cases hm : cert.mTau = true
      · have hIC : cert.useIntCore = true := (hG.mTau_true hm).1
        have hM0 : cert.M = 0 := (hG.mTau_true hm).2.2.2.2.2.1
        have hNoC2 : cert.maxC2 = false := (hG.mTau_true hm).2.2.2.2.1
        have hex := exists_unique_mTau_anchor hchk CD hm
        let j0 := hex.choose
        let inCore := hex.choose_spec.choose
        have hUniq := hex.choose_spec.choose_spec.1
        have hBudEq : coreBinding.mBudget =
            cert.mAlphaList.getD
              (S.mAlphaIdxOf (P.tauOf (if inCore then CD.deepLeft j0 else CD.deepRight j0))
                (inCore && (CD.ddsChain j0).isEmpty)) 0 := by
          unfold coreBinding k4DeepCoreBinding_of_excised
          simp only [hIC, ↓reduceDIte, K4DeepCoreBinding.mBudget, K4DeepCoreBinding.alphaIdx,
            hm, ↓reduceIte, mTauAnchor, mTauData, Option.map_some]
          rfl
        rw [hBudEq]
        have hEach : ∀ j : Fin CD.R,
            corridorMCostA1 P S CD j + corridorMCostA3 P S CD j =
              if j = j0 then
                cert.mAlphaList.getD
                  (S.mAlphaIdxOf (P.tauOf (if inCore then CD.deepLeft j0 else CD.deepRight j0))
                    (inCore && (CD.ddsChain j0).isEmpty)) 0
              else 0 := by
          intro j
          have hu := hUniq j
          have h1 : corridorNc1Of E (CD.coreFanBnds j) = if inCore && j == j0 then 1 else 0 := by
            rw [hnc1Eq]; exact hu.1
          have h2 : corridorNc1Of E (CD.step j).fanBnds = if !inCore && j == j0 then 1 else 0 := by
            rw [hnc1Eq]; exact hu.2
          have hxbEq : ((CD.core_sig j).xb == 0) = (CD.ddsChain j).isEmpty := by
            rw [CD.core_xb_eq j]; cases CD.ddsChain j <;> simp
          have hA1v : corridorMCostA1 P S CD j =
              if inCore && j == j0 then
                cert.mAlphaList.getD (S.mAlphaIdxOf (P.tauOf (CD.deepLeft j)) (CD.ddsChain j).isEmpty) 0
              else 0 := by
            unfold corridorMCostA1
            rw [h1, hxbEq]
            cases inCore <;> by_cases hjj : j = j0 <;> simp [hm, hM0, mAlphaCost, hjj]
          have hA3v : corridorMCostA3 P S CD j =
              if !inCore && j == j0 then
                cert.mAlphaList.getD (S.mAlphaIdxOf (P.tauOf (CD.deepRight j)) false) 0
              else 0 := by
            unfold corridorMCostA3
            cases hst : CD.step j with
            | directSSO _ =>
              rw [hst] at h2
              simp only [K4CorridorStep.fanBnds, corridorNc1Of, List.map_nil, List.filter_nil,
                List.length_nil] at h2
              cases hin : inCore <;> by_cases hjj : j = j0 <;> simp [hin, hjj] at h2 ⊢
            | singlePocket _ _ _ _ _ _ fanB _ =>
              rw [hst] at h2
              dsimp only [K4CorridorStep.fanBnds] at h2 ⊢
              rw [h2]
              cases inCore <;> by_cases hjj : j = j0 <;> simp [hm, hM0, mAlphaCost, hjj]
            | doublePocket _ _ _ _ _ _ _ _ _ _ _ _ _ =>
              exfalso
              have h0 := hGuards.c2_zero hNoC2
              have hpos : 0 < CD.c2Count := by
                rw [← CD.doublePocket_count_eq]
                exact List.length_pos_of_mem (List.mem_filter.mpr
                  ⟨List.mem_finRange j, by simp [hst, K4CorridorStep.isDoublePocket]⟩)
              omega
          rw [hA1v, hA3v]
          cases inCore <;> by_cases hjj : j = j0 <;> simp [hjj]
        rw [List.map_congr_left fun j _ => hEach j, sum_finRange_eq_sum_univ]
        simp
      · have hmf : cert.mTau = false := Bool.eq_false_iff.mpr hm
        have hBudEq : coreBinding.mBudget = (cert.e1 : Int) * cert.M := by
          simp [K4DeepCoreBinding.mBudget, hmf]
        rw [hBudEq]
        have hEach : ∀ j : Fin CD.R,
            corridorMCostA1 P S CD j + corridorMCostA3 P S CD j =
              ((corridorNc1Of E (CD.coreFanBnds j) : Int) +
               (corridorNc1Of E (CD.step j).fanBnds : Int)) * cert.M := by
          intro j
          have h1 : corridorMCostA1 P S CD j = (corridorNc1Of E (CD.coreFanBnds j) : Int) * cert.M := by
            simp [corridorMCostA1, mAlphaCost, hmf]
          have h2 : corridorMCostA3 P S CD j = (corridorNc1Of E (CD.step j).fanBnds : Int) * cert.M := by
            unfold corridorMCostA3
            cases CD.step j <;> simp [K4CorridorStep.fanBnds, corridorNc1Of, mAlphaCost, hmf]
          rw [h1, h2]; ring
        rw [List.map_congr_left fun j _ => hEach j, list_map_mul_const_int]
        congr 1
        have hNat : ((List.finRange CD.R).map fun j =>
            corridorNc1Of E (CD.coreFanBnds j) + corridorNc1Of E (CD.step j).fanBnds).sum = cert.e1 := by
          have h1 := finset_filter_card_of_perm_list _ Finset.univ
            (fun i => isSingleEarBlock (E.blocks i)) hBndsPerm
          rw [CD.ear1_blocks_count, list_filter_length_flatMap] at h1
          simpa [hnc1Eq, List.filter_append] using h1
        have hcast : ∀ l : List (Fin CD.R),
            (l.map fun j => ((corridorNc1Of E (CD.coreFanBnds j) : Int) +
              (corridorNc1Of E (CD.step j).fanBnds : Int))).sum =
            ((l.map fun j => corridorNc1Of E (CD.coreFanBnds j) +
              corridorNc1Of E (CD.step j).fanBnds).sum : Int) := by
          intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
        rw [hcast, hNat]
    -- (f) `DDS` faces count = `2d - 2 - f`
    have hSumDds : ((List.finRange CD.R).map fun j => ((CD.ddsChain j).length : Int)).sum =
        2 * (cert.d : Int) - 2 - ((dddFaces D).card : Int) := by
      have hNat : ((List.finRange CD.R).map fun j => (CD.ddsChain j).length).sum =
          (ddsFaces D).card := by
        have hlen := CD.dds_perm.length_eq
        rw [flatMap_length_eq_sum_map, Finset.length_toList] at hlen
        exact hlen
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => ((CD.ddsChain j).length : Int)).sum =
          ((l.map fun j => (CD.ddsChain j).length).sum : Int) := by
        intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
      rw [hcast, hNat, ← hMatch.d_eq]
      exact deep_dds_count_euler (CD.deep_euler.imp (fun h => hMatch.d_eq.trans h) (fun h => h.1))
    -- (g) `X` sum over `DSS` faces
    have hSumX : ((List.finRange CD.R).map fun j => cert.X.getD (P.tauOf (CD.deepRight j)) 0).sum =
        ∑ v ∈ DeepSites D, (deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 := by
      rw [sum_finRange_eq_sum_univ]
      calc (∑ j : Fin CD.R, cert.X.getD (P.tauOf (CD.deepRight j)) 0)
          = ∑ j : Fin CD.R, ∑ v ∈ DeepSites D,
              if CD.deepRight j = v then cert.X.getD (P.tauOf v) 0 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [CD.deepRight_mem j]
        _ = ∑ v ∈ DeepSites D, ∑ j : Fin CD.R,
              if CD.deepRight j = v then cert.X.getD (P.tauOf v) 0 else 0 := Finset.sum_comm
        _ = ∑ v ∈ DeepSites D, (deepDssCount D v : Int) * cert.X.getD (P.tauOf v) 0 := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                deepDssCount_eq_filter_card CD hv]
    -- (h) `Y` sum over `DDS` faces
    have hSumY : ((List.finRange CD.R).map (corridorA2Ysum P CD)).sum =
        ∑ v ∈ DeepSites D, 2 * (deepBranchCount D v : Int) * cert.Y.getD (P.tauOf v) 0 := by
      let faceY (f : D.Face) : Int :=
        ∑ v ∈ DeepSites D, if v ∈ f.val then cert.Y.getD (P.tauOf v) 0 else 0
      have hStepY (j : Fin CD.R) : corridorA2Ysum P CD j = ((CD.ddsChain j).map faceY).sum := by
        have hmap : ((CD.ddsChain j).map faceY) =
            (List.range (CD.ddsChain j).length).map fun r =>
              if hr : r < (CD.ddsChain j).length then
                cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega))) 0 +
                cert.Y.getD (P.tauOf ((CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega))) 0
              else 0 := by
          apply List.ext_getElem (by simp)
          intro r hr1 hr2
          have hrm : r < (CD.ddsChain j).length := by simpa using hr1
          simp only [List.getElem_map, List.getElem_range, hrm, ↓reduceDIte]
          set f := (CD.ddsChain j)[r]'hrm
          set u := (CD.ddsVerts j)[r]'(by rw [CD.ddsVerts_len j]; omega)
          set w := (CD.ddsVerts j)[r + 1]'(by rw [CD.ddsVerts_len j]; omega)
          have hfv : f.val = {CD.core j, u, w} := CD.ddsChain_face_verts j r hrm
          have hu : u ∈ DeepSites D := CD.ddsVerts_mem j u (List.getElem_mem _)
          have hw : w ∈ DeepSites D := CD.ddsVerts_mem j w (List.getElem_mem _)
          have hcND : CD.core j ∉ DeepSites D :=
            Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_sdiff.mp (CD.core_surv j)).1
          have huw : u ≠ w := by
            intro heq
            have hfc := f.card
            rw [hfv, heq] at hfc
            have hle2 : ({CD.core j, w, w} : Finset (Fin D.m)).card ≤ 2 := by
              calc _ = ({CD.core j, w} : Finset (Fin D.m)).card := by congr 1; ext x; simp
                _ ≤ 2 := Finset.card_le_two
            omega
          have hfilt : (DeepSites D).filter (fun v => v ∈ f.val) = {u, w} := by
            ext v; simp only [Finset.mem_filter, hfv, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hv, rfl | rfl | rfl⟩
              · exact (hcND hv).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨hu, Or.inr (Or.inl rfl)⟩
              · exact ⟨hw, Or.inr (Or.inr rfl)⟩
          dsimp only [faceY]
          rw [← Finset.sum_filter, hfilt, Finset.sum_pair huw]
        rw [hmap]; rfl
      rw [List.map_congr_left fun j _ => hStepY j]
      have hflat : ((List.finRange CD.R).map fun j => ((CD.ddsChain j).map faceY).sum).sum =
          (((List.finRange CD.R).flatMap CD.ddsChain).map faceY).sum := by
        simp only [List.map_flatMap, list_sum_flatMap]
      rw [hflat, (CD.dds_perm.map faceY).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]
      change (∑ f ∈ ddsFaces D, ∑ v ∈ DeepSites D,
        if v ∈ f.val then cert.Y.getD (P.tauOf v) 0 else 0) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcnt : ((ddsFaces D).filter fun f => v ∈ f.val).card = 2 * deepBranchCount D v := by
        have heq : (ddsFaces D).filter (fun f => v ∈ f.val) = incidentFaces D v ∩ ddsFaces D := by
          ext f; simp [incidentFaces, actualDelaunayFaces, Finset.mem_inter, and_comm]
        rw [heq]; exact (deep_dss_run_n2_n3_on_cover D hv).1
      rw [hcnt]; push_cast; ring
    -- (i) Single-pocket `lamEar`, double-pocket `M2`, and trigger `lamG` sums
    have hSumEar : ((List.finRange CD.R).map fun j =>
        if (CD.step j).isSinglePocket then cert.lamEar else 0).sum =
        (CD.sCount : Int) * cert.lamEar := by
      have haux : ∀ l : List (Fin CD.R),
          (l.map fun j => if (CD.step j).isSinglePocket then cert.lamEar else 0).sum =
          ((l.filter fun j => (CD.step j).isSinglePocket).length : Int) * cert.lamEar := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          cases hsp : (CD.step x).isSinglePocket <;> simp [hsp, ih]; ring
      rw [haux, CD.singlePocket_count_eq]
    have hSumC2 : ((List.finRange CD.R).map fun j =>
        if (CD.step j).isDoublePocket then cert.M2 else 0).sum =
        if cert.maxC2 then (CD.c2Count : Int) * cert.M2 else 0 := by
      have haux : ∀ l : List (Fin CD.R),
          (l.map fun j => if (CD.step j).isDoublePocket then cert.M2 else 0).sum =
          ((l.filter fun j => (CD.step j).isDoublePocket).length : Int) * cert.M2 := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          cases hdp : (CD.step x).isDoublePocket <;> simp [hdp, ih]; ring
      rw [haux, CD.doublePocket_count_eq]
      cases hmc : cert.maxC2 with
      | true => simp
      | false => simp [hGuards.c2_zero hmc]
    have hSumG : ((List.finRange CD.R).map fun j =>
        ((corridorTrigCore CD j : Int) + (corridorTrigStep CD j : Int))).sum = (nTrig : Int) := by
      have hcast : ∀ l : List (Fin CD.R),
          (l.map fun j => ((corridorTrigCore CD j : Int) + (corridorTrigStep CD j : Int))).sum =
          ((l.map fun j => corridorTrigCore CD j + corridorTrigStep CD j).sum : Int) := by
        intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
      exact hcast (List.finRange CD.R)
    -- Combine all channels linearly.
    have hTraceConst : (traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum =
        ((List.finRange CD.R).map fun j =>
          ((trA1 j).edge.extraConst + (trA1 j).blockConst) +
          ((trA2 j).edge.extraConst + (trA2 j).blockConst) +
          ((trA3 j).edge.extraConst + (trA3 j).blockConst)).sum := by
      simp only [traces, List.map_flatMap, list_sum_flatMap, stepTraces,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 1; apply List.map_congr_left; intro j _; ring
    rw [hTraceConst]
    have hPerJ : ∀ j : Fin CD.R,
        ((trA1 j).edge.extraConst + (trA1 j).blockConst) +
        ((trA2 j).edge.extraConst + (trA2 j).blockConst) +
        ((trA3 j).edge.extraConst + (trA3 j).blockConst) =
          (if (CD.step j).isSinglePocket then cert.lamEar else 0) +
          (((corridorTrigCore CD j : Int) + (corridorTrigStep CD j : Int)) * cert.lamG) -
          ((1 + ((CD.step j).shellSites.length : Int)) * cert.A +
           (((CD.coreFanBnds j).length : Int) + ((CD.step j).fanBnds.length : Int)) * cert.Bp +
           ((CD.ddsChain j).length : Int) * cert.Cs +
           (corridorMCostA1 P S CD j + corridorMCostA3 P S CD j) +
           (((CD.coreFanPads j).length : Int) + ((CD.step j).fanPads.length : Int)) * cert.Leaf +
           ((corridorNc2Of E (CD.coreFanBnds j) : Int) + (corridorNc2Of E (CD.step j).fanBnds : Int)) * cert.Me2 +
           (if (CD.step j).isDoublePocket then cert.M2 else 0) +
           (cert.X.getD (P.tauOf (CD.deepRight j)) 0 + corridorA2Ysum P CD j)) := by
      intro j
      rw [hC_A1 j, hC_A2 j, hC_A3 j]
      ring
    rw [List.map_congr_left fun j _ => hPerJ j, list_map_sub_int, list_map_add_int,
      list_map_add_int, list_map_add_int, list_map_add_int, list_map_add_int,
      list_map_add_int, list_map_add_int, list_map_add_int,
      list_map_mul_const_int, list_map_mul_const_int, list_map_mul_const_int,
      list_map_mul_const_int, list_map_mul_const_int, list_map_mul_const_int,
      list_map_add_int (List.finRange CD.R) (fun j => cert.X.getD (P.tauOf (CD.deepRight j)) 0)
        (corridorA2Ysum P CD),
      hSumEar, hSumG, hSumK, hSumB0, hSumDds, hSumM, hSumA, hSumE2, hSumC2, hSumX, hSumY]
    rw [Finset.sum_add_distrib]
    ring
  exact
    { excised := E
      prices := P
      block_balance := hBal
      oracle := O
      coreBinding := coreBinding
      startState := startState
      traces := traces
      cycle_closed := hCycleClosed
      faces_perm := hFacesPerm
      bnds_perm := hBndsPermTraces
      pads_perm := hPadsPerm
      shell_angle_sum := hShellAngle
      n2Of := corridorN2Of CD
      n3Of := corridorN3Of CD
      n2_count_eq := fun _ => hN2Count
      n3_count_eq := hN3Count
      n23_slack := corridor_n23_slack hchk CD
      nTrig := nTrig
      sCount := CD.sCount
      c2Count := CD.c2Count
      c2_le_one := hGuards.c2_le_one
      ear_count_guard := by
        cases hex : cert.exactS with
        | true =>
          simp only [↓reduceIte]
          rw [hGuards.exactS_eq hex, hG.exactS_true hex]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hGuards.sMin_le
      trig_count_guard := hTrigGuard
      c2_price_guard := hGuards.c2_price_guard
      const_balance := hConstBalance }

theorem k4CorridorBinding_of_excised_coreTuple
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (hNotExcl : ∀ ct, hAlign.coreAlign.coreTupleOpt = some ct → ct ∉ cert.exclCoreTuples) :
    (k4CorridorBinding_of_excised D hT hchk hMatch E P hBal O S hComplete CD hGuards hAlign
      hNotExcl).coreBinding.coreTuple =
    if cert.useIntCore then hAlign.coreAlign.coreTupleOpt else none := by
  dsimp only [k4CorridorBinding_of_excised]
  apply k4DeepCoreBinding_of_excised_coreTuple

/-- **Master Exclusion Theorem (Given `MatchesK4Family`)**:
combines `k4CorridorBinding_of_excised` with
`K4ForwardRealization.k4PhysicalRealization_of_match` and
`FlowAndDPRealization.k4_physical_slice_excluded` to conclude `False`. -/
theorem k4_cover_excluded_of_excised_complete
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (hNotExcl : ∀ ct, hAlign.coreAlign.coreTupleOpt = some ct → ct ∉ cert.exclCoreTuples) :
    False := by
  let B := k4CorridorBinding_of_excised D hT hchk hMatch E P hBal O S hComplete CD hGuards
    hAlign hNotExcl
  have hct : ∀ ct, (k4PhysicalRealization_of_match D hT hchk hMatch B).coreTuple = some ct →
      ct ∉ cert.exclCoreTuples := by
    intro ct hEq
    rw [DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.k4PhysicalRealization_of_match_coreTuple,
      k4CorridorBinding_of_excised_coreTuple] at hEq
    by_cases hIC : cert.useIntCore = true
    · simp only [hIC, ↓reduceIte] at hEq
      exact hNotExcl ct hEq
    · simp [hIC] at hEq
  exact k4_physical_slice_excluded D hT hchk
    (k4PhysicalRealization_of_match D hT hchk hMatch B) hct

/-- **Master Exclusion Theorem (Directly From Checked `DomainBox`)**:
unconditionally derives `MatchesK4Family` and `K4PocketAndFanGuards` from
`checkK4SliceMatchesBox cert box = true` and `extractDomainPoint D ∈ box`,
bridges raw pocket counts via `(hS, hC2)` (Branch 1 `noLeaf`),
builds `K4CorridorBinding` via `k4CorridorBinding_of_excised`, and concludes
`False` via `K4ForwardRealization.k4_cover_excluded_of_box`. -/
theorem k4_cover_excluded_of_box_complete
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    {box : DomainBox} (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (hC2Price : cert.maxC2 = true → doublePocketCount D = 0 → 0 ≤ cert.M2)
    (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert)
    (hBal : ∀ i : Fin cert.B0,
      (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert P))
    (O : K4CertifiedSlotOracle D cert E P)
    (S : K4AutomatonSchema)
    (hComplete : K4TransitionComplete cert S)
    (CD : K4CorridorDecomp D cert E)
    (hS : CD.sCount = singlePocketCount D)
    (hC2 : CD.c2Count = doublePocketCount D)
    (hAlign : K4OracleSlotAlignment D cert E P O S CD)
    (hNotExcl : ∀ ct, hAlign.coreAlign.coreTupleOpt = some ct → ct ∉ cert.exclCoreTuples) :
    False := by
  have hMatch := (matchesK4Family_of_domainBox D hT hchk hBox hMem).1
  have hPg := k4PocketAndFanGuards_of_domainBox D hT hchk hBox hMem hC2Price
  have hGuards : K4PocketGuardsAt D cert CD.sCount CD.c2Count :=
    ({ sMin_le := hPg.sMin_le, exactS_eq := hPg.exactS_eq, allowS1_false := hPg.allowS1_false,
       c2_zero := DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization.c2_zero_of_domainBox hBox hMem,
       c2_le_one := hMatch.c2_le_one,
       gThr_witness := fun hg => Or.inl (hPg.gThr_witness hg),
       c2_price_guard := hPg.c2_price_guard } :
      K4PocketGuardsAt D cert (singlePocketCount D) (doublePocketCount D)).castCounts hS hC2
  let B := k4CorridorBinding_of_excised D hT hchk hMatch E P hBal O S hComplete CD hGuards
    hAlign hNotExcl
  refine k4_cover_excluded_of_box D hT hchk hBox hMem B ?_
  intro ct hEq
  rw [k4CorridorBinding_of_excised_coreTuple] at hEq
  by_cases hIC : cert.useIntCore = true
  · simp only [hIC, ↓reduceIte] at hEq
    exact hNotExcl ct hEq
  · simp [hIC] at hEq

/-! ## Section 7: Clean-Boundary Excised Complex & Pure-Kernel Self-Checks (`decide +kernel`) -/

/-- Unconditional clean-boundary excised complex (`e1 = e2 = a = 0`, `B0 = D.B`)
directly on raw `D`. -/
noncomputable def cleanExcisedComplex (D : RadialStrictVoronoiCover 30 radius) :
    K4ExcisedComplex D D.B where
  blocks := fun k => .ordinary k
  chained := fun k => by
    change ownerStep D 1 k = finRotate D.B k
    apply Fin.ext
    rw [ownerStep_val, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  bnd_disjoint := fun a _ b _ hab => by
    simp [K4ExcisionBlock.excisedBndEdges, hab]
  bnd_cover := by
    ext k; simp [K4ExcisionBlock.excisedBndEdges]
  faces_disjoint := fun _ _ _ _ _ => by simp [K4ExcisionBlock.excisedFaces]
  leaves_disjoint := fun _ _ _ _ _ => by simp [K4ExcisionBlock.excisedLeaves]
  leaves_subset_shell := fun _ => by simp [K4ExcisionBlock.excisedLeaves]

theorem cleanExcisedComplex_balance (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (P : K4DualPriceData D cert) :
    ∀ i : Fin D.B,
      ((cleanExcisedComplex D).blocks i).ZeroFootprintBalance
        (buildK4GlobalDualWeights D cert P) :=
  fun i => K4ExcisionBlock.zeroFootprintBalance_ordinary
    (buildK4GlobalDualWeights_wL D cert P)
    (buildK4GlobalDualWeights_wR D cert P) i

/-- Pure-kernel self-check validating all 7 canonical outerplanar graphs in
`opCoreCatalog` (`d = 2, 3, 4`): exact vertex count, `deg = b + j`, Euler
identity `|E| + 1 = d + f`, handshaking `2 |E| = 3 f + ∑ b`, and automorphism
invariance of `(adj, bVec, jVec)`. -/
def checkOPCoreCatalogSound : Bool :=
  [2, 3, 4].all fun d =>
    let cat := (opCoreCatalog d).toList
    !cat.isEmpty &&
    cat.all fun g =>
      g.d == d && g.bVec.toList.length == d && g.jVec.toList.length == d &&
      g.adj.toList.length == d &&
      (let degSum := (List.range d).foldl (fun acc i => acc + (g.adj.toList.getD i #[]).toList.length) 0
       let bSum := g.bVec.toList.sum
       let fCnt := g.ddd.toList.length
       degSum % 2 == 0 &&
       degSum == 3 * fCnt + bSum &&
       degSum / 2 + 1 == d + fCnt) &&
      (List.range d).all (fun i =>
        let deg := (g.adj.toList.getD i #[]).toList.length
        1 ≤ deg && deg == g.bVec.toList.getD i 0 + g.jVec.toList.getD i 0 &&
        (g.ddd.toList.filter fun t => t.1 == i || t.2.1 == i || t.2.2 == i).length ==
          g.jVec.toList.getD i 0) &&
      g.auts.toList.all fun p =>
        p.toList.length == d &&
        (List.range d).all fun i =>
          let pi := p.toList.getD i d
          pi < d && g.bVec.toList.getD pi 0 == g.bVec.toList.getD i 0 &&
            g.jVec.toList.getD pi 0 == g.jVec.toList.getD i 0

theorem opCoreCatalog_sound_verified : checkOPCoreCatalogSound = true := by
  decide +kernel

private theorem nat_mul_add_inj {m a1 b1 a2 b2 : Nat} (hb1 : b1 < m) (hb2 : b2 < m)
    (h : a1 * m + b1 = a2 * m + b2) : a1 = a2 ∧ b1 = b2 := by
  have hm : 0 < m := by omega
  have h1 : (m * a1 + b1) / m = (m * a2 + b2) / m := by
    rw [Nat.mul_comm m a1, Nat.mul_comm m a2, h]
  have h2 : (m * a1 + b1) % m = (m * a2 + b2) % m := by
    rw [Nat.mul_comm m a1, Nat.mul_comm m a2, h]
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm,
    Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at h1
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at h2
  exact ⟨by omega, h2⟩

/-- Unconditional injectivity of `fc6StateIdx` for ALL `(e1Max, e2Max)` on legal
counts `c1 ≤ e1Max`, `c2 ≤ e2Max`. -/
theorem fc6StateIdx_injective (e1Max e2Max : Nat) (bc1 bn1 bc2 bn2 : Bool)
    (c1a c1b c2a c2b : Nat) (h1a : c1a ≤ e1Max) (h1b : c1b ≤ e1Max)
    (h2a : c2a ≤ e2Max) (h2b : c2b ≤ e2Max)
    (heq : fc6StateIdx e1Max e2Max bc1 bn1 c1a c2a =
           fc6StateIdx e1Max e2Max bc2 bn2 c1b c2b) :
    bc1 = bc2 ∧ bn1 = bn2 ∧ c1a = c1b ∧ c2a = c2b := by
  unfold fc6StateIdx at heq
  dsimp only at heq
  obtain ⟨hq1, hc2⟩ := nat_mul_add_inj (Nat.lt_succ_of_le h2a) (Nat.lt_succ_of_le h2b) heq
  obtain ⟨hb, hc1⟩ := nat_mul_add_inj (Nat.lt_succ_of_le h1a) (Nat.lt_succ_of_le h1b) hq1
  cases bc1 <;> cases bn1 <;> cases bc2 <;> cases bn2 <;> simp_all

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupNat xs

/-- Pure-kernel self-check that `fc6StateIdx` is injective on all legal
`(bc, bn, c1, c2)` tuples for `e1 ≤ 2, e2 ≤ 1`. -/
def checkFc6StateIdxInjective : Bool :=
  (List.range 3).all fun e1 =>
    (List.range 2).all fun e2 =>
      let states : List Nat :=
        ([false, true].flatMap fun bc =>
         [false, true].flatMap fun bn =>
         (List.range (e1 + 1)).flatMap fun c1 =>
         (List.range (e2 + 1)).map fun c2 =>
           fc6StateIdx e1 e2 bc bn c1 c2)
      listNodupNat states

theorem fc6StateIdx_injective_verified : checkFc6StateIdxInjective = true := by
  decide +kernel

end DiskCovering.N30.Lower.Residual.FlowDuality.AutomatonSpec
