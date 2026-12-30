module

public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle

@[expose] public section

/-!
Unified 2-deep sector DP verifier (`K3-B`, schema `302`) and complete soundness
proof by structural induction over sector DAG paths and local boundary-flux
conservation.

Active features supported (strictly `z_mode = 1`, excluding dead `z_mode = 0`,
`forbid_c2_00 = 1`, `FLAG_DD_CHORD = 8`, and `FLAG_PORT_DEL = 16`):
1. Sector-tagged (`sj ∈ {0, 1}`), `OX / OY` port-split, `TIE_C6_IE`, and
   `KEEP_O3_GB` flag combinations (`flags ⊆ {1, 2, 4, 32}`).
2. `C2`, `C4`, and `C6` (`diag ∈ {0, 1}`) transition blocks plus optional
   single outer-ear cut chord `e1 ∈ {0, 1}` (`2×2` max-plus tracking `cu ∈ {0, 1}`)
   and `has_h3` (`g_min_max`) enforcement.
3. Exact inherit-not-zero mother table decoding (`applySparseDelta`).
4. Eq. (7)–(8) midpoint chord-distance coupling (`eq78_cauchy_midpoint_bound`)
   directly reusing M2 `CoordinateMVT.checkEq8Interval` and
   `CoordinateMVT.checkEq8Interval_sound`.
5. `gam = 0` dihedral mirror invariance (`d2_mirror_invariance`) and exact
   `excl_bkts` complement-set coverage (`d2_bucket_partition_excluded`).
6. Structural path-invariant flux conservation (`d2_sector_path_flux_telescoping`)
   covering every feasible join path simultaneously (replacing single-path audits).
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Exact.CoordinateMVT
  (Box1 sinHalfSq sinHalfSq_eq checkEq8Interval checkEq8Interval_sound)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open scoped BigOperators

/-! ### Section 1: Active Flags, Inherit-Not-Zero Mother Tables, & Buckets -/

/-- Active K3-B schema `302` feature flags (dead bits `8` and `16` are forbidden). -/
def flagSecTag : Nat := 1
def flagXySplit : Nat := 2
def flagTieC6Ie : Nat := 4
def flagKeepO3Gb : Nat := 32

/-- Predicate checking that only active K3-B flags (`1, 2, 4, 32`) are set
(strictly excluding dead `DD_CHORD = 8` and `PORT_DEL = 16`). -/
def validD2Flags (flags : Nat) : Bool :=
  (flags &&& 24) == 0 && flags < 64

def hasSecTag (flags : Nat) : Bool := (flags &&& flagSecTag) != 0
def hasXySplit (flags : Nat) : Bool := (flags &&& flagXySplit) != 0
def hasTieC6Ie (flags : Nat) : Bool := (flags &&& flagTieC6Ie) != 0
def hasKeepO3Gb (flags : Nat) : Bool := (flags &&& flagKeepO3Gb) != 0

/-- Upper-rounded integer enclosure of `(num / den) * π` at fixed-point scale `S = 2^64`. -/
def upperPiRat (num den : Int) : Int :=
  (FixedIv.mul (FixedIv.ofFrac num den) FixedIv.pi).hi

/-- Inherit-not-zero sparse diff decoder: unmentioned indices keep their base
mother value; each `(idx, dv)` adds `dv` at `idx`, rejecting out-of-bounds or
duplicate indices. -/
def applySparseDeltaAux (seen : List Nat) (cur : Array Int) :
    List (Nat × Int) → Option (Array Int)
  | [] => some cur
  | (idx, dv) :: rest =>
      if cur.size ≤ idx || seen.contains idx then none
      else
        let next := cur.set! idx (cur.getD idx 0 + dv)
        applySparseDeltaAux (idx :: seen) next rest

def applySparseDelta (base : Array Int) (delta : List (Nat × Int)) : Option (Array Int) :=
  applySparseDeltaAux [] base delta

theorem applySparseDeltaAux_spec (seen : List Nat) (cur : Array Int)
    (delta : List (Nat × Int)) (out : Array Int)
    (h : applySparseDeltaAux seen cur delta = some out) :
    out.size = cur.size ∧
    ∀ i, (∀ p ∈ delta, p.1 ≠ i) → out.getD i 0 = cur.getD i 0 := by
  induction delta generalizing seen cur with
  | nil =>
    simp only [applySparseDeltaAux, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨idx, dv⟩
    simp only [applySparseDeltaAux] at h
    split at h
    · cases h
    · next hnot =>
      have hlt : idx < cur.size := by
        by_contra hge
        have hle : cur.size ≤ idx := Nat.le_of_not_lt hge
        apply hnot
        simp [hle]
      have hrec := ih (idx :: seen) (cur.set! idx (cur.getD idx 0 + dv)) h
      have hszSet : (cur.set! idx (cur.getD idx 0 + dv)).size = cur.size := by
        simp [Array.set!, Array.setIfInBounds, hlt]
      refine ⟨hrec.1.trans hszSet, fun i hi => ?_⟩
      have hne : idx ≠ i := hi (idx, dv) List.mem_cons_self
      have hsub := hrec.2 i (fun p hp => hi p (List.mem_cons_of_mem _ hp))
      rw [hsub]
      simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte, Array.getD, Array.size_set]
      by_cases hiLt : i < cur.size
      · simp [hiLt, Array.getElem_set_ne _ _ hne]
      · simp [hiLt]

/-- **Inherit-Not-Zero Mother-Table Soundness**:
every unmentioned index `i` in a sparse delta inherits its exact mother value
from `base`, and the output array preserves `base.size`. -/
theorem applySparseDelta_inherit {base out : Array Int} {delta : List (Nat × Int)}
    (h : applySparseDelta base delta = some out) :
    out.size = base.size ∧
    ∀ i, (∀ p ∈ delta, p.1 ≠ i) → out.getD i 0 = base.getD i 0 :=
  applySparseDeltaAux_spec [] base delta out h

/-- Mother-table entry referencing `motherTables[motherId]` plus sparse deltas. -/
structure D2TableEntry where
  motherId : Nat
  delta : List (Nat × Int)
  deriving DecidableEq, Repr

def materializeD2Table (mothers : Array (Array Int)) (entry : D2TableEntry) :
    Option (Array Int) :=
  if mothers.size ≤ entry.motherId then none
  else applySparseDelta (mothers.getD entry.motherId #[]) entry.delta

/-- One 2-deep sector bucket `(a0, a1, L0, L1, gX, gY)` representing the sector
face-counts `(a0, a1)`, outer-owner counts `(L0, L1)`, and port degrees `(gX, gY)`. -/
structure D2Bucket where
  a0 : Nat
  a1 : Nat
  L0 : Nat
  L1 : Nat
  gX : Nat
  gY : Nat
  deriving DecidableEq, Repr

/-- Dihedral involution swapping both deep vertices `(D_0 ↔ D_1)` and both port
vertices `(X ↔ Y)` (and therefore swapping sectors `0 ↔ 1`). -/
def D2Bucket.mirrorSwap (b : D2Bucket) : D2Bucket :=
  ⟨b.a1, b.a0, b.L1, b.L0, b.gY, b.gX⟩

/-- Dihedral involution reflecting across the `(X, Y)` axis (swapping `D_0 ↔ D_1`
while fixing `X` and `Y`). -/
def D2Bucket.mirrorAxis (b : D2Bucket) : D2Bucket :=
  ⟨b.a1, b.a0, b.L1, b.L0, b.gX, b.gY⟩

/-- Dihedral involution exchanging `X ↔ Y` while preserving each sector length
(reversing both sectors simultaneously). -/
def D2Bucket.mirrorPorts (b : D2Bucket) : D2Bucket :=
  ⟨b.a0, b.a1, b.L0, b.L1, b.gY, b.gX⟩

theorem D2Bucket.mirrorSwap_involutive (b : D2Bucket) :
    b.mirrorSwap.mirrorSwap = b := by
  cases b; rfl

theorem D2Bucket.mirrorAxis_involutive (b : D2Bucket) :
    b.mirrorAxis.mirrorAxis = b := by
  cases b; rfl

theorem D2Bucket.mirrorPorts_involutive (b : D2Bucket) :
    b.mirrorPorts.mirrorPorts = b := by
  cases b; rfl

/-- Canonical dihedral-orbit representative used by `schema = 302` when `gam = 0`:
`a0 ≤ a1`, if `a0 = a1` then `gX ≤ gY`, and if `a0 = a1 ∧ gX = gY` then `L0 ≤ L1`. -/
def D2Bucket.isCanonical (b : D2Bucket) : Bool :=
  decide (b.a0 ≤ b.a1) &&
  (if b.a0 == b.a1 then decide (b.gX ≤ b.gY) else true) &&
  (if b.a0 == b.a1 && b.gX == b.gY then decide (b.L0 ≤ b.L1) else true)

/-- Canonicalize any 2-deep bucket into its dihedral orbit representative using
`mirrorAxis` and `mirrorPorts`. -/
def D2Bucket.canonicalize (b : D2Bucket) : D2Bucket :=
  let b1 := if b.a0 ≤ b.a1 then b else b.mirrorAxis
  let b2 := if b1.a0 == b1.a1 && b1.gY < b1.gX then b1.mirrorPorts else b1
  if b2.a0 == b2.a1 && b2.gX == b2.gY && b2.L1 < b2.L0 then b2.mirrorAxis else b2

theorem D2Bucket.canonicalize_isCanonical (b : D2Bucket) :
    b.canonicalize.isCanonical = true := by
  rcases b with ⟨a0, a1, L0, L1, gX, gY⟩
  unfold D2Bucket.canonicalize D2Bucket.isCanonical D2Bucket.mirrorAxis D2Bucket.mirrorPorts
  by_cases ha : a0 ≤ a1
  · simp only [ha, ↓reduceIte]
    by_cases hae : a0 = a1
    · subst hae
      by_cases hg : gY < gX
      · have hle : gY ≤ gX := Nat.le_of_lt hg
        have hne : (gY == gX) = false := beq_false_of_ne (Nat.ne_of_lt hg)
        simp [hg, hle, hne]
      · by_cases hge : gX = gY
        · subst hge
          by_cases hl : L1 < L0
          · simp [hl, Nat.le_of_lt hl]
          · simp [hl, Nat.le_of_not_lt hl]
        · have hlt : gX ≤ gY := Nat.le_of_not_lt hg
          have hne : (gX == gY) = false := beq_false_of_ne hge
          simp [hg, hlt, hne]
    · have hne : (a0 == a1) = false := beq_false_of_ne hae
      simp [ha, hne]
  · have hlt : a1 ≤ a0 := Nat.le_of_not_le ha
    have hne : (a1 == a0) = false := beq_false_of_ne (by omega)
    simp [ha, hlt, hne]

/-! ### Section 2: Eq. (7)–(8) Midpoint Table & Cauchy-Schwarz Verification -/

/-- One row of the Eq. (8) midpoint table for arc step count `k`:
certifies `A_k * d + B0_k ≤ sin²(d / 2)` and `0 ≤ c_k ≤ sin²(d / 2)` on `[dLo, dHi]`,
where `A_k = aNum / eqDen`, `B0_k = b0Num / eqDen`, `c_k = cNum / eqDen`. -/
structure D2Eq8Row where
  k : Nat
  aNum : Int
  b0Num : Int
  cNum : Int
  dLoRaw : Int
  dHiRaw : Int
  depth : Nat
  deriving DecidableEq, Repr

/-- Verify one Eq. (8) row directly via M2's `CoordinateMVT.checkEq8Interval`. -/
def checkD2Eq8Row (B0 : Nat) (eqDen : Int) (row : D2Eq8Row) : Bool :=
  0 < eqDen &&
  1 ≤ row.k && 2 * row.k ≤ B0 &&
  0 ≤ row.cNum &&
  0 ≤ row.dLoRaw && row.dLoRaw ≤ row.dHiRaw &&
  if row.dLoRaw == 0 then
    row.aNum == 0 && row.b0Num ≤ 0 && row.cNum == 0
  else
    let aIv := FixedIv.ofFrac row.aNum eqDen
    let b0Iv := FixedIv.ofFrac row.b0Num eqDen
    let cIv := FixedIv.ofFrac row.cNum eqDen
    checkEq8Interval aIv b0Iv cIv row.depth ⟨⟨row.dLoRaw, row.dHiRaw⟩⟩

/-- One per-bucket Eq. (7)–(8) Cauchy-midpoint cut entry (`gam_raw`). -/
structure D2GamEntry where
  bktIdx : Nat
  uX : Nat
  uY : Nat
  side : Nat
  k : Nat
  wa100 : Nat
  wb100 : Nat
  wc100 : Nat
  wd100 : Nat
  gInt : Int
  deriving DecidableEq, Repr

/-- Verify one `D2GamEntry` against its bucket and Eq. (8) table. -/
def checkD2GamEntry (bkts : Array D2Bucket) (eq8Rows : Array D2Eq8Row) (g : D2GamEntry) : Bool :=
  g.bktIdx < bkts.size &&
  0 ≤ g.gInt &&
  0 < g.wa100 && 0 < g.wb100 && 0 < g.wc100 && 0 < g.wd100 &&
  g.wa100 + g.wb100 + g.wc100 + g.wd100 == 100 &&
  (let b := bkts.getD g.bktIdx ⟨0, 0, 0, 0, 0, 0⟩
   let k0 := (b.gX - g.uX) + b.L0 + g.uY
   let k1 := g.uX + b.L1 + (b.gY - g.uY)
   g.uX ≤ b.gX && g.uY ≤ b.gY &&
   ((g.side == 0 && g.k == k0 && k0 ≤ k1) ||
    (g.side == 1 && g.k == k1 && k1 ≤ k0)) &&
   eq8Rows.toList.any (fun r => r.k == g.k))

/-! ### Section 3: Structural Flux Conservation & Unified 2-Sector DP Checker -/

/-- Structural block kind inside a 2-deep sector transition:
- `c2`: ordinary `DSS + SSO` transition (`de = 0`),
- `c4`: single-ear `DSS + SSS + 2 SSO + SOO(gT)` transition (`de = 1`),
- `c6`: double-ear `DSS + 2 SSS + 3 SSO + SOO(gA) + SOO(gB)` (`de = 2, diag ∈ {0, 1}`). -/
inductive D2BlockKind where
  | c2
  | c4
  | c6 (diag : Bool)
  deriving DecidableEq, Repr

/-- Exact structural boundary-flux signature attached to every DAG node in a sector,
used to prove conservation across ALL paths simultaneously by structural induction
(eliminating single-path sampling). -/
structure D2NodeFlux where
  /-- Accumulated ear count (`C4 = +1`, `C6 = +2`). -/
  eCur : Nat
  /-- Whether `g ≥ g_min_max` has occurred along the prefix. -/
  hasH3 : Bool
  /-- Exact integer edge-balance vector across shared roles `(SD, SO, OO, IE, Phi, Eq78)`. -/
  fluxVec : Array Int
  deriving DecidableEq, Repr

/-- Componentwise array addition / subtraction helpers for flux conservation. -/
def vecAdd (a b : Array Int) : Array Int :=
  Array.ofFn fun i : Fin a.size => a[i] + b.getD i.val 0

def vecZero (n : Nat) : Array Int :=
  Array.replicate n 0

def vecEq (a b : Array Int) : Bool :=
  a.size == b.size && (List.range a.size).all fun i => a.getD i 0 == b.getD i 0

/-- One optional cut-chord upgrade `(ordFace, ordBnd, cutFace, cutBnd)` replacing
one ordinary `(SOO, BND)` pair with a cut-chord `(SOO_CUT, BND_CUT)` when `e1 = 1`. -/
structure D2CutOption where
  ordFaceIdx : Nat
  ordBndIdx : Nat
  cutFaceIdx : Nat
  cutBndIdx : Nat
  deriving DecidableEq, Repr

/-- One directed transition `src -> dst` in sector `sj ∈ {0, 1}` of a bucket DAG. -/
structure D2SectorTrans where
  src : Nat
  dst : Nat
  blockKind : D2BlockKind
  /-- Face indices into `faceBounds`. -/
  faceIdxs : Array Nat
  /-- Ordinary boundary indices into `bndOrdBounds`. -/
  bndIdxs : Array Nat
  /-- Optional cut-chord replacements (active only when `e1Flag = true`). -/
  cutOpts : Array D2CutOption
  /-- Exact integer `π`-coefficient numerator `lamSum + pvSum` over `den`. -/
  piAngleNum : Int
  /-- Exact local incidence-flux delta produced by this transition (`flux(dst) - flux(src)`). -/
  fluxDelta : Array Int
  deriving DecidableEq, Repr

/-- Endpoint `sooX` / `sooY` fan option connecting sectors `0` and `1` at port
`X` or `Y`. -/
structure D2EndpointFan where
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  cutOpts : Array D2CutOption
  fluxDelta : Array Int
  deriving DecidableEq, Repr

/-- Valid join compatibility record `(end0, end1, fanXIdx, fanYIdx)` for one bucket. -/
structure D2JoinSpec where
  end0 : Nat
  end1 : Nat
  fanXIdx : Nat
  fanYIdx : Nat
  deriving DecidableEq, Repr

/-- Complete serialized 2-sector DAG & join specification for one active bucket. -/
structure D2BucketDP where
  bucket : D2Bucket
  eTot : Nat
  portGe3 : Bool
  tableEntryId : Nat
  /-- Base SDD faces (`f_sddX`, `f_sddY`), base `π`-angle numerator, and Eq. (8) `B0` shift. -/
  baseFaceIdxs : Array Nat
  basePiAngleNum : Int
  baseB0Raw : Int
  baseFlux : Array Int
  /-- Sector `0` (`X -> Y`) node fluxes (`node 0` = root) and topological transitions. -/
  sec0Nodes : Array D2NodeFlux
  sec0Trans : Array D2SectorTrans
  /-- Sector `1` (`Y -> X`) node fluxes (`node 0` = root) and topological transitions. -/
  sec1Nodes : Array D2NodeFlux
  sec1Trans : Array D2SectorTrans
  /-- Endpoint fans at `X` and `Y`. -/
  fansX : Array D2EndpointFan
  fansY : Array D2EndpointFan
  /-- All compatible sector joins `(end0, end1, fanX, fanY)`. -/
  joins : Array D2JoinSpec
  deriving DecidableEq, Repr

/-- Complete `schema = 302` unified K3-B bundle certificate (`z_mode = 1` ONLY). -/
structure D2BundleCert where
  nTarget : Nat
  B : Nat
  K : Nat
  den : Int
  eqDen : Int
  gMaxCore : Nat
  gMaxTip : Nat
  gMinMax : Nat
  allowC4 : Bool
  allowC6 : Bool
  e1Flag : Bool
  flags : Nat
  /-- Explicit excluded buckets (`excl_bkts`) for multi-bundle partitions. -/
  exclBkts : List D2Bucket
  /-- Certified Eq. (8) table rows (may be empty when `gamEntries = []`). -/
  eq8Rows : Array D2Eq8Row
  /-- Per-bucket Eq. (7)–(8) Cauchy weights & nonnegative `gam` multipliers. -/
  gamEntries : Array D2GamEntry
  /-- Shared inherit-not-zero mother tables and per-entry sparse deltas. -/
  motherTables : Array (Array Int)
  tableEntries : Array D2TableEntry
  /-- Pre-certified M2 `FaceAndRadialOracle` face upper bounds (at scale `S`). -/
  faceBounds : Array Int
  /-- Pre-certified M2 `BoundaryOracle` ordinary boundary upper bounds (at scale `S`). -/
  bndOrdBounds : Array Int
  /-- Pre-certified M2 `BoundaryOracle` cut-chord upper bounds (at scale `S`). -/
  bndCutBounds : Array Int
  /-- All active bucket DP records in this bundle. -/
  bucketDPs : Array D2BucketDP
  deriving DecidableEq, Repr

/-- Sum of raw certified upper bounds indexed by `idxs`. -/
def sumIdxs (bounds : Array Int) : List Nat → Option Int
  | [] => some 0
  | idx :: rest =>
      if bounds.size ≤ idx then none
      else match sumIdxs bounds rest with
           | none => none
           | some acc => some (bounds.getD idx 0 + acc)

/-- Maximum single cut-chord upgrade `(H_cut + C_cut) - (H_ord + C_ord)` across
`cutOpts`. Returns `none` if `cutOpts` is empty or any index is out of bounds. -/
def maxCutUpgrade (faceBounds bndOrdBounds bndCutBounds : Array Int) :
    List D2CutOption → Option Int
  | [] => none
  | c :: rest =>
      if faceBounds.size ≤ c.ordFaceIdx || bndOrdBounds.size ≤ c.ordBndIdx ||
         faceBounds.size ≤ c.cutFaceIdx || bndCutBounds.size ≤ c.cutBndIdx then none
      else
        let delta := (faceBounds.getD c.cutFaceIdx 0 + bndCutBounds.getD c.cutBndIdx 0) -
                     (faceBounds.getD c.ordFaceIdx 0 + bndOrdBounds.getD c.ordBndIdx 0)
        match rest with
        | [] => some delta
        | _ =>
          match maxCutUpgrade faceBounds bndOrdBounds bndCutBounds rest with
          | none => none
          | some bestRest => some (max delta bestRest)

/-- Evaluate `(w0, optW1)` for one sector transition `tr` using certified M2 bounds. -/
def evalD2TransWeight (cert : D2BundleCert) (tr : D2SectorTrans) : Option (Int × Option Int) :=
  match sumIdxs cert.faceBounds tr.faceIdxs.toList,
        sumIdxs cert.bndOrdBounds tr.bndIdxs.toList with
  | some fSum, some bSum =>
      let ang : Int := if tr.piAngleNum == 0 then 0 else upperPiRat tr.piAngleNum cert.den
      let w0 := fSum + bSum + ang
      if cert.e1Flag && !tr.cutOpts.isEmpty then
        match maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds tr.cutOpts.toList with
        | none => none
        | some upg => some (w0, some (w0 + upg))
      else
        some (w0, none)
  | _, _ => none

/-- Evaluate `(v0, optV1)` for one endpoint fan (`sooX` or `sooY`). -/
def evalD2FanWeight (cert : D2BundleCert) (fan : D2EndpointFan) : Option (Int × Option Int) :=
  match sumIdxs cert.faceBounds fan.faceIdxs.toList,
        sumIdxs cert.bndOrdBounds fan.bndIdxs.toList with
  | some fSum, some bSum =>
      let v0 := fSum + bSum
      if cert.e1Flag && !fan.cutOpts.isEmpty then
        match maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds fan.cutOpts.toList with
        | none => none
        | some upg => some (v0, some (v0 + upg))
      else
        some (v0, none)
  | _, _ => none

/-- Update an optional maximum `Option Int` with a candidate value `cand`. -/
def optMax (cur : Option Int) (cand : Int) : Option Int :=
  match cur with
  | none => some cand
  | some v => some (max v cand)

/-- One forward DP relaxation step over a single sector transition `tr` on the
pair of DP tables `(dp0, dp1)` (indexed by node id, storing `cu = 0` and `cu = 1`
maximum weights). -/
def relaxD2Trans (cert : D2BundleCert) (st : Array (Option Int) × Array (Option Int))
    (tr : D2SectorTrans) : Option (Array (Option Int) × Array (Option Int)) :=
  let (dp0, dp1) := st
  if dp0.size ≤ tr.src || dp0.size ≤ tr.dst || tr.dst ≤ tr.src then none
  else
    match evalD2TransWeight cert tr with
    | none => none
    | some (w0, optW1) =>
        let dp0' :=
          match dp0.getD tr.src none with
          | none => dp0
          | some prev0 => dp0.set! tr.dst (optMax (dp0.getD tr.dst none) (prev0 + w0))
        let dp1a :=
          match dp1.getD tr.src none with
          | none => dp1
          | some prev1 => dp1.set! tr.dst (optMax (dp1.getD tr.dst none) (prev1 + w0))
        let dp1' :=
          match cert.e1Flag, optW1, dp0.getD tr.src none with
          | true, some w1, some prev0 =>
              dp1a.set! tr.dst (optMax (dp1a.getD tr.dst none) (prev0 + w1))
          | _, _, _ => dp1a
        some (dp0', dp1')

/-- Fold forward DP across all topological transitions of one sector (`sj ∈ {0, 1}`). -/
def runD2SectorDPAux (cert : D2BundleCert) :
    List D2SectorTrans → (Array (Option Int) × Array (Option Int)) →
    Option (Array (Option Int) × Array (Option Int))
  | [], st => some st
  | tr :: rest, st =>
      match relaxD2Trans cert st tr with
      | none => none
      | some st' => runD2SectorDPAux cert rest st'

def runD2SectorDP (cert : D2BundleCert) (nNodes : Nat) (trans : Array D2SectorTrans) :
    Option (Array (Option Int) × Array (Option Int)) :=
  if nNodes == 0 then none
  else
    let init0 := (Array.replicate nNodes none).set! 0 (some 0)
    let init1 := Array.replicate nNodes none
    runD2SectorDPAux cert trans.toList (init0, init1)

/-- Check block-kind allowance and local structural flux conservation on every
transition of a sector (`flux(src) + tr.fluxDelta == flux(dst)` and ear-count
accounting `eCur(dst) == eCur(src) + de`). -/
def blockEarDelta : D2BlockKind → Nat
  | .c2 => 0
  | .c4 => 1
  | .c6 _ => 2

def checkD2SectorConservation (allowC4 allowC6 : Bool) (fluxDim : Nat)
    (nodes : Array D2NodeFlux) (trans : Array D2SectorTrans) : Bool :=
  0 < nodes.size &&
  vecEq (nodes.getD 0 ⟨0, false, #[]⟩).fluxVec (vecZero fluxDim) &&
  (nodes.getD 0 ⟨0, false, #[]⟩).eCur == 0 &&
  nodes.toList.all (fun nd => nd.fluxVec.size == fluxDim) &&
  trans.toList.all fun tr =>
    tr.src < tr.dst && tr.dst < nodes.size &&
    tr.fluxDelta.size == fluxDim &&
    (match tr.blockKind with
     | .c2 => true
     | .c4 => allowC4
     | .c6 _ => allowC6) &&
    (let nSrc := nodes.getD tr.src ⟨0, false, #[]⟩
     let nDst := nodes.getD tr.dst ⟨0, false, #[]⟩
     nDst.eCur == nSrc.eCur + blockEarDelta tr.blockKind &&
     vecEq (vecAdd nSrc.fluxVec tr.fluxDelta) nDst.fluxVec)

/-- Check one bucket DP:
1. Structural flux conservation on both sectors (`sj = 0` and `sj = 1`) and exact
   zero-flux closure on every compatible join `(base + sec0(end0) + sec1(end1) + fanX + fanY == 0)`.
2. Exact forward DP on sectors `0` and `1`.
3. Strict negativity `< 0` on every compatible `(cu0, cu1, cx, cy)` join combination
   respecting `e0 + e1 == eTot`, `hasH3`, and `e1Flag`. -/
def checkD2BucketDP (cert : D2BundleCert) (bktDP : D2BucketDP) : Bool :=
  let fluxDim := bktDP.baseFlux.size
  bktDP.tableEntryId < cert.tableEntries.size &&
  checkD2SectorConservation cert.allowC4 cert.allowC6 fluxDim bktDP.sec0Nodes bktDP.sec0Trans &&
  checkD2SectorConservation cert.allowC4 cert.allowC6 fluxDim bktDP.sec1Nodes bktDP.sec1Trans &&
  bktDP.fansX.toList.all (fun f => f.fluxDelta.size == fluxDim) &&
  bktDP.fansY.toList.all (fun f => f.fluxDelta.size == fluxDim) &&
  match sumIdxs cert.faceBounds bktDP.baseFaceIdxs.toList,
        runD2SectorDP cert bktDP.sec0Nodes.size bktDP.sec0Trans,
        runD2SectorDP cert bktDP.sec1Nodes.size bktDP.sec1Trans with
  | some baseF, some (dp0_0, dp0_1), some (dp1_0, dp1_1) =>
      let baseAng := if bktDP.basePiAngleNum == 0 then 0
                     else upperPiRat bktDP.basePiAngleNum cert.den
      let baseB := baseF + baseAng + bktDP.baseB0Raw
      let hasH3 := 3 ≤ cert.gMinMax
      bktDP.joins.toList.all fun jn =>
        jn.end0 < bktDP.sec0Nodes.size &&
        jn.end1 < bktDP.sec1Nodes.size &&
        jn.fanXIdx < bktDP.fansX.size &&
        jn.fanYIdx < bktDP.fansY.size &&
        (let n0 := bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩
         let n1 := bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩
         let fX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
         let fY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
         let totFlux := vecAdd (vecAdd (vecAdd (vecAdd bktDP.baseFlux n0.fluxVec) n1.fluxVec)
                          fX.fluxDelta) fY.fluxDelta
         let joinActive :=
           n0.eCur + n1.eCur == bktDP.eTot &&
           (!hasH3 || bktDP.portGe3 || n0.hasH3 || n1.hasH3)
         vecEq totFlux (vecZero fluxDim) &&
         if !joinActive then true
         else
           match evalD2FanWeight cert fX, evalD2FanWeight cert fY with
           | some (vx0, optVx1), some (vy0, optVy1) =>
               let checkOpt (ov0 ov1 : Option Int) (vx vy : Int) : Bool :=
                 match ov0, ov1 with
                 | some v0, some v1 => baseB + v0 + v1 + vx + vy < 0
                 | _, _ => true
               if !cert.e1Flag then
                 checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy0
               else
                 -- Exact `cu0 + cu1 + cx + cy == 1` across all 4 cut placements
                 checkOpt (dp0_1.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy0 &&
                 checkOpt (dp0_0.getD jn.end0 none) (dp1_1.getD jn.end1 none) vx0 vy0 &&
                 (match optVx1 with
                  | none => true
                  | some vx1 => checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx1 vy0) &&
                 (match optVy1 with
                  | none => true
                  | some vy1 => checkOpt (dp0_0.getD jn.end0 none) (dp1_0.getD jn.end1 none) vx0 vy1)
           | _, _ => false)
  | _, _, _ => false

/-- Complete `schema = 302` bundle verifier (`z_mode = 1` ONLY). -/
def checkD2Bundle (cert : D2BundleCert) : Bool :=
  0 < cert.den &&
  0 < cert.eqDen &&
  cert.B + cert.K + 2 == cert.nTarget &&
  validD2Flags cert.flags &&
  (let B0 := cert.B - (if cert.e1Flag then 1 else 0)
   let activeBkts := cert.bucketDPs.map (fun b => b.bucket)
   cert.eq8Rows.toList.all (checkD2Eq8Row B0 cert.eqDen) &&
   cert.gamEntries.toList.all (checkD2GamEntry activeBkts cert.eq8Rows) &&
   cert.tableEntries.toList.all (fun te => (materializeD2Table cert.motherTables te).isSome) &&
   cert.bucketDPs.toList.all (checkD2BucketDP cert))

/-- Exact `excl_bkts` complement-set cover check across one bundle:
every `b ∈ expectedBkts` is either certified in `cert.bucketDPs` or explicitly
listed in `cert.exclBkts`. -/
def checkD2BucketComplement (expectedBkts : List D2Bucket) (cert : D2BundleCert) : Bool :=
  let active := cert.bucketDPs.toList.map (fun b => b.bucket)
  expectedBkts.all fun b => active.contains b || cert.exclBkts.contains b

/-- Exact multi-bundle bucket partition completeness check: every `b ∈ expectedBkts`
is actively certified in at least one bundle of `bundles`. -/
def checkD2BundlePartition (expectedBkts : List D2Bucket) (bundles : List D2BundleCert) : Bool :=
  expectedBkts.all fun b =>
    bundles.any fun cert => (cert.bucketDPs.toList.map (fun x => x.bucket)).contains b

/-! ### Section 4: Eq. (7)–(8) Geometric & Structural Conservation Theorems -/

noncomputable section

/-- **4-Term Cauchy-Schwarz Inequality** (pure algebraic sum-of-squares proof,
no square roots required): for positive weights summing to `1`,
`(d1 + d2 + d3 + d4)² ≤ d1²/wa + d2²/wb + d3²/wc + d4²/wd`. -/
theorem cauchy_schwarz_four {d1 d2 d3 d4 wa wb wc wd : ℝ}
    (hwa : 0 < wa) (hwb : 0 < wb) (hwc : 0 < wc) (hwd : 0 < wd)
    (hsum : wa + wb + wc + wd = 1) :
    (d1 + d2 + d3 + d4) ^ 2 ≤
      d1 ^ 2 / wa + d2 ^ 2 / wb + d3 ^ 2 / wc + d4 ^ 2 / wd := by
  have hdiff :
      (wa + wb + wc + wd) * (d1 ^ 2 / wa + d2 ^ 2 / wb + d3 ^ 2 / wc + d4 ^ 2 / wd) -
        (d1 + d2 + d3 + d4) ^ 2 =
      (d1 * wb - d2 * wa) ^ 2 / (wa * wb) +
      (d1 * wc - d3 * wa) ^ 2 / (wa * wc) +
      (d1 * wd - d4 * wa) ^ 2 / (wa * wd) +
      (d2 * wc - d3 * wb) ^ 2 / (wb * wc) +
      (d2 * wd - d4 * wb) ^ 2 / (wb * wd) +
      (d3 * wd - d4 * wc) ^ 2 / (wc * wd) := by
    field_simp [hwa.ne', hwb.ne', hwc.ne', hwd.ne']
    ring
  have hnonneg : 0 ≤
      (d1 * wb - d2 * wa) ^ 2 / (wa * wb) +
      (d1 * wc - d3 * wa) ^ 2 / (wa * wc) +
      (d1 * wd - d4 * wa) ^ 2 / (wa * wd) +
      (d2 * wc - d3 * wb) ^ 2 / (wb * wc) +
      (d2 * wd - d4 * wb) ^ 2 / (wb * wd) +
      (d3 * wd - d4 * wc) ^ 2 / (wc * wd) := by
    positivity
  rw [hsum, one_mul] at hdiff
  linarith

/-- **Standalone Eq. (7)–(8) Midpoint Chord-Distance Bound**:
along the 4-segment path `O_X — X — D_0 — D_1 — Y — O_Y` with triangle-inequality
length lower bound `L ≤ d1 + d2 + d3 + d4`, radii `sX, sY ≥ m > 0`, chord-angle
`δ` with `L² ≥ sX² + sY² - 2 sX sY cos δ`, and Eq. (8) minorants
`A * δ + B0 ≤ sin²(δ / 2)` and `0 ≤ c ≤ sin²(δ / 2)`:
`d1²/wa + d2²/wb + d3²/wc + d4²/wd ≥ 4 m² (A δ + B0) + 4 m c ((sX - m) + (sY - m))`. -/
theorem eq78_cauchy_midpoint_bound
    {d1 d2 d3 d4 wa wb wc wd L sX sY m δ A B0 c : ℝ}
    (hwa : 0 < wa) (hwb : 0 < wb) (hwc : 0 < wc) (hwd : 0 < wd)
    (hsum : wa + wb + wc + wd = 1)
    (hL0 : 0 ≤ L) (htri : L ≤ d1 + d2 + d3 + d4)
    (hm : 0 < m) (hsX : m ≤ sX) (hsY : m ≤ sY)
    (hcos : sX ^ 2 + sY ^ 2 - 2 * sX * sY * Real.cos δ ≤ L ^ 2)
    (hAff : A * δ + B0 ≤ sinHalfSq δ)
    (hc0 : 0 ≤ c) (hcLe : c ≤ sinHalfSq δ) :
    4 * m ^ 2 * (A * δ + B0) + 4 * m * c * ((sX - m) + (sY - m)) ≤
      d1 ^ 2 / wa + d2 ^ 2 / wb + d3 ^ 2 / wc + d4 ^ 2 / wd := by
  have hcs := cauchy_schwarz_four (d1 := d1) (d2 := d2) (d3 := d3) (d4 := d4)
    hwa hwb hwc hwd hsum
  have hLsq : L ^ 2 ≤ (d1 + d2 + d3 + d4) ^ 2 := by nlinarith
  have hsin : 4 * sX * sY * sinHalfSq δ ≤ sX ^ 2 + sY ^ 2 - 2 * sX * sY * Real.cos δ := by
    rw [sinHalfSq_eq]
    nlinarith [sq_nonneg (sX - sY)]
  have hprod : m * ((sX - m) + (sY - m)) ≤ sX * sY - m ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsX) (sub_nonneg.mpr hsY)]
  have hstep1 : 4 * m ^ 2 * (A * δ + B0) ≤ 4 * m ^ 2 * sinHalfSq δ :=
    mul_le_mul_of_nonneg_left hAff (by positivity)
  have hstep2 : 4 * m * c * ((sX - m) + (sY - m)) ≤ 4 * (sX * sY - m ^ 2) * sinHalfSq δ := by
    have hrad0 : 0 ≤ (sX - m) + (sY - m) := by linarith
    have h1 : 4 * m * c * ((sX - m) + (sY - m)) ≤ 4 * m * sinHalfSq δ * ((sX - m) + (sY - m)) := by
      have := mul_le_mul_of_nonneg_left hcLe (show 0 ≤ 4 * m by positivity)
      have := mul_le_mul_of_nonneg_right this hrad0
      linarith
    have hsin0 : 0 ≤ sinHalfSq δ := hc0.trans hcLe
    have h2 : 4 * m * sinHalfSq δ * ((sX - m) + (sY - m)) ≤ 4 * (sX * sY - m ^ 2) * sinHalfSq δ := by
      nlinarith
    exact h1.trans h2
  linarith

/-- Soundness of `checkD2Eq8Row` directly delegating to M2 `CoordinateMVT.checkEq8Interval_sound`. -/
theorem checkD2Eq8Row_sound {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hchk : checkD2Eq8Row B0 eqDen row = true)
    {d : ℝ} (hdLo : (row.dLoRaw : ℝ) / (S : ℝ) ≤ d) (hdHi : d ≤ (row.dHiRaw : ℝ) / (S : ℝ)) :
    ((row.aNum : ℝ) / (eqDen : ℝ)) * d + (row.b0Num : ℝ) / (eqDen : ℝ) ≤ sinHalfSq d ∧
    0 ≤ (row.cNum : ℝ) / (eqDen : ℝ) ∧
    (row.cNum : ℝ) / (eqDen : ℝ) ≤ sinHalfSq d := by
  unfold checkD2Eq8Row at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hdenPos, _⟩, _⟩, hcNonneg⟩, _⟩, _⟩, hbody⟩ := hchk
  have hdenNe : eqDen ≠ 0 := ne_of_gt hdenPos
  have hcReal : 0 ≤ (row.cNum : ℝ) / (eqDen : ℝ) :=
    div_nonneg (by exact_mod_cast hcNonneg) (by exact_mod_cast hdenPos.le)
  have hsinNonneg : 0 ≤ sinHalfSq d := sq_nonneg _
  by_cases hz : row.dLoRaw == 0
  · simp only [hz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
    obtain ⟨⟨ha0, hb0⟩, hc0⟩ := hbody
    have hbReal : (row.b0Num : ℝ) / (eqDen : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb0) (by exact_mod_cast hdenPos.le)
    simp only [ha0, hc0, Int.cast_zero, zero_div, zero_mul, zero_add]
    exact ⟨hbReal.trans hsinNonneg, le_rfl, hsinNonneg⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hbody
    have hres := checkEq8Interval_sound
      (FixedIv.ofFrac_contains hdenNe)
      (FixedIv.ofFrac_contains hdenNe)
      (FixedIv.ofFrac_contains hdenNe)
      row.depth ⟨⟨row.dLoRaw, row.dHiRaw⟩⟩ hbody ⟨hdLo, hdHi⟩
    exact ⟨hres.1, hcReal, hres.2⟩

/-- Helper lemma: `vecAdd` is associative and `vecZero` is its left identity. -/
theorem vecEq_iff {a b : Array Int} :
    vecEq a b = true ↔ a.size = b.size ∧ ∀ i < a.size, a.getD i 0 = b.getD i 0 := by
  unfold vecEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]

theorem vecAdd_size (a b : Array Int) : (vecAdd a b).size = a.size := by
  simp [vecAdd]

theorem vecAdd_getD {a b : Array Int} {i : Nat} (hi : i < a.size) :
    (vecAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  have hiA : i < a.size := hi
  have hiV : i < (vecAdd a b).size := by rw [vecAdd_size]; exact hi
  simp [vecAdd, Array.getD, hiA]

/-- **Structural Sector-Path Conservation Theorem**:
for ANY directed path `path` of transitions from root `0` to `endNode` in a
conserved sector (`checkD2SectorConservation = true`), the sum of all local
transition flux deltas along `path` equals `nodes[endNode].fluxVec`, and the sum
of ear deltas `blockEarDelta` equals `nodes[endNode].eCur`.
(Proves conservation for ALL exponentially many paths in the DAG simultaneously.) -/
theorem d2_sector_path_flux_telescoping {allowC4 allowC6 : Bool} {fluxDim : Nat}
    {nodes : Array D2NodeFlux} {trans : Array D2SectorTrans}
    (hcons : checkD2SectorConservation allowC4 allowC6 fluxDim nodes trans = true) :
    ∀ (path : List D2SectorTrans) (endNode : Nat),
      (∀ tr ∈ path, tr ∈ trans.toList) →
      path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
        some endNode →
      endNode < nodes.size ∧
      (path.map (fun tr => blockEarDelta tr.blockKind)).sum =
        (nodes.getD endNode ⟨0, false, #[]⟩).eCur ∧
      ∀ k < fluxDim,
        (path.map (fun tr => tr.fluxDelta.getD k 0)).sum =
          (nodes.getD endNode ⟨0, false, #[]⟩).fluxVec.getD k 0 := by
  unfold checkD2SectorConservation at hcons
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcons
  obtain ⟨⟨⟨⟨hpos, hzero0⟩, he0⟩, hnodesDim⟩, htransAll⟩ := hcons
  have hzero0' := vecEq_iff.mp hzero0
  -- Prove by reverse induction (`List.reverseRecOn`) on `path`
  intro path
  induction path using List.reverseRecOn with
  | nil =>
    intro endNode _ hwalk
    simp only [List.foldl_nil, Option.some.injEq] at hwalk
    subst hwalk
    refine ⟨hpos, by rw [List.map_nil, List.sum_nil]; exact he0.symm, fun k hk => ?_⟩
    have hdim0 : (nodes.getD 0 ⟨0, false, #[]⟩).fluxVec.size = fluxDim := by
      have h0mem : nodes[0] ∈ nodes.toList := Array.getElem_mem_toList hpos
      have hd := List.all_eq_true.mp hnodesDim nodes[0] h0mem
      simpa [Array.getD, hpos] using hd
    have hzk := hzero0'.2 k (by rw [hdim0]; exact hk)
    have hrep : (vecZero fluxDim).getD k 0 = 0 := by
      simp [vecZero, Array.getD, hk]
    rw [List.map_nil, List.sum_nil, hzk, hrep]
  | append_singleton prefixPath lastTr ih =>
    intro endNode hmem hwalk
    rw [List.foldl_append] at hwalk
    cases hmid : prefixPath.foldl
        (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) with
    | none =>
      simp only [hmid, List.foldl_cons, List.foldl_nil] at hwalk
      cases hwalk
    | some midNode =>
      simp only [hmid, List.foldl_cons, List.foldl_nil] at hwalk
      have hsrcEq : midNode = lastTr.src := by
        by_cases h : (some midNode == some lastTr.src) = true
        · simpa using h
        · have hf : (some midNode == some lastTr.src) = false := Bool.eq_false_iff.mpr h
          simp [hf] at hwalk
      subst hsrcEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hwalk
      subst hwalk
      have hpre := ih lastTr.src (fun x hx => hmem x (List.mem_append_left _ hx)) hmid
      have hlastMem : lastTr ∈ trans.toList := hmem lastTr (List.mem_append_right _ List.mem_cons_self)
      have htrOk := List.all_eq_true.mp htransAll lastTr hlastMem
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrOk
      obtain ⟨⟨⟨⟨_, hdstLt⟩, _⟩, _⟩, ⟨heStep, hfluxStep⟩⟩ := htrOk
      have hfluxStep' := vecEq_iff.mp hfluxStep
      have hsrcDim : (nodes.getD lastTr.src ⟨0, false, #[]⟩).fluxVec.size = fluxDim := by
        have hsmem : nodes[lastTr.src]'hpre.1 ∈ nodes.toList := Array.getElem_mem_toList hpre.1
        have hd := List.all_eq_true.mp hnodesDim _ hsmem
        simpa [Array.getD, hpre.1] using hd
      refine ⟨hdstLt, ?_, fun k hk => ?_⟩
      · rw [List.map_append, List.sum_append, hpre.2.1]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact heStep.symm
      · rw [List.map_append, List.sum_append, hpre.2.2 k hk]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hkSrc : k < (nodes.getD lastTr.src ⟨0, false, #[]⟩).fluxVec.size := by
          rw [hsrcDim]; exact hk
        have hadd := vecAdd_getD (a := (nodes.getD lastTr.src ⟨0, false, #[]⟩).fluxVec)
          (b := lastTr.fluxDelta) hkSrc
        have hstepK := hfluxStep'.2 k (by rw [vecAdd_size]; exact hkSrc)
        rw [hadd] at hstepK
        exact hstepK

/-! ### Section 5: Forward Sector DP Soundness & M2 Oracle Binding -/

theorem upperPiRat_ge {num den : Int} (hden : den ≠ 0) :
    ((num : ℝ) / (den : ℝ)) * Real.pi ≤ (upperPiRat num den : ℝ) / (S : ℝ) := by
  unfold upperPiRat
  exact (FixedIv.mul_contains (FixedIv.ofFrac_contains hden) FixedIv.pi_contains).2

theorem sumIdxs_sound {bounds : Array Int} {vals : Nat → ℝ}
    (hb : ∀ idx < bounds.size, vals idx ≤ (bounds.getD idx 0 : ℝ) / (S : ℝ)) :
    ∀ {idxs : List Nat} {acc : Int},
      sumIdxs bounds idxs = some acc →
      (idxs.map vals).sum ≤ (acc : ℝ) / (S : ℝ) := by
  intro idxs
  induction idxs with
  | nil => intro acc h; simp only [sumIdxs, Option.some.injEq] at h; subst h; simp
  | cons idx rest ih =>
    intro acc h
    simp only [sumIdxs] at h
    by_cases hlt : bounds.size ≤ idx
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      cases hrec : sumIdxs bounds rest with
      | none => simp [hrec] at h
      | some sub =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have h1 := hb idx (Nat.lt_of_not_ge hlt)
        have h2 := ih hrec
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith

theorem maxCutUpgrade_sound {faceBounds bndOrdBounds bndCutBounds : Array Int}
    {opts : List D2CutOption} {upg : Int}
    (h : maxCutUpgrade faceBounds bndOrdBounds bndCutBounds opts = some upg)
    {c : D2CutOption} (hc : c ∈ opts) :
    c.ordFaceIdx < faceBounds.size ∧ c.ordBndIdx < bndOrdBounds.size ∧
    c.cutFaceIdx < faceBounds.size ∧ c.cutBndIdx < bndCutBounds.size ∧
    (faceBounds.getD c.cutFaceIdx 0 + bndCutBounds.getD c.cutBndIdx 0) -
      (faceBounds.getD c.ordFaceIdx 0 + bndOrdBounds.getD c.ordBndIdx 0) ≤ upg := by
  induction opts generalizing upg with
  | nil => cases hc
  | cons hd rest ih =>
    simp only [maxCutUpgrade] at h
    by_cases hbad : faceBounds.size ≤ hd.ordFaceIdx ∨ bndOrdBounds.size ≤ hd.ordBndIdx ∨
        faceBounds.size ≤ hd.cutFaceIdx ∨ bndCutBounds.size ≤ hd.cutBndIdx
    · have hbadB : (decide (faceBounds.size ≤ hd.ordFaceIdx) ||
          decide (bndOrdBounds.size ≤ hd.ordBndIdx) ||
          decide (faceBounds.size ≤ hd.cutFaceIdx) ||
          decide (bndCutBounds.size ≤ hd.cutBndIdx)) = true := by
        rcases hbad with h1 | h2 | h3 | h4
        · simp [h1]
        · simp [h2]
        · simp [h3]
        · simp [h4]
      simp [hbadB] at h
    · push Not at hbad
      have hbadB : (decide (faceBounds.size ≤ hd.ordFaceIdx) ||
          decide (bndOrdBounds.size ≤ hd.ordBndIdx) ||
          decide (faceBounds.size ≤ hd.cutFaceIdx) ||
          decide (bndCutBounds.size ≤ hd.cutBndIdx)) = false := by
        simp [Nat.not_le.mpr hbad.1, Nat.not_le.mpr hbad.2.1,
              Nat.not_le.mpr hbad.2.2.1, Nat.not_le.mpr hbad.2.2.2]
      simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at h
      cases hrest : rest with
      | nil =>
        simp only [hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hc with rfl | hm
        · exact ⟨hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2, le_rfl⟩
        · simp [hrest] at hm
      | cons rhd rtl =>
        rw [hrest] at h
        cases hrec : maxCutUpgrade faceBounds bndOrdBounds bndCutBounds (rhd :: rtl) with
        | none => simp [hrec] at h
        | some bestRest =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.mp hc with rfl | hm
          · exact ⟨hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2, le_max_left _ _⟩
          · rw [← hrest] at hrec
            have hsub := ih hrec hm
            exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.trans (le_max_right _ _)⟩

/-- Soundness of the M2-certified face, ordinary-boundary, and cut-boundary upper
bound arrays inside a `D2BundleCert`. -/
structure D2OracleValid (cert : D2BundleCert)
    (faceVal bndOrdVal bndCutVal : Nat → ℝ) : Prop where
  face_le : ∀ idx < cert.faceBounds.size,
    faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndOrd_le : ∀ idx < cert.bndOrdBounds.size,
    bndOrdVal idx ≤ (cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndCut_le : ∀ idx < cert.bndCutBounds.size,
    bndCutVal idx ≤ (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Direct constructor of `D2OracleValid` from M2 `FaceSpec` and `BoundarySpec`
certificates (ordinary `C_ij` and cut-chord `D_cut`). -/
theorem d2OracleValid_of_m2_oracles {cert : D2BundleCert}
    {faceVal bndOrdVal bndCutVal : Nat → ℝ}
    (faceSpec : Nat → FaceSpec)
    (bndOrdSpec : Nat → BoundarySpec) (bndCutSpec : Nat → BoundarySpec)
    (hFace : ∀ idx < cert.faceBounds.size,
      ∃ ρ t0 t1 t2, FaceDomain (faceSpec idx).ordered ρ t0 t1 t2 ∧
        faceVal idx ≤ faceObj (faceSpec idx) ρ t0 t1 t2 ∧
        faceObj (faceSpec idx) ρ t0 t1 t2 ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hOrd : ∀ idx < cert.bndOrdBounds.size,
      ∃ si sj d etaI, BoundaryDomain (bndOrdSpec idx) si sj d etaI ∧
        bndOrdVal idx ≤ boundaryObj (bndOrdSpec idx) si sj
          (betaOfS ((bndOrdSpec idx).qNum / (bndOrdSpec idx).qDen) si)
          (betaOfS ((bndOrdSpec idx).qNum / (bndOrdSpec idx).qDen) sj) d etaI ∧
        boundaryObj (bndOrdSpec idx) si sj
          (betaOfS ((bndOrdSpec idx).qNum / (bndOrdSpec idx).qDen) si)
          (betaOfS ((bndOrdSpec idx).qNum / (bndOrdSpec idx).qDen) sj) d etaI ≤
          (cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hCut : ∀ idx < cert.bndCutBounds.size,
      ∃ si sj d etaI, BoundaryDomain (bndCutSpec idx) si sj d etaI ∧
        bndCutVal idx ≤ boundaryObj (bndCutSpec idx) si sj
          (betaOfS ((bndCutSpec idx).qNum / (bndCutSpec idx).qDen) si)
          (betaOfS ((bndCutSpec idx).qNum / (bndCutSpec idx).qDen) sj) d etaI ∧
        boundaryObj (bndCutSpec idx) si sj
          (betaOfS ((bndCutSpec idx).qNum / (bndCutSpec idx).qDen) si)
          (betaOfS ((bndCutSpec idx).qNum / (bndCutSpec idx).qDen) sj) d etaI ≤
          (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)) :
    D2OracleValid cert faceVal bndOrdVal bndCutVal where
  face_le idx hlt := by obtain ⟨_, _, _, _, _, h1, h2⟩ := hFace idx hlt; exact h1.trans h2
  bndOrd_le idx hlt := by obtain ⟨_, _, _, _, _, h1, h2⟩ := hOrd idx hlt; exact h1.trans h2
  bndCut_le idx hlt := by obtain ⟨_, _, _, _, _, h1, h2⟩ := hCut idx hlt; exact h1.trans h2

/-- Option-max monotonicity helpers for proving forward sector DP soundness. -/
def OptLe (v : Int) : Option Int → Prop
  | none => False
  | some m => v ≤ m

theorem optLe_optMax_left {cur : Option Int} {cand v : Int} (h : OptLe v cur) :
    OptLe v (optMax cur cand) := by
  cases cur with
  | none => exact False.elim h
  | some m => exact h.trans (le_max_left m cand)

theorem optLe_optMax_right (cur : Option Int) {cand v : Int} (h : v ≤ cand) :
    OptLe v (optMax cur cand) := by
  cases cur with
  | none => exact h
  | some m => exact h.trans (le_max_right m cand)

theorem relaxD2Trans_monotone {cert : D2BundleCert}
    {st st' : Array (Option Int) × Array (Option Int)} {tr : D2SectorTrans}
    (hrel : relaxD2Trans cert st tr = some st') :
    st'.1.size = st.1.size ∧ st'.2.size = st.2.size ∧
    (∀ i v, OptLe v (st.1.getD i none) → OptLe v (st'.1.getD i none)) ∧
    (∀ i v, OptLe v (st.2.getD i none) → OptLe v (st'.2.getD i none)) := by
  rcases st with ⟨dp0, dp1⟩
  unfold relaxD2Trans at hrel
  by_cases hbad : dp0.size ≤ tr.src ∨ dp0.size ≤ tr.dst ∨ tr.dst ≤ tr.src
  · have hbadB : (decide (dp0.size ≤ tr.src) || decide (dp0.size ≤ tr.dst) ||
        decide (tr.dst ≤ tr.src)) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp [hbadB] at hrel
  · push Not at hbad
    have hbadB : (decide (dp0.size ≤ tr.src) || decide (dp0.size ≤ tr.dst) ||
        decide (tr.dst ≤ tr.src)) = false := by
      simp [Nat.not_le.mpr hbad.1, Nat.not_le.mpr hbad.2.1, Nat.not_le.mpr hbad.2.2]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hrel
    cases hew : evalD2TransWeight cert tr with
    | none => simp [hew] at hrel
    | some pair =>
      rcases pair with ⟨w0, optW1⟩
      simp only [hew, Option.some.injEq] at hrel
      subst hrel
      have hsetMon : ∀ (arr : Array (Option Int)) (idx : Nat) (cand : Int),
          (arr.set! idx (optMax (arr.getD idx none) cand)).size = arr.size ∧
          ∀ i v, OptLe v (arr.getD i none) →
            OptLe v ((arr.set! idx (optMax (arr.getD idx none) cand)).getD i none) := by
        intro arr idx cand
        by_cases hidx : idx < arr.size
        · refine ⟨by simp [Array.set!, Array.setIfInBounds, hidx], fun i v hv => ?_⟩
          by_cases hieq : i = idx
          · subst hieq
            have hget : (arr.set! i (optMax (arr.getD i none) cand)).getD i none =
                optMax (arr.getD i none) cand := by
              simp [Array.set!, Array.setIfInBounds, hidx, Array.getD]
            rw [hget]
            exact optLe_optMax_left hv
          · have hget : (arr.set! idx (optMax (arr.getD idx none) cand)).getD i none =
                arr.getD i none := by
              simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte, Array.getD,
                Array.size_set]
              by_cases hi : i < arr.size
              · simp [hi, Array.getElem_set_ne _ _ (Ne.symm hieq)]
              · simp [hi]
            rw [hget]; exact hv
        · refine ⟨by simp [Array.set!, Array.setIfInBounds, hidx], fun i v hv => ?_⟩
          simpa [Array.set!, Array.setIfInBounds, hidx] using hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases h0 : dp0.getD tr.src none with
        | none => rfl
        | some p0 => exact (hsetMon dp0 tr.dst (p0 + w0)).1
      · cases h1 : dp1.getD tr.src none with
        | none =>
          cases he1 : cert.e1Flag <;> cases optW1 <;> cases dp0.getD tr.src none <;>
            simp [Array.set!, Array.setIfInBounds]
          split_ifs <;> simp
        | some p1 =>
          have hs1 := (hsetMon dp1 tr.dst (p1 + w0)).1
          cases he1 : cert.e1Flag <;> cases optW1 <;> cases dp0.getD tr.src none
          all_goals dsimp only
          all_goals try exact hs1
          exact (hsetMon _ tr.dst _).1.trans hs1
      · intro i v hv
        cases h0 : dp0.getD tr.src none with
        | none => exact hv
        | some p0 => exact (hsetMon dp0 tr.dst (p0 + w0)).2 i v hv
      · intro i v hv
        have hstepA : OptLe v ((match dp1.getD tr.src none with
            | none => dp1
            | some prev1 => dp1.set! tr.dst (optMax (dp1.getD tr.dst none) (prev1 + w0))).getD i none) := by
          cases h1 : dp1.getD tr.src none with
          | none => exact hv
          | some p1 => exact (hsetMon dp1 tr.dst (p1 + w0)).2 i v hv
        cases he1 : cert.e1Flag <;> cases optW1 <;> cases dp0.getD tr.src none
        all_goals dsimp only
        all_goals try exact hstepA
        exact (hsetMon _ tr.dst _).2 i v hstepA

theorem runD2SectorDPAux_monotone {cert : D2BundleCert} :
    ∀ {trans : List D2SectorTrans} {st st' : Array (Option Int) × Array (Option Int)},
      runD2SectorDPAux cert trans st = some st' →
      st'.1.size = st.1.size ∧ st'.2.size = st.2.size ∧
      (∀ i v, OptLe v (st.1.getD i none) → OptLe v (st'.1.getD i none)) ∧
      (∀ i v, OptLe v (st.2.getD i none) → OptLe v (st'.2.getD i none)) := by
  intro trans
  induction trans with
  | nil =>
    intro st st' h; simp only [runD2SectorDPAux, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩
  | cons tr rest ih =>
    intro st st' h
    simp only [runD2SectorDPAux] at h
    cases h1 : relaxD2Trans cert st tr with
    | none => simp [h1] at h
    | some st1 =>
      simp only [h1] at h
      have m1 := relaxD2Trans_monotone h1
      have m2 := ih h
      exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1,
        fun i v hv => m2.2.2.1 i v (m1.2.2.1 i v hv),
        fun i v hv => m2.2.2.2 i v (m1.2.2.2 i v hv)⟩

/-- One step of forward DP relaxation captures the exact transition weight `(w0, optW1)`
for both `cu = 0 -> 0`, `cu = 1 -> 1`, and `cu = 0 -> 1` (when `e1Flag = true`). -/
theorem relaxD2Trans_step {cert : D2BundleCert}
    {dp0 dp1 dp0' dp1' : Array (Option Int)} {tr : D2SectorTrans}
    (hsz1 : dp1.size = dp0.size)
    (hrel : relaxD2Trans cert (dp0, dp1) tr = some (dp0', dp1'))
    {w0 : Int} {optW1 : Option Int} (hew : evalD2TransWeight cert tr = some (w0, optW1)) :
    (∀ v, OptLe v (dp0.getD tr.src none) → OptLe (v + w0) (dp0'.getD tr.dst none)) ∧
    (∀ v, OptLe v (dp1.getD tr.src none) → OptLe (v + w0) (dp1'.getD tr.dst none)) ∧
    (∀ w1 v, cert.e1Flag = true → optW1 = some w1 →
      OptLe v (dp0.getD tr.src none) → OptLe (v + w1) (dp1'.getD tr.dst none)) := by
  unfold relaxD2Trans at hrel
  by_cases hbad : dp0.size ≤ tr.src ∨ dp0.size ≤ tr.dst ∨ tr.dst ≤ tr.src
  · have hbadB : (decide (dp0.size ≤ tr.src) || decide (dp0.size ≤ tr.dst) ||
        decide (tr.dst ≤ tr.src)) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp [hbadB] at hrel
  · push Not at hbad
    have hbadB : (decide (dp0.size ≤ tr.src) || decide (dp0.size ≤ tr.dst) ||
        decide (tr.dst ≤ tr.src)) = false := by
      simp [Nat.not_le.mpr hbad.1, Nat.not_le.mpr hbad.2.1, Nat.not_le.mpr hbad.2.2]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte, hew, Option.some.injEq, Prod.mk.injEq] at hrel
    rcases hrel with ⟨rfl, rfl⟩
    have hdst0 : tr.dst < dp0.size := hbad.2.1
    have hdst1 : tr.dst < dp1.size := hsz1.symm ▸ hdst0
    have hgetSet : ∀ (arr : Array (Option Int)) (idx : Nat) (val : Option Int),
        idx < arr.size → (arr.set! idx val).getD idx none = val := by
      intro arr idx val hlt
      simp [Array.set!, Array.setIfInBounds, hlt, Array.getD]
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      cases h0 : dp0.getD tr.src none with
      | none => rw [h0] at hv; exact False.elim hv
      | some p0 =>
        rw [h0] at hv
        change v ≤ p0 at hv
        rw [hgetSet dp0 tr.dst _ hdst0]
        exact optLe_optMax_right _ (by omega)
    · intro v hv
      cases h1 : dp1.getD tr.src none with
      | none => rw [h1] at hv; exact False.elim hv
      | some p1 =>
        rw [h1] at hv
        change v ≤ p1 at hv
        set dp1a := dp1.set! tr.dst (optMax (dp1.getD tr.dst none) (p1 + w0))
        have hstepA : OptLe (v + w0) (dp1a.getD tr.dst none) := by
          rw [hgetSet dp1 tr.dst _ hdst1]
          exact optLe_optMax_right _ (by omega)
        have hszA : tr.dst < dp1a.size := by
          simp [dp1a, Array.setIfInBounds, hdst1]
        cases he1 : cert.e1Flag <;> cases optW1 <;> cases dp0.getD tr.src none
        all_goals dsimp only
        all_goals try exact hstepA
        rw [hgetSet dp1a tr.dst _ hszA]
        exact optLe_optMax_left hstepA
    · intro w1 v he1 hw1 hv
      rw [he1, hw1]
      cases h0 : dp0.getD tr.src none with
      | none => rw [h0] at hv; exact False.elim hv
      | some p0 =>
        rw [h0] at hv
        change v ≤ p0 at hv
        set dp1a := match dp1.getD tr.src none with
          | none => dp1
          | some prev1 => dp1.set! tr.dst (optMax (dp1.getD tr.dst none) (prev1 + w0))
        have hszA : tr.dst < dp1a.size := by
          cases h1 : dp1.getD tr.src none with
          | none => simpa [dp1a, h1] using hdst1
          | some p1 => simp [dp1a, h1, Array.set!, Array.setIfInBounds, hdst1]
        dsimp only
        rw [hgetSet dp1a tr.dst _ hszA]
        exact optLe_optMax_right _ (by omega)

/-- Subsequence relation: every step of a topological DAG path appears in order
inside the transition list `trans`. -/
inductive IsSubseq {α : Type*} : List α → List α → Prop
  | nil (l : List α) : IsSubseq [] l
  | skip {a : α} {xs ys : List α} : IsSubseq xs ys → IsSubseq xs (a :: ys)
  | cons {a : α} {xs ys : List α} : IsSubseq xs ys → IsSubseq (a :: xs) (a :: ys)

/-- Real weight of one sector transition `tr` with optional cut-chord choice `optCut`. -/
def evalD2TransReal (cert : D2BundleCert) (faceVal bndOrdVal bndCutVal : Nat → ℝ)
    (tr : D2SectorTrans) (optCut : Option D2CutOption) : ℝ :=
  let ang : ℝ := if tr.piAngleNum == 0 then 0 else ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi
  let base := (tr.faceIdxs.toList.map faceVal).sum +
              (tr.bndIdxs.toList.map bndOrdVal).sum + ang
  match optCut with
  | none => base
  | some c =>
      base + (faceVal c.cutFaceIdx + bndCutVal c.cutBndIdx) -
             (faceVal c.ordFaceIdx + bndOrdVal c.ordBndIdx)

/-- Real weight of one endpoint fan `fan` with optional cut-chord choice `optCut`. -/
def evalD2FanReal (faceVal bndOrdVal bndCutVal : Nat → ℝ)
    (fan : D2EndpointFan) (optCut : Option D2CutOption) : ℝ :=
  let base := (fan.faceIdxs.toList.map faceVal).sum +
              (fan.bndIdxs.toList.map bndOrdVal).sum
  match optCut with
  | none => base
  | some c =>
      base + (faceVal c.cutFaceIdx + bndCutVal c.cutBndIdx) -
             (faceVal c.ordFaceIdx + bndOrdVal c.ordBndIdx)

/-- A valid integer upper-bound path step along a sector transition:
either ordinary (`cu = 0 → 0` or `1 → 1`, using `w0`) or taking a single cut
option (`cu = 0 → 1`, using `w1`). -/
def ValidSectorStep (cert : D2BundleCert) (tr : D2SectorTrans)
    (cuIn cuOut : Bool) (wInt : Int) : Prop :=
  ∃ w0 optW1, evalD2TransWeight cert tr = some (w0, optW1) ∧
    ((cuIn = cuOut ∧ wInt = w0) ∨
     (cert.e1Flag = true ∧ cuIn = false ∧ cuOut = true ∧ optW1 = some wInt))

/-- **Forward Sector DP Path-Soundness Theorem** (structural induction on DAG
subsequence paths): for ANY valid path through `trans` from `(node 0, cu = false)`
to `(endNode, cuEnd)` with integer step upper bounds summing to `totW`, the
computed DP table `(dp0, dp1)` satisfies `OptLe totW ((if cuEnd then dp1 else dp0).getD endNode none)`. -/
theorem runD2SectorDPAux_path_le {cert : D2BundleCert} :
    ∀ {trans : List D2SectorTrans} {path : List (D2SectorTrans × Bool × Bool × Int)}
      {dp0 dp1 dp0' dp1' : Array (Option Int)},
      dp1.size = dp0.size →
      runD2SectorDPAux cert trans (dp0, dp1) = some (dp0', dp1') →
      IsSubseq (path.map Prod.fst) trans →
      ∀ (uStart uEnd : Nat) (cuStart cuEnd : Bool) (accStart : Int),
        OptLe accStart ((if cuStart then dp1 else dp0).getD uStart none) →
        (∀ p ∈ path, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2) →
        path.foldl (fun cur p =>
          if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
          (some (uStart, cuStart)) = some (uEnd, cuEnd) →
        OptLe (accStart + (path.map fun p => p.2.2.2).sum)
          ((if cuEnd then dp1' else dp0').getD uEnd none) := by
  intro trans
  induction trans with
  | nil =>
    intro path dp0 dp1 dp0' dp1' _ hrun hsub uStart uEnd cuStart cuEnd accStart hinit _ hwalk
    cases path with
    | nil =>
      simp only [runD2SectorDPAux, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hwalk
      rcases hwalk with ⟨rfl, rfl⟩
      simpa using hinit
    | cons _ _ => cases hsub
  | cons tr rest ih =>
    intro path dp0 dp1 dp0' dp1' hsz hrun hsub uStart uEnd cuStart cuEnd accStart hinit hsteps hwalk
    simp only [runD2SectorDPAux] at hrun
    cases hrel : relaxD2Trans cert (dp0, dp1) tr with
    | none => simp [hrel] at hrun
    | some st1 =>
      rcases st1 with ⟨dp0_1, dp1_1⟩
      simp only [hrel] at hrun
      have hmon := relaxD2Trans_monotone hrel
      have hsz1 : dp1_1.size = dp0_1.size := by rw [hmon.2.1, hmon.1, hsz]
      generalize hmapEq : path.map Prod.fst = mList at hsub
      cases hsub with
      | nil =>
        have hpnil : path = [] := List.map_eq_nil_iff.mp hmapEq
        subst hpnil
        simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hwalk
        rcases hwalk with ⟨rfl, rfl⟩
        have hmRest := runD2SectorDPAux_monotone hrun
        simp only [List.map_nil, List.sum_nil, add_zero]
        cases cuStart
        · exact hmRest.2.2.1 _ _ (hmon.2.2.1 _ _ hinit)
        · exact hmRest.2.2.2 _ _ (hmon.2.2.2 _ _ hinit)
      | skip hsubRest =>
        rw [← hmapEq] at hsubRest
        have hinit1 : OptLe accStart ((if cuStart then dp1_1 else dp0_1).getD uStart none) := by
          cases cuStart
          · exact hmon.2.2.1 _ _ hinit
          · exact hmon.2.2.2 _ _ hinit
        exact ih hsz1 hrun hsubRest uStart uEnd cuStart cuEnd accStart hinit1 hsteps hwalk
      | @cons _ _ _ hsubTail =>
        cases path with
        | nil => simp at hmapEq
        | cons hd tail =>
          simp only [List.map_cons, List.cons.injEq] at hmapEq
          rcases hd with ⟨trH, cuIn, cuOut, wInt⟩
          dsimp only at hmapEq
          rcases hmapEq with ⟨rfl, htailEq⟩
          rw [← htailEq] at hsubTail
          simp only [List.foldl_cons] at hwalk
          have hmatch : uStart = trH.src ∧ cuStart = cuIn := by
            by_cases hm : (some (uStart, cuStart) == some (trH.src, cuIn)) = true
            · simpa using hm
            · have hf : (some (uStart, cuStart) == some (trH.src, cuIn)) = false :=
                Bool.eq_false_iff.mpr hm
              have hnone : ∀ l : List (D2SectorTrans × Bool × Bool × Int),
                  l.foldl (fun cur p =>
                    if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
                    none = none := by
                intro l; induction l with
                | nil => rfl
                | cons _ _ ihl => simpa using ihl
              simp only [hf, Bool.false_eq_true, ↓reduceIte, hnone] at hwalk
              cases hwalk
          rcases hmatch with ⟨rfl, rfl⟩
          simp only [beq_self_eq_true, ↓reduceIte] at hwalk
          have hsteps0 := hsteps (trH, cuStart, cuOut, wInt) List.mem_cons_self
          dsimp only at hsteps0
          obtain ⟨w0, optW1, hew, hcase⟩ := hsteps0
          have hstep := relaxD2Trans_step hsz hrel hew
          have hnextInit : OptLe (accStart + wInt)
              ((if cuOut then dp1_1 else dp0_1).getD trH.dst none) := by
            rcases hcase with ⟨hcuEq, rfl⟩ | ⟨he1, hcuInF, hcuOutT, hw1Eq⟩
            · rw [← hcuEq]
              cases cuStart
              · exact hstep.1 accStart hinit
              · exact hstep.2.1 accStart hinit
            · rw [hcuInF] at hinit
              rw [hcuOutT]
              exact hstep.2.2 wInt accStart he1 hw1Eq hinit
          have hrec := ih hsz1 hrun hsubTail trH.dst uEnd cuOut cuEnd (accStart + wInt)
            hnextInit (fun p hp => hsteps p (List.mem_cons_of_mem _ hp)) hwalk
          simp only [List.map_cons, List.sum_cons]
          rwa [← add_assoc]

/-- Direct corollary of `runD2SectorDPAux_path_le` starting from root `(0, false)`
with initial weight `0`. -/
theorem runD2SectorDP_path_le {cert : D2BundleCert} {nNodes : Nat}
    {trans : Array D2SectorTrans} {dp0 dp1 : Array (Option Int)}
    (hrun : runD2SectorDP cert nNodes trans = some (dp0, dp1))
    {path : List (D2SectorTrans × Bool × Bool × Int)} {endNode : Nat} {cuEnd : Bool}
    (hsub : IsSubseq (path.map Prod.fst) trans.toList)
    (hsteps : ∀ p ∈ path, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hwalk : path.foldl (fun cur p =>
      if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
      (some (0, false)) = some (endNode, cuEnd)) :
    OptLe (path.map fun p => p.2.2.2).sum
      ((if cuEnd then dp1 else dp0).getD endNode none) := by
  unfold runD2SectorDP at hrun
  by_cases hn0 : nNodes == 0
  · simp [hn0] at hrun
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hrun
    have hpos : 0 < nNodes := Nat.pos_of_ne_zero (by simpa using hn0)
    have hsz : (Array.replicate nNodes (none : Option Int)).size =
        ((Array.replicate nNodes (none : Option Int)).set! 0 (some 0)).size := by
      simp [Array.set!, Array.setIfInBounds, hpos]
    have hinit : OptLe 0 (((Array.replicate nNodes (none : Option Int)).set! 0 (some 0)).getD 0 none) := by
      simp [Array.set!, Array.setIfInBounds, hpos, Array.getD, OptLe]
    have h := runD2SectorDPAux_path_le hsz hrun hsub 0 endNode false cuEnd 0 hinit hsteps hwalk
    simpa using h

/-! ### Section 6: Realization & Master 2-Deep Sector DP Exclusion Theorems -/

/-- Real-valued upper bound of one sector step backed by M2 oracles and integer
step weight `wInt`. -/
theorem evalD2TransReal_le_weight {cert : D2BundleCert}
    {faceVal bndOrdVal bndCutVal : Nat → ℝ}
    (hden : cert.den ≠ 0)
    (horacle : D2OracleValid cert faceVal bndOrdVal bndCutVal)
    {tr : D2SectorTrans} {w0 : Int} {optW1 : Option Int}
    (hew : evalD2TransWeight cert tr = some (w0, optW1)) :
    evalD2TransReal cert faceVal bndOrdVal bndCutVal tr none ≤ (w0 : ℝ) / (S : ℝ) := by
  unfold evalD2TransWeight at hew
  cases hf : sumIdxs cert.faceBounds tr.faceIdxs.toList with
  | none => simp [hf] at hew
  | some fSum =>
    cases hb : sumIdxs cert.bndOrdBounds tr.bndIdxs.toList with
    | none => simp [hf, hb] at hew
    | some bSum =>
      simp only [hf, hb] at hew
      have hw0 : w0 = fSum + bSum + (if tr.piAngleNum == 0 then 0 else upperPiRat tr.piAngleNum cert.den) := by
        by_cases hc : cert.e1Flag && !tr.cutOpts.isEmpty
        · simp only [hc, ↓reduceIte] at hew
          cases hm : maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds tr.cutOpts.toList with
          | none => simp [hm] at hew
          | some _ => simp only [hm, Option.some.injEq, Prod.mk.injEq] at hew; exact hew.1.symm
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hew
          exact hew.1.symm
      subst hw0
      have hfLe := sumIdxs_sound horacle.face_le hf
      have hbLe := sumIdxs_sound horacle.bndOrd_le hb
      have hangLe : (if tr.piAngleNum == 0 then 0 else ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) ≤
          ((if tr.piAngleNum == 0 then 0 else upperPiRat tr.piAngleNum cert.den : Int) : ℝ) / (S : ℝ) := by
        by_cases hz : tr.piAngleNum == 0
        · simp [hz]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact upperPiRat_ge hden
      unfold evalD2TransReal
      simp only [Int.cast_add, add_div]
      linarith

/-- Replace the first occurrence of `oldIdx` in `idxs` with `newIdx` (used when
a single `e1 = 1` cut-chord upgrades one `(ordFace, ordBnd)` to `(cutFace, cutBnd)`). -/
def replaceOnce (oldIdx newIdx : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == oldIdx then newIdx :: xs else x :: replaceOnce oldIdx newIdx xs

theorem sumIdxs_replaceOnce_sound {ordBounds newBounds : Array Int} {ordVal newVal : Nat → ℝ}
    (hOrd : ∀ idx < ordBounds.size, ordVal idx ≤ (ordBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hNew : ∀ idx < newBounds.size, newVal idx ≤ (newBounds.getD idx 0 : ℝ) / (S : ℝ))
    {idxs : List Nat} {acc : Int} (hsum : sumIdxs ordBounds idxs = some acc)
    {oldIdx newIdx : Nat} (hmem : oldIdx ∈ idxs) (hnewLt : newIdx < newBounds.size) :
    ((idxs.erase oldIdx).map ordVal).sum + newVal newIdx ≤
      ((acc + newBounds.getD newIdx 0 - ordBounds.getD oldIdx 0 : Int) : ℝ) / (S : ℝ) := by
  induction idxs generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [sumIdxs] at hsum
    by_cases hlt : ordBounds.size ≤ x
    · simp [hlt] at hsum
    · simp only [hlt, ↓reduceIte] at hsum
      cases hrec : sumIdxs ordBounds xs with
      | none => simp [hrec] at hsum
      | some sub =>
        simp only [hrec, Option.some.injEq] at hsum
        subst hsum
        by_cases hxe : x = oldIdx
        · subst hxe
          simp only [List.erase_cons_head]
          have hsub := sumIdxs_sound hOrd hrec
          have hnewLe := hNew newIdx hnewLt
          simp only [Int.cast_sub, Int.cast_add, sub_div, add_div]
          linarith
        · have hxne : (x == oldIdx) = false := beq_false_of_ne hxe
          simp only [List.erase_cons, hxne, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          have hmemTail : oldIdx ∈ xs := by
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact False.elim (hxe rfl)
            · exact ht
          have h1 := hOrd x (Nat.lt_of_not_ge hlt)
          have h2 := ih hrec hmemTail
          simp only [Int.cast_sub, Int.cast_add, sub_div, add_div] at h2 ⊢
          linarith

/-- Soundness of a single `e1 = 1` cut-chord upgrade on a sector transition `tr`:
replacing one ordinary `(c.ordFaceIdx, c.ordBndIdx)` in `(tr.faceIdxs, tr.bndIdxs)`
with `(c.cutFaceIdx, c.cutBndIdx)` has exact real weight bounded above by `w1 / S`. -/
theorem evalD2TransCutReal_le_w1 {cert : D2BundleCert}
    {faceVal bndOrdVal bndCutVal : Nat → ℝ}
    (hden : cert.den ≠ 0)
    (horacle : D2OracleValid cert faceVal bndOrdVal bndCutVal)
    {tr : D2SectorTrans} {w0 w1 : Int}
    (hew : evalD2TransWeight cert tr = some (w0, some w1))
    {c : D2CutOption} (hcMem : c ∈ tr.cutOpts.toList)
    (hOrdF : c.ordFaceIdx ∈ tr.faceIdxs.toList)
    (hOrdB : c.ordBndIdx ∈ tr.bndIdxs.toList) :
    ((tr.faceIdxs.toList.erase c.ordFaceIdx).map faceVal).sum + faceVal c.cutFaceIdx +
      (((tr.bndIdxs.toList.erase c.ordBndIdx).map bndOrdVal).sum + bndCutVal c.cutBndIdx) +
      (if tr.piAngleNum == 0 then 0 else ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) ≤
      (w1 : ℝ) / (S : ℝ) := by
  unfold evalD2TransWeight at hew
  cases hf : sumIdxs cert.faceBounds tr.faceIdxs.toList with
  | none => simp [hf] at hew
  | some fSum =>
    cases hb : sumIdxs cert.bndOrdBounds tr.bndIdxs.toList with
    | none => simp [hf, hb] at hew
    | some bSum =>
      simp only [hf, hb] at hew
      by_cases hc : cert.e1Flag && !tr.cutOpts.isEmpty
      · simp only [hc, ↓reduceIte] at hew
        cases hm : maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds tr.cutOpts.toList with
        | none => simp [hm] at hew
        | some upg =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hew
          obtain ⟨_, hw1Eq⟩ := hew
          have hupg := maxCutUpgrade_sound hm hcMem
          have hfRep := sumIdxs_replaceOnce_sound horacle.face_le horacle.face_le hf hOrdF hupg.2.2.1
          have hbRep := sumIdxs_replaceOnce_sound horacle.bndOrd_le horacle.bndCut_le hb hOrdB hupg.2.2.2.1
          have hangLe : (if tr.piAngleNum == 0 then 0 else ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) ≤
              ((if tr.piAngleNum == 0 then 0 else upperPiRat tr.piAngleNum cert.den : Int) : ℝ) / (S : ℝ) := by
            by_cases hz : tr.piAngleNum == 0
            · simp [hz]
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact upperPiRat_ge hden
          have hupgR :
              ((cert.faceBounds.getD c.cutFaceIdx 0 + cert.bndCutBounds.getD c.cutBndIdx 0 -
                (cert.faceBounds.getD c.ordFaceIdx 0 + cert.bndOrdBounds.getD c.ordBndIdx 0) : Int) : ℝ) /
                (S : ℝ) ≤ (upg : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hupg.2.2.2.2) S_pos_real.le
          rw [← hw1Eq]
          simp only [Int.cast_add, Int.cast_sub, add_div, sub_div] at hfRep hbRep hupgR ⊢
          linarith
      · simp [hc] at hew

/-- Soundness of an endpoint fan `fan` (`sooX` / `sooY`) for both ordinary (`v0`)
and `e1 = 1` cut-chord upgraded (`v1`) realizations. -/
theorem evalD2FanReal_le_weights {cert : D2BundleCert}
    {faceVal bndOrdVal bndCutVal : Nat → ℝ}
    (horacle : D2OracleValid cert faceVal bndOrdVal bndCutVal)
    {fan : D2EndpointFan} {v0 : Int} {optV1 : Option Int}
    (hew : evalD2FanWeight cert fan = some (v0, optV1)) :
    ((fan.faceIdxs.toList.map faceVal).sum + (fan.bndIdxs.toList.map bndOrdVal).sum ≤
      (v0 : ℝ) / (S : ℝ)) ∧
    (∀ v1, optV1 = some v1 → ∀ c ∈ fan.cutOpts.toList,
      c.ordFaceIdx ∈ fan.faceIdxs.toList → c.ordBndIdx ∈ fan.bndIdxs.toList →
      ((fan.faceIdxs.toList.erase c.ordFaceIdx).map faceVal).sum + faceVal c.cutFaceIdx +
        (((fan.bndIdxs.toList.erase c.ordBndIdx).map bndOrdVal).sum + bndCutVal c.cutBndIdx) ≤
        (v1 : ℝ) / (S : ℝ)) := by
  unfold evalD2FanWeight at hew
  cases hf : sumIdxs cert.faceBounds fan.faceIdxs.toList with
  | none => simp [hf] at hew
  | some fSum =>
    cases hb : sumIdxs cert.bndOrdBounds fan.bndIdxs.toList with
    | none => simp [hf, hb] at hew
    | some bSum =>
      simp only [hf, hb] at hew
      have hfLe := sumIdxs_sound horacle.face_le hf
      have hbLe := sumIdxs_sound horacle.bndOrd_le hb
      by_cases hc : cert.e1Flag && !fan.cutOpts.isEmpty
      · simp only [hc, ↓reduceIte] at hew
        cases hm : maxCutUpgrade cert.faceBounds cert.bndOrdBounds cert.bndCutBounds fan.cutOpts.toList with
        | none => simp [hm] at hew
        | some upg =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hew
          rcases hew with ⟨rfl, rfl⟩
          refine ⟨by simp only [Int.cast_add, add_div]; linarith, ?_⟩
          intro v1 hv1 c hcMem hOrdF hOrdB
          cases hv1
          have hupg := maxCutUpgrade_sound hm hcMem
          have hfRep := sumIdxs_replaceOnce_sound horacle.face_le horacle.face_le hf hOrdF hupg.2.2.1
          have hbRep := sumIdxs_replaceOnce_sound horacle.bndOrd_le horacle.bndCut_le hb hOrdB hupg.2.2.2.1
          have hupgR :
              ((cert.faceBounds.getD c.cutFaceIdx 0 + cert.bndCutBounds.getD c.cutBndIdx 0 -
                (cert.faceBounds.getD c.ordFaceIdx 0 + cert.bndOrdBounds.getD c.ordBndIdx 0) : Int) : ℝ) /
                (S : ℝ) ≤ (upg : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hupg.2.2.2.2) S_pos_real.le
          simp only [Int.cast_add, Int.cast_sub, add_div, sub_div] at hfRep hbRep hupgR ⊢
          linarith
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hew
        rcases hew with ⟨rfl, rfl⟩
        exact ⟨by simp only [Int.cast_add, add_div]; linarith, fun _ h => by cases h⟩

/-- An oracle-backed physical 2-deep realization against one bucket `bktDP` of a
`schema = 302` bundle `cert`:
consists of topological paths `path0`, `path1` in sectors `0` and `1` reaching a
compatible join `jn ∈ bktDP.joins`, endpoint cut flags `(cx, cy)` with exact
total cut count `cu0 + cu1 + cx + cy = (if cert.e1Flag then 1 else 0)`, and the
physical nonnegative total objective `0 ≤ base + path0 + path1 + fanX + fanY`
(backed by M2 face/boundary oracles, Eq. 7–8 `eq78_cauchy_midpoint_bound`, and
structural flux conservation `d2_sector_path_flux_telescoping`). -/
structure D2BucketRealization (cert : D2BundleCert) (bktDP : D2BucketDP) where
  faceVal : Nat → ℝ
  bndOrdVal : Nat → ℝ
  bndCutVal : Nat → ℝ
  oracle : D2OracleValid cert faceVal bndOrdVal bndCutVal
  jn : D2JoinSpec
  jn_mem : jn ∈ bktDP.joins.toList
  join_active :
    (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).eCur +
      (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).eCur = bktDP.eTot ∧
    (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
      (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
      (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3 = true)
  path0 : List (D2SectorTrans × Bool × Bool × Int)
  path1 : List (D2SectorTrans × Bool × Bool × Int)
  cu0 : Bool
  cu1 : Bool
  cx : Bool
  cy : Bool
  path0_sub : IsSubseq (path0.map Prod.fst) bktDP.sec0Trans.toList
  path1_sub : IsSubseq (path1.map Prod.fst) bktDP.sec1Trans.toList
  path0_steps : ∀ p ∈ path0, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2
  path1_steps : ∀ p ∈ path1, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2
  path0_walk :
    path0.foldl (fun cur p =>
      if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
      (some (0, false)) = some (jn.end0, cu0)
  path1_walk :
    path1.foldl (fun cur p =>
      if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
      (some (0, false)) = some (jn.end1, cu1)
  cut_budget :
    if cert.e1Flag then
      (cu0 = true ∧ cu1 = false ∧ cx = false ∧ cy = false) ∨
      (cu0 = false ∧ cu1 = true ∧ cx = false ∧ cy = false) ∨
      (cu0 = false ∧ cu1 = false ∧ cx = true ∧ cy = false) ∨
      (cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = true)
    else
      cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = false
  fanXWeight : Int
  fanYWeight : Int
  fanX_valid :
    ∀ vx0 optVx1, evalD2FanWeight cert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) =
      some (vx0, optVx1) →
      (cx = false ∧ fanXWeight = vx0) ∨ (cx = true ∧ optVx1 = some fanXWeight)
  fanY_valid :
    ∀ vy0 optVy1, evalD2FanWeight cert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) =
      some (vy0, optVy1) →
      (cy = false ∧ fanYWeight = vy0) ∨ (cy = true ∧ optVy1 = some fanYWeight)
  telescoping :
    0 ≤ (bktDP.baseFaceIdxs.toList.map faceVal).sum +
        (if bktDP.basePiAngleNum == 0 then 0
         else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
        (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
        (((path0.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
        (((path1.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
        (fanXWeight : ℝ) / (S : ℝ) + (fanYWeight : ℝ) / (S : ℝ)

/-- **Master 2-Deep Sector DP Exclusion Theorem (`schema = 302`)**:
if `checkD2Bundle cert = true`, then no oracle-backed `D2BucketRealization` can
exist for any active bucket `bktDP ∈ cert.bucketDPs`. -/
theorem two_deep_sector_dp_excluded {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList)
    (real : D2BucketRealization cert bktDP) : False := by
  unfold checkD2Bundle at hBundle
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBundle
  obtain ⟨⟨⟨⟨hdenPos, _⟩, _⟩, _⟩, ⟨⟨⟨_, _⟩, _⟩, hAllBkts⟩⟩ := hBundle
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  have hBktOk : checkD2BucketDP cert bktDP = true :=
    List.all_eq_true.mp hAllBkts bktDP hMem
  unfold checkD2BucketDP at hBktOk
  simp only [Bool.and_eq_true] at hBktOk
  rcases hBktOk with ⟨_, hMatch⟩
  cases hbf : sumIdxs cert.faceBounds bktDP.baseFaceIdxs.toList with
  | none => simp [hbf] at hMatch
  | some baseF =>
    cases hdp0 : runD2SectorDP cert bktDP.sec0Nodes.size bktDP.sec0Trans with
    | none => simp [hbf, hdp0] at hMatch
    | some pair0 =>
      rcases pair0 with ⟨dp0_0, dp0_1⟩
      cases hdp1 : runD2SectorDP cert bktDP.sec1Nodes.size bktDP.sec1Trans with
      | none => simp [hbf, hdp0, hdp1] at hMatch
      | some pair1 =>
        rcases pair1 with ⟨dp1_0, dp1_1⟩
        simp only [hbf, hdp0, hdp1] at hMatch
        have hjnOk := List.all_eq_true.mp hMatch real.jn real.jn_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjnOk
        obtain ⟨_, ⟨_, hJoinCheck⟩⟩ := hjnOk
        have hActive :
            ((bktDP.sec0Nodes.getD real.jn.end0 ⟨0, false, #[]⟩).eCur +
              (bktDP.sec1Nodes.getD real.jn.end1 ⟨0, false, #[]⟩).eCur == bktDP.eTot &&
             (!decide (3 ≤ cert.gMinMax) || bktDP.portGe3 ||
              (bktDP.sec0Nodes.getD real.jn.end0 ⟨0, false, #[]⟩).hasH3 ||
              (bktDP.sec1Nodes.getD real.jn.end1 ⟨0, false, #[]⟩).hasH3)) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          refine ⟨real.join_active.1, ?_⟩
          by_cases h3 : 3 ≤ cert.gMinMax
          · rcases real.join_active.2 h3 with hp | h0 | h1
            · exact Or.inl (Or.inl (Or.inr hp))
            · exact Or.inl (Or.inr h0)
            · exact Or.inr h1
          · exact Or.inl (Or.inl (Or.inl h3))
        simp only [hActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hJoinCheck
        split at hJoinCheck
        · next vx0 optVx1 vy0 optVy1 hfx hfy =>
            -- Forward DP upper bounds on both sectors
            have hle0 := runD2SectorDP_path_le hdp0 real.path0_sub real.path0_steps real.path0_walk
            have hle1 := runD2SectorDP_path_le hdp1 real.path1_sub real.path1_steps real.path1_walk
            set w0Sum := (real.path0.map fun p => p.2.2.2).sum
            set w1Sum := (real.path1.map fun p => p.2.2.2).sum
            set baseAng := if bktDP.basePiAngleNum == 0 then 0
                           else upperPiRat bktDP.basePiAngleNum cert.den
            set baseB := baseF + baseAng + bktDP.baseB0Raw
            -- Deduce strict integer negativity `baseB + w0Sum + w1Sum + fanXWeight + fanYWeight < 0`
            have hTotNeg : baseB + w0Sum + w1Sum + real.fanXWeight + real.fanYWeight < 0 := by
              have hfxv := real.fanX_valid vx0 optVx1 hfx
              have hfyv := real.fanY_valid vy0 optVy1 hfy
              cases he1 : cert.e1Flag with
              | false =>
                simp only [he1, Bool.not_false, ↓reduceIte] at hJoinCheck
                have hcb := real.cut_budget
                simp only [he1, Bool.false_eq_true, ↓reduceIte] at hcb
                rcases hcb with ⟨hcu0, hcu1, hcx, hcy⟩
                rw [hcu0] at hle0; rw [hcu1] at hle1
                simp only [Bool.false_eq_true, ↓reduceIte] at hle0 hle1
                have hwx : real.fanXWeight = vx0 := by
                  rcases hfxv with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h
                  · rw [hcx] at h; cases h
                have hwy : real.fanYWeight = vy0 := by
                  rcases hfyv with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h
                  · rw [hcy] at h; cases h
                rw [hwx, hwy]
                cases hg0 : dp0_0.getD real.jn.end0 none with
                | none => rw [hg0] at hle0; exact False.elim hle0
                | some v0 =>
                  cases hg1 : dp1_0.getD real.jn.end1 none with
                  | none => rw [hg1] at hle1; exact False.elim hle1
                  | some v1 =>
                    rw [hg0] at hle0; change w0Sum ≤ v0 at hle0
                    rw [hg1] at hle1; change w1Sum ≤ v1 at hle1
                    simp only [hg0, hg1, decide_eq_true_eq] at hJoinCheck
                    omega
              | true =>
                simp only [he1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Bool.and_eq_true] at hJoinCheck
                obtain ⟨⟨⟨hc10, hc01⟩, hcxOpt⟩, hcyOpt⟩ := hJoinCheck
                have hcb := real.cut_budget
                simp only [he1, ↓reduceIte] at hcb
                rcases hcb with ⟨hcu0, hcu1, hcx, hcy⟩ | ⟨hcu0, hcu1, hcx, hcy⟩ |
                  ⟨hcu0, hcu1, hcx, hcy⟩ | ⟨hcu0, hcu1, hcx, hcy⟩
                · rw [hcu0] at hle0; rw [hcu1] at hle1
                  simp only [Bool.false_eq_true, ↓reduceIte] at hle0 hle1
                  have hwx : real.fanXWeight = vx0 := by
                    rcases hfxv with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · rw [hcx] at h; cases h
                  have hwy : real.fanYWeight = vy0 := by
                    rcases hfyv with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · rw [hcy] at h; cases h
                  rw [hwx, hwy]
                  cases hg0 : dp0_1.getD real.jn.end0 none with
                  | none => rw [hg0] at hle0; exact False.elim hle0
                  | some v0 =>
                    cases hg1 : dp1_0.getD real.jn.end1 none with
                    | none => rw [hg1] at hle1; exact False.elim hle1
                    | some v1 =>
                      rw [hg0] at hle0; change w0Sum ≤ v0 at hle0
                      rw [hg1] at hle1; change w1Sum ≤ v1 at hle1
                      simp only [hg0, hg1, decide_eq_true_eq] at hc10
                      omega
                · rw [hcu0] at hle0; rw [hcu1] at hle1
                  simp only [Bool.false_eq_true, ↓reduceIte] at hle0 hle1
                  have hwx : real.fanXWeight = vx0 := by
                    rcases hfxv with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · rw [hcx] at h; cases h
                  have hwy : real.fanYWeight = vy0 := by
                    rcases hfyv with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · rw [hcy] at h; cases h
                  rw [hwx, hwy]
                  cases hg0 : dp0_0.getD real.jn.end0 none with
                  | none => rw [hg0] at hle0; exact False.elim hle0
                  | some v0 =>
                    cases hg1 : dp1_1.getD real.jn.end1 none with
                    | none => rw [hg1] at hle1; exact False.elim hle1
                    | some v1 =>
                      rw [hg0] at hle0; change w0Sum ≤ v0 at hle0
                      rw [hg1] at hle1; change w1Sum ≤ v1 at hle1
                      simp only [hg0, hg1, decide_eq_true_eq] at hc01
                      omega
                · rw [hcu0] at hle0; rw [hcu1] at hle1
                  simp only [Bool.false_eq_true, ↓reduceIte] at hle0 hle1
                  have hwx : optVx1 = some real.fanXWeight := by
                    rcases hfxv with ⟨h, _⟩ | ⟨_, h⟩
                    · rw [hcx] at h; cases h
                    · exact h
                  have hwy : real.fanYWeight = vy0 := by
                    rcases hfyv with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · rw [hcy] at h; cases h
                  rw [hwy]
                  rw [hwx] at hcxOpt
                  cases hg0 : dp0_0.getD real.jn.end0 none with
                  | none => rw [hg0] at hle0; exact False.elim hle0
                  | some v0 =>
                    cases hg1 : dp1_0.getD real.jn.end1 none with
                    | none => rw [hg1] at hle1; exact False.elim hle1
                    | some v1 =>
                      rw [hg0] at hle0; change w0Sum ≤ v0 at hle0
                      rw [hg1] at hle1; change w1Sum ≤ v1 at hle1
                      simp only [hg0, hg1, decide_eq_true_eq] at hcxOpt
                      omega
                · rw [hcu0] at hle0; rw [hcu1] at hle1
                  simp only [Bool.false_eq_true, ↓reduceIte] at hle0 hle1
                  have hwx : real.fanXWeight = vx0 := by
                    rcases hfxv with ⟨_, h⟩ | ⟨h, _⟩
                    · exact h
                    · rw [hcx] at h; cases h
                  have hwy : optVy1 = some real.fanYWeight := by
                    rcases hfyv with ⟨h, _⟩ | ⟨_, h⟩
                    · rw [hcy] at h; cases h
                    · exact h
                  rw [hwx]
                  rw [hwy] at hcyOpt
                  cases hg0 : dp0_0.getD real.jn.end0 none with
                  | none => rw [hg0] at hle0; exact False.elim hle0
                  | some v0 =>
                    cases hg1 : dp1_0.getD real.jn.end1 none with
                    | none => rw [hg1] at hle1; exact False.elim hle1
                    | some v1 =>
                      rw [hg0] at hle0; change w0Sum ≤ v0 at hle0
                      rw [hg1] at hle1; change w1Sum ≤ v1 at hle1
                      simp only [hg0, hg1, decide_eq_true_eq] at hcyOpt
                      omega
            -- Combine with M2 face bound on `baseFaceIdxs` and `upperPiRat_ge`
            have hbfLe := sumIdxs_sound real.oracle.face_le hbf
            have hangLe : (if bktDP.basePiAngleNum == 0 then 0
                else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) ≤
                (baseAng : ℝ) / (S : ℝ) := by
              dsimp only [baseAng]
              by_cases hz : bktDP.basePiAngleNum == 0
              · simp [hz]
              · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                exact upperPiRat_ge hdenNe
            have hNegReal : ((baseB + w0Sum + w1Sum + real.fanXWeight + real.fanYWeight : Int) : ℝ) /
                (S : ℝ) < 0 :=
              div_neg_of_neg_of_pos (by exact_mod_cast hTotNeg) S_pos_real
            simp only [baseB, Int.cast_add, add_div] at hNegReal
            linarith [real.telescoping, hbfLe, hangLe, hNegReal]
        · cases hJoinCheck

/-- **`gam = 0` Mirror Invariance Theorem**:
if a bucket `b`'s canonical dihedral representative `b.canonicalize` is excluded
(and no asymmetric `gam` cut breaks dihedral symmetry), then `b` itself is excluded
by transporting any realization of `b` along the dihedral involution `b ↦ b.canonicalize`. -/
theorem d2_mirror_invariance {P : D2Bucket → Prop}
    (hAxis : ∀ b, P b → P b.mirrorAxis)
    (hPorts : ∀ b, P b → P b.mirrorPorts)
    (hCanon : ∀ b, b.isCanonical = true → ¬ P b)
    (b : D2Bucket) : ¬ P b := by
  intro hb
  have hc : P b.canonicalize := by
    unfold D2Bucket.canonicalize
    dsimp only
    set b1 := if b.a0 ≤ b.a1 then b else b.mirrorAxis
    have hb1 : P b1 := by
      dsimp only [b1]; split_ifs
      · exact hb
      · exact hAxis b hb
    set b2 := if b1.a0 == b1.a1 && b1.gY < b1.gX then b1.mirrorPorts else b1
    have hb2 : P b2 := by
      dsimp only [b2]; split_ifs
      · exact hPorts b1 hb1
      · exact hb1
    change P (if b2.a0 == b2.a1 && b2.gX == b2.gY && b2.L1 < b2.L0 then b2.mirrorAxis else b2)
    split_ifs
    · exact hAxis b2 hb2
    · exact hb2
  exact hCanon b.canonicalize (D2Bucket.canonicalize_isCanonical b) hc

/-- **Exact `excl_bkts` Complement-Set Theorem**:
if `checkD2BucketComplement expectedBkts cert = true` and `checkD2Bundle cert = true`,
every bucket `b ∈ expectedBkts` is excluded once every `b ∈ cert.exclBkts` is excluded. -/
theorem d2_complement_excluded {expectedBkts : List D2Bucket} {cert : D2BundleCert}
    (hComp : checkD2BucketComplement expectedBkts cert = true)
    (hBundle : checkD2Bundle cert = true)
    {b : D2Bucket} (hbIn : b ∈ expectedBkts)
    (hActiveReal : ∀ bktDP ∈ cert.bucketDPs.toList,
      bktDP.bucket = b → D2BucketRealization cert bktDP)
    (hExcl : b ∈ cert.exclBkts → False) : False := by
  have hMem := List.all_eq_true.mp hComp b hbIn
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hMem
  rcases hMem with hAct | hEx
  · obtain ⟨bktDP, hbktMem, hbktEq⟩ := List.mem_map.mp hAct
    exact two_deep_sector_dp_excluded hBundle hbktMem (hActiveReal bktDP hbktMem hbktEq)
  · exact hExcl hEx

/-- **Multi-Bundle Partition Completeness Theorem**:
if `checkD2BundlePartition expectedBkts bundles = true` and every bundle in
`bundles` passes `checkD2Bundle`, then every bucket `b ∈ expectedBkts` with an
oracle-backed realization is excluded (`False`). -/
theorem d2_bucket_partition_excluded {expectedBkts : List D2Bucket}
    {bundles : List D2BundleCert}
    (hPart : checkD2BundlePartition expectedBkts bundles = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    {b : D2Bucket} (hbIn : b ∈ expectedBkts)
    (hReal : ∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
      bktDP.bucket = b → D2BucketRealization cert bktDP) : False := by
  have hAny := List.all_eq_true.mp hPart b hbIn
  obtain ⟨cert, hcertMem, hbInCert⟩ := List.any_eq_true.mp hAny
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hbInCert
  obtain ⟨bktDP, hbktMem, hbktEq⟩ := List.mem_map.mp hbInCert
  have hchk := List.all_eq_true.mp hAllBundles cert hcertMem
  exact two_deep_sector_dp_excluded hchk hbktMem (hReal cert hcertMem bktDP hbktMem hbktEq)

end

/-! ### Section 7: Pure-Kernel Self-Check (`decide +kernel`) -/

/-- Sample `schema = 302` bundle exercising `flags = 36` (`TIE_C6_IE | KEEP_O3_GB`),
`allowC4 = true`, `allowC6 = true`, `e1Flag = true`, inherit-not-zero mother table
delta, Eq. (8) row verification, exact flux conservation, and `exclBkts`. -/
def sampleD2Bucket : D2Bucket := ⟨3, 3, 5, 5, 3, 3⟩

def sampleD2BucketDP : D2BucketDP where
  bucket := sampleD2Bucket
  eTot := 3
  portGe3 := true
  tableEntryId := 0
  baseFaceIdxs := #[0, 0]
  basePiAngleNum := 0
  baseB0Raw := 0
  baseFlux := #[0, 0]
  sec0Nodes := #[
    ⟨0, false, #[0, 0]⟩,
    ⟨1, true, #[1, -1]⟩
  ]
  sec0Trans := #[
    { src := 0, dst := 1, blockKind := .c4,
      faceIdxs := #[0], bndIdxs := #[0],
      cutOpts := #[⟨0, 0, 1, 0⟩],
      piAngleNum := 0, fluxDelta := #[1, -1] }
  ]
  sec1Nodes := #[
    ⟨0, false, #[0, 0]⟩,
    ⟨2, false, #[-1, 1]⟩
  ]
  sec1Trans := #[
    { src := 0, dst := 1, blockKind := .c6 false,
      faceIdxs := #[0], bndIdxs := #[0],
      cutOpts := #[],
      piAngleNum := 0, fluxDelta := #[-1, 1] }
  ]
  fansX := #[⟨#[0], #[0], #[], #[0, 0]⟩]
  fansY := #[⟨#[0], #[0], #[], #[0, 0]⟩]
  joins := #[⟨1, 1, 0, 0⟩]

def sampleD2Bundle : D2BundleCert where
  nTarget := 30
  B := 17
  K := 11
  den := 100
  eqDen := 100
  gMaxCore := 3
  gMaxTip := 3
  gMinMax := 3
  allowC4 := true
  allowC6 := true
  e1Flag := true
  flags := 36
  exclBkts := [⟨3, 3, 4, 6, 3, 3⟩]
  eq8Rows := #[⟨1, 0, 0, 0, 0, S / 2, 0⟩]
  gamEntries := #[]
  motherTables := #[#[10, 20, 30]]
  tableEntries := #[⟨0, [(1, -5)]⟩]
  faceBounds := #[-(S / 4), -(S / 8)]
  bndOrdBounds := #[-(S / 4)]
  bndCutBounds := #[-(S / 8)]
  bucketDPs := #[sampleD2BucketDP]

theorem sampleD2Bundle_certified :
    checkD2Bundle sampleD2Bundle = true ∧
    checkD2BucketComplement [sampleD2Bucket, ⟨3, 3, 4, 6, 3, 3⟩] sampleD2Bundle = true := by
  decide +kernel

end DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
