module

public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle

@[expose] public section

/-!
Pure `O(E)` serialized-potential flow-duality checker (kinds `101`, `102`,
`103`) and complete kernel soundness proof.

Instead of running Bellman-Ford, Floyd-Warshall, or factored-cap DP inside Lean,
certificates carry explicit integer potentials `(Pi, Psi)` and factored-cap DP
layer witnesses. Verification reduces to linear passes checking:
1. `Psi` block inequalities `(M, FM, D)` on `xb ≥ 2` chains (`checkK4PsiBlock`),
2. Factored `C6` layer inequalities (`checkK4FactoredC6`),
3. Deep-core (`condB`/`condC` or `intCoreRows`, with optional per-role `mTau`)
   inequalities,
4. Directed cycle-edge potential inequalities `w(u, v) ≤ Pi[v] - Pi[u]`,
5. Strict negativity of the global upper budget `U_hi(f) < 0` on `[fLo, fHi]`.

All inactive historical flags (`reg = 0`, `br_guard = 1`, `m_tau_mode = 2`,
`max_c2 = 1 ∧ exact_c2 = 0`) are excluded by design; `no00` is strictly guarded
and bound to an explicit hypothesis in soundness; `kind = 102` complement-set
exclusion (`exclCoreTuples`) is backed by exact `peeled ∪ excl == parent`
accounting (`k4_union_excluded`).
-/

namespace DiskCovering.N30.Lower.Energy.FlowDuality

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj PadSpec PadDomain padObj)
open scoped BigOperators

/-! ### Section 1: Pure Computable Data Structures & Helper Functions -/

/-- Active K4 flow-duality certificate kinds:
- `kind = 101` (standard): flow-duality slice with `cut_mult = 2` and `B = BFull`.
- `kind = 102` (complement): complement-set slice with explicit `exclCoreTuples` and `B = BFull`.
- `kind = 103` (leaf-cut): leaf-cut `cut_mult = 4` slice with `a = 1, m_orig = 3, B + 1 = BFull`. -/
inductive K4Kind where
  | v4f
  | v5Excl
  | v4fCm4
  deriving DecidableEq, Repr

/-- Canonical finite planar deep-core tuple `(graphId, degs, branches, dddFaces)`. -/
structure IntCoreTuple where
  graphId : Nat
  degs : Array Nat
  branches : Array Nat
  dddFaces : Nat
  deriving DecidableEq, Repr

/-- Upper-rounded integer enclosure of `(num / den) * π` at fixed-point scale `S = 2^64`. -/
def upperPiRat (num den : Int) : Int :=
  (FixedIv.mul (FixedIv.ofFrac num den) FixedIv.pi).hi

/-- Lower/upper cyclic run bounds `(L2, U2, L3, U3)` for a deep vertex with `t`
incident edges and `b` marked edges. -/
def n23Bounds (t b : Nat) : Nat × Nat × Nat × Nat :=
  (t - b, t - 1, t - 2 * b, t - 2)

/-- Weighted `n2 / n3` run-length penalty term for a deep vertex `(t, b)`. -/
def evalN23Term (mu2Lo mu2Hi mu3Lo mu3Hi : Int) (t b : Nat) : Int :=
  let (l2, u2, l3, u3) := n23Bounds t b
  mu2Hi * (u2 : Int) - mu2Lo * (l2 : Int) + mu3Hi * (u3 : Int) - mu3Lo * (l3 : Int)

/-- Sum of raw certified upper bounds indexed by `idxs` from `bounds`. -/
def sumBoundIdxs (bounds : Array Int) : List Nat → Option Int
  | [] => some 0
  | idx :: rest =>
      if bounds.size ≤ idx then none
      else match sumBoundIdxs bounds rest with
           | none => none
           | some acc => some (bounds.getD idx 0 + acc)

/-- Safe 2D matrix lookup `M[i][j]` with sentinel `defaultVal`. -/
def matGet (M : Array (Array Int)) (i j : Nat) (defaultVal : Int) : Int :=
  (M.getD i #[]).getD j defaultVal

/-- Check that `M` is an `n × n` square integer matrix. -/
def isSquareMat (n : Nat) (M : Array (Array Int)) : Bool :=
  M.size == n && M.toList.all fun row => row.size == n

/-! ### Section 2: Serialized Zero-FW `Psi` Block & Zero-DP Factored `C6` Checkers -/

/-- One serialized `(M, FM, D)` block certifying `xb ≥ 2` chain bounds without
running Floyd-Warshall inside Lean. -/
structure K4PsiBlock where
  nT : Nat
  halfNeg : Int
  firstEdges : Array (Nat × Nat × Int)
  midEdges : Array (Nat × Nat × Int)
  lastEdges : Array (Nat × Nat × Int)
  matM : Array (Array Int)
  matFM : Array (Array Int)
  matD : Array (Array Int)
  deriving DecidableEq, Repr

/-- Pure `O(nT * |E_psi|)` zero-Floyd-Warshall verification of a `Psi` block:
1. `matM[i][i] = 0` for all `i < nT`,
2. For every mid-edge `(u, v, w)` and `i < nT`: `M[i][u] > halfNeg → M[i][u] + w ≤ M[i][v]`,
3. For every first-edge `(a, u, w)` and `v < nT`: `M[u][v] > halfNeg → w + M[u][v] ≤ FM[a][v]`,
4. For every last-edge `(v, b, w)` and `a < nT`: `FM[a][v] > halfNeg → FM[a][v] + w ≤ D[a][b]`. -/
def checkK4PsiBlock (blk : K4PsiBlock) : Bool :=
  blk.halfNeg < 0 &&
  isSquareMat blk.nT blk.matM &&
  isSquareMat blk.nT blk.matFM &&
  isSquareMat blk.nT blk.matD &&
  (List.range blk.nT).all (fun i => matGet blk.matM i i blk.halfNeg == 0) &&
  blk.midEdges.toList.all (fun (u, v, w) =>
    u < blk.nT && v < blk.nT &&
    (List.range blk.nT).all fun i =>
      let miu := matGet blk.matM i u blk.halfNeg
      if blk.halfNeg < miu then
        let miv := matGet blk.matM i v blk.halfNeg
        blk.halfNeg < miv && miu + w ≤ miv
      else true) &&
  blk.firstEdges.toList.all (fun (a, u, w) =>
    a < blk.nT && u < blk.nT &&
    (List.range blk.nT).all fun v =>
      let muv := matGet blk.matM u v blk.halfNeg
      if blk.halfNeg < muv then
        let fav := matGet blk.matFM a v blk.halfNeg
        blk.halfNeg < fav && w + muv ≤ fav
      else true) &&
  blk.lastEdges.toList.all (fun (v, b, w) =>
    v < blk.nT && b < blk.nT &&
    (List.range blk.nT).all fun a =>
      let fav := matGet blk.matFM a v blk.halfNeg
      if blk.halfNeg < fav then
        let dab := matGet blk.matD a b blk.halfNeg
        blk.halfNeg < dab && fav + w ≤ dab
      else true)

/-- Serialized zero-DP Bellman witness for one factored `C6` cap block:
`layerTables[0]` bounds `initWeights`; each `layerTables[t+1]` bounds
`layerTables[t][u] + w` across `stepLayers[t]`; and `outMax` bounds the last
layer. -/
structure K4FactoredC6Cert where
  nStates : Nat
  halfNeg : Int
  initWeights : Array (Nat × Int)
  stepLayers : Array (Array (Nat × Nat × Int))
  layerTables : Array (Array Int)
  outMax : Int
  deriving DecidableEq, Repr

/-- Pure `O(E_c6)` zero-DP check of a factored `C6` cap witness. -/
def checkK4FactoredC6 (fc : K4FactoredC6Cert) : Bool :=
  fc.halfNeg < 0 &&
  if fc.stepLayers.isEmpty && fc.layerTables.isEmpty then
    0 ≤ fc.outMax
  else
    fc.layerTables.size == fc.stepLayers.size + 1 &&
    fc.layerTables.toList.all (fun tbl => tbl.size == fc.nStates) &&
    (let l0 := fc.layerTables.getD 0 #[]
     fc.initWeights.toList.all fun (s, w) =>
       s < fc.nStates &&
       (if fc.halfNeg < w then
         let lv := l0.getD s fc.halfNeg
         fc.halfNeg < lv && w ≤ lv
        else true)) &&
    (List.range fc.stepLayers.size).all (fun t =>
      let prev := fc.layerTables.getD t #[]
      let cur := fc.layerTables.getD (t + 1) #[]
      (fc.stepLayers.getD t #[]).toList.all fun (u, v, w) =>
        u < fc.nStates && v < fc.nStates &&
        (let pv := prev.getD u fc.halfNeg
         if fc.halfNeg < pv && fc.halfNeg < w then
           let cv := cur.getD v fc.halfNeg
           fc.halfNeg < cv && pv + w ≤ cv
         else true)) &&
    (let lastTbl := fc.layerTables.getD (fc.layerTables.size - 1) #[]
     (List.range fc.nStates).all fun s =>
       let lv := lastTbl.getD s fc.halfNeg
       if fc.halfNeg < lv then lv ≤ fc.outMax else true)

/-! ### Section 3: K4 Slice Structures & Pure `O(E)` Checker -/

/-- `cond_B` constraint row (when `useIntCore = false` and `d ≥ 2`). -/
structure K4CondB where
  t0 : Nat
  t1 : Nat
  t2 : Nat
  faceIdx : Nat
  deriving DecidableEq, Repr

/-- `cond_C` constraint row (when `useIntCore = false`, including `d = 1`). -/
structure K4CondC where
  tauIdx : Nat
  tVal : Nat
  bVal : Nat
  rVal : Nat
  deriving DecidableEq, Repr

/-- Deep-vertex specification `(tauIdx, tVal, bVal)` inside an integer core row. -/
structure K4DeepSpec where
  tauIdx : Nat
  tVal : Nat
  bVal : Nat
  deriving DecidableEq, Repr

/-- One integer deep-core row (`useIntCore = true`). -/
structure K4IntCoreRow where
  fVal : Nat
  tuple : IntCoreTuple
  dddFaces : Array Nat
  deepSpecs : Array K4DeepSpec
  admAlphas : Array Nat
  deriving DecidableEq, Repr

/-- Directed transition edge kind in the K4 automaton. -/
inductive K4EdgeKind where
  | a1
  | a2Xb0
  | a2Xb1
  | a2Psi (blkIdx a b : Nat)
  | a3
  | a3Ear
  | a3Ear2 (fc6Idx : Option Nat)
  deriving DecidableEq, Repr

/-- One directed transition edge `(src -> dst)` in the K4 cycle graph.
All face, boundary, pad, `Psi`, factored `C6`, `π`-angle, and dual-price terms
are checked linearly against `Pi[dst] - Pi[src]`. -/
structure K4TransEdge where
  src : Nat
  dst : Nat
  kind : K4EdgeKind
  faceIdxs : Array Nat
  bndIdxs : Array Nat
  padIdxs : Array Nat
  piAngleNum : Int
  extraConst : Int
  cXb0 : Bool
  pbIn : Bool
  deriving DecidableEq, Repr

/-- Complete serialized K4 flow-duality slice certificate (`kind ∈ {101, 102, 103}`). -/
structure K4SliceCert where
  kind : K4Kind
  nTarget : Nat
  B : Nat
  BFull : Nat
  K : Nat
  d : Nat
  e1 : Nat
  a : Nat
  e2 : Nat
  sMin : Nat
  exactS : Bool
  allowS1 : Bool
  maxC2 : Bool
  fLo : Nat
  fHi : Nat
  useN3 : Bool
  useIntCore : Bool
  kOff : Nat
  intCoreLe : Bool
  no00 : Bool
  mTau : Bool
  gThrPrice : Nat
  mOrig : Nat
  exclCoreTuples : List IntCoreTuple
  den : Int
  L : Int
  pTau : Array Int
  A : Int
  Bp : Int
  Cs : Int
  Fd : Int
  Dd : Int
  dCoreByF : Array Int
  M : Int
  mAlphaList : Array Int
  Leaf : Int
  Me2 : Int
  M2 : Int
  lamEar : Int
  lamG : Int
  mu2Lo : Int
  mu2Hi : Int
  mu3Lo : Int
  mu3Hi : Int
  X : Array Int
  Y : Array Int
  Z : Array Int
  /-- Pre-certified `FaceAndRadialOracle` face upper bounds (at scale `S`). -/
  faceBounds : Array Int
  /-- Pre-certified `BoundaryOracle` boundary/cut/e2/leaf upper bounds (at scale `S`). -/
  bndBounds : Array Int
  /-- Pre-certified `FaceAndRadialOracle` virtual leaf pad upper bounds (at scale `S`). -/
  padBounds : Array Int
  condB : Array K4CondB
  condC : Array K4CondC
  intCoreRows : Array K4IntCoreRow
  psiBlocks : Array K4PsiBlock
  fc6Certs : Array K4FactoredC6Cert
  /-- Serialized node potentials `Pi` for every state of the K4 automaton. -/
  piPotentials : Array Int
  /-- All directed transition edges in the K4 automaton. -/
  edges : Array K4TransEdge
  deriving DecidableEq, Repr

/-- Active outer-boundary count `B0 = B - a - e1 - 2 * e2` remaining after
excising `a` attached leaves, `e1` single-cut ears, and `e2` double-cut quad
caps. -/
def K4SliceCert.B0 (cert : K4SliceCert) : Nat :=
  cert.B - cert.a - cert.e1 - 2 * cert.e2

theorem K4SliceCert.B0_add_excised {cert : K4SliceCert}
    (h : cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B) :
    cert.B0 + cert.a + cert.e1 + 2 * cert.e2 = cert.B := by
  unfold K4SliceCert.B0
  omega

theorem K4SliceCert.B0_cast_int {cert : K4SliceCert}
    (h : cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B) :
    (cert.B0 : Int) = (cert.B : Int) - (cert.a : Int) - (cert.e1 : Int) - 2 * (cert.e2 : Int) := by
  have hsum := cert.B0_add_excised h
  omega

/-- Check one `cond_B` inequality:
`H_hi[faceIdx] - ((if fHi > 0 then Fd else Cs) + Z[t0] + Z[t1] + Z[t2]) ≤ 0`. -/
def checkK4CondB (cert : K4SliceCert) (r : K4CondB) : Bool :=
  r.faceIdx < cert.faceBounds.size &&
  r.t0 < cert.Z.size && r.t1 < cert.Z.size && r.t2 < cert.Z.size &&
  (let base := if 0 < cert.fHi then cert.Fd else cert.Cs
   cert.faceBounds.getD r.faceIdx 0 -
     (base + cert.Z.getD r.t0 0 + cert.Z.getD r.t1 0 + cert.Z.getD r.t2 0) ≤ 0)

/-- Check one `cond_C` inequality:
`upperPiRat(-2 * pTau[tau], den) + t*X[tau] + 2*b*Y[tau] + r*Z[tau] + n23 - Dd ≤ 0`. -/
def checkK4CondC (cert : K4SliceCert) (r : K4CondC) : Bool :=
  r.tauIdx < cert.pTau.size &&
  r.tauIdx < cert.X.size && r.tauIdx < cert.Y.size && r.tauIdx < cert.Z.size &&
  (let lhs := upperPiRat (-2 * cert.pTau.getD r.tauIdx 0) cert.den +
     (r.tVal : Int) * cert.X.getD r.tauIdx 0 +
     2 * (r.bVal : Int) * cert.Y.getD r.tauIdx 0 +
     (r.rVal : Int) * cert.Z.getD r.tauIdx 0 +
     evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi r.tVal r.bVal
   lhs - cert.Dd ≤ 0)

/-- Sum of deep-vertex terms in one integer deep-core row. -/
def evalK4DeepSpecs (cert : K4SliceCert) : List K4DeepSpec → Option Int
  | [] => some 0
  | ds :: rest =>
      if cert.pTau.size ≤ ds.tauIdx || cert.X.size ≤ ds.tauIdx || cert.Y.size ≤ ds.tauIdx then
        none
      else
        match evalK4DeepSpecs cert rest with
        | none => none
        | some acc =>
            let term := upperPiRat (-2 * cert.pTau.getD ds.tauIdx 0) cert.den +
              (ds.tVal : Int) * cert.X.getD ds.tauIdx 0 +
              2 * (ds.bVal : Int) * cert.Y.getD ds.tauIdx 0 +
              evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal
            some (term + acc)

/-- Check one integer deep-core row (with optional `mTau` per-role `M_alpha` check). -/
def checkK4IntCoreRow (cert : K4SliceCert) (r : K4IntCoreRow) : Bool :=
  cert.fLo ≤ r.fVal && r.fVal ≤ cert.fHi &&
  r.fVal - cert.fLo < cert.dCoreByF.size &&
  match sumBoundIdxs cert.faceBounds r.dddFaces.toList,
        evalK4DeepSpecs cert r.deepSpecs.toList with
  | some fSum, some dSum =>
      let dc := cert.dCoreByF.getD (r.fVal - cert.fLo) 0
      let lhs := fSum + dSum
      if cert.mTau then
        r.admAlphas.toList.all fun ai =>
          ai < cert.mAlphaList.size && lhs + cert.mAlphaList.getD ai 0 - dc ≤ 0
      else
        lhs - dc ≤ 0
  | _, _ => false

/-- Evaluate the serialized integer upper weight of one directed transition edge
(returns `none` if any index is out of bounds or a `Psi` entry is unreachable). -/
def evalK4EdgeWeight (cert : K4SliceCert) (e : K4TransEdge) : Option Int :=
  match sumBoundIdxs cert.faceBounds e.faceIdxs.toList,
        sumBoundIdxs cert.bndBounds e.bndIdxs.toList,
        sumBoundIdxs cert.padBounds e.padIdxs.toList with
  | some fSum, some bSum, some pSum =>
      let n2Pen : Int := if e.cXb0 then cert.mu2Lo - cert.mu2Hi else 0
      let n3Pen : Int := if cert.useN3 && e.pbIn && e.cXb0 then cert.mu3Lo - cert.mu3Hi else 0
      let ang : Int := if e.piAngleNum == 0 then 0 else upperPiRat e.piAngleNum cert.den
      let base := fSum + bSum + pSum + ang + e.extraConst + n2Pen + n3Pen
      match e.kind with
      | .a2Psi blkIdx a b =>
          if cert.psiBlocks.size ≤ blkIdx then none
          else
            let blk := cert.psiBlocks.getD blkIdx
              ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
            if blk.nT ≤ a || blk.nT ≤ b then none
            else
              let dv := matGet blk.matD a b blk.halfNeg
              if dv ≤ blk.halfNeg then none
              else some (base + dv)
      | .a3Ear2 (some fc6Idx) =>
          if cert.fc6Certs.size ≤ fc6Idx then none
          else
            let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
            some (base + fc.outMax)
      | _ => some base
  | _, _, _ => none

/-- Check one directed edge against serialized node potentials `Pi`:
`evalK4EdgeWeight cert e ≤ Pi[e.dst] - Pi[e.src]`. -/
def checkK4Edge (cert : K4SliceCert) (e : K4TransEdge) : Bool :=
  e.src < cert.piPotentials.size && e.dst < cert.piPotentials.size &&
  match evalK4EdgeWeight cert e with
  | none => false
  | some w => w ≤ cert.piPotentials.getD e.dst 0 - cert.piPotentials.getD e.src 0

/-- Global scalar budget upper bound `U_hi(f)` (at fixed-point scale `S`) for a
given inner-face count `f ∈ [fLo, fHi]`, using the active outer-boundary count
`cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2`. -/
def evalK4BudgetHi (cert : K4SliceCert) (fVal : Nat) : Int :=
  let coreRhs : Int :=
    if cert.useIntCore then cert.dCoreByF.getD (fVal - cert.fLo) 0
    else (if 0 < cert.fHi then (fVal : Int) * cert.Fd else 0) + (cert.d : Int) * cert.Dd
  let mTerm : Int := if cert.mTau then 0 else (cert.e1 : Int) * cert.M
  let c2Term : Int := if cert.maxC2 then cert.M2 else 0
  let neg2PiL : Int := upperPiRat (-2 * cert.L) cert.den
  (cert.K : Int) * cert.A +
    (cert.B0 : Int) * cert.Bp +
    ((2 * (cert.d : Int) - 2 - (fVal : Int))) * cert.Cs +
    coreRhs + mTerm +
    (cert.a : Int) * cert.Leaf +
    (cert.e2 : Int) * cert.Me2 +
    c2Term -
    (cert.sMin : Int) * cert.lamEar -
    cert.lamG +
    neg2PiL

/-- Pure `O(E)` top-level K4 slice checker (`kind ∈ {101, 102, 103}`).
Drops all inactive flags (`reg=0`, `br_guard`, `nu_d`, `m_tau_mode=2`,
`max_c2=1 ∧ exact_c2=0`) and performs zero Bellman-Ford / Floyd-Warshall search. -/
def checkK4Slice (cert : K4SliceCert) : Bool :=
  0 < cert.den &&
  1 ≤ cert.d &&
  cert.fLo ≤ cert.fHi &&
  cert.sMin ≤ 2 &&
  cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B &&
  -- Kind-specific invariants (101 / 102 / 103)
  (match cert.kind with
   | .v4f => cert.exclCoreTuples.isEmpty && cert.B == cert.BFull
   | .v5Excl => cert.useIntCore && cert.B == cert.BFull
   | .v4fCm4 =>
       cert.exclCoreTuples.isEmpty &&
       cert.mOrig == 3 && cert.a == 1 && cert.e2 == 0 &&
       cert.B + 1 == cert.BFull &&
       cert.K + cert.d + cert.a + cert.BFull == cert.nTarget) &&
  -- `d == 1` guard
  (if cert.d == 1 then
     cert.fLo == 0 && cert.fHi == 0 && !cert.useIntCore && cert.condB.isEmpty
   else true) &&
  -- `no00` strict guard
  (if cert.no00 then
     !cert.allowS1 && !cert.maxC2 && cert.a == 0 && cert.e2 == 0 && cert.e1 ≤ 2
   else true) &&
  -- `mTau` strict guard (`m_tau_mode ∈ {0, 1}` only)
  (if cert.mTau then
     cert.useIntCore && cert.e1 == 1 && cert.e2 == 0 && cert.a == 0 &&
     !cert.maxC2 && cert.M == 0 && !cert.mAlphaList.isEmpty
   else cert.mAlphaList.isEmpty) &&
  -- Dual sign and zero-coupling guards
  0 ≤ cert.mu2Lo && 0 ≤ cert.mu2Hi && 0 ≤ cert.mu3Lo && 0 ≤ cert.mu3Hi &&
  (if cert.exactS then cert.sMin == 1 else 0 ≤ cert.lamEar) &&
  (if cert.gThrPrice == 0 then cert.lamG == 0 else 0 ≤ cert.lamG) &&
  (if cert.maxC2 then true else cert.M2 == 0) &&
  (if cert.e1 == 0 then cert.M == 0 else true) &&
  (if cert.a == 0 then cert.Leaf == 0 else true) &&
  (if cert.e2 == 0 then cert.Me2 == 0 else true) &&
  (if 0 < cert.mu3Lo || 0 < cert.mu3Hi then cert.useN3 else true) &&
  (if 0 < cert.mu2Lo || 0 < cert.mu2Hi || 0 < cert.mu3Lo || 0 < cert.mu3Hi then
     2 ≤ cert.d else true) &&
  -- Integer core offset guards
  (if cert.useIntCore then
     cert.kOff ≤ 4 && cert.fHi - cert.fLo + 1 ≤ cert.dCoreByF.size
   else true) &&
  -- Serialized `Psi` blocks & factored `C6` witnesses
  cert.psiBlocks.toList.all checkK4PsiBlock &&
  cert.fc6Certs.toList.all checkK4FactoredC6 &&
  -- Core inequalities
  (if cert.useIntCore then
     cert.intCoreRows.toList.all (checkK4IntCoreRow cert)
   else
     cert.condB.toList.all (checkK4CondB cert) &&
     cert.condC.toList.all (checkK4CondC cert)) &&
  -- `O(E)` potential inequalities on every automaton transition edge
  cert.edges.toList.all (checkK4Edge cert) &&
  -- Strict negativity of `U_hi(f)` for every `f ∈ [fLo, fHi]`
  (List.range (cert.fHi - cert.fLo + 1)).all fun df =>
    evalK4BudgetHi cert (cert.fLo + df) < 0

/-- Exact finite-set union check for `kind = 102` complement-set peeling:
every `t ∈ parent` lies in `peeled ∪ excl`. -/
def checkCoreUnion (parent peeled excl : List IntCoreTuple) : Bool :=
  parent.all fun t => peeled.contains t || excl.contains t

/-! ### Section 4: Combinatorial & Graph-Potential Soundness Lemmas -/

section CombinatorialSoundness

/-- Cyclic run-length bounds `t - b ≤ n_2 ≤ t - 1` and `t - 2b ≤ n_3 ≤ t - 2`
for any cyclic binary marker `mark: Fin t → Bool` with `1 ≤ b` marked entries. -/
theorem k4_n2_n3_cyclic_bounds {t : Nat} (ht : 2 ≤ t) (mark : Fin t → Bool)
    (b : Nat) (hb_eq : (Finset.univ.filter fun i : Fin t => mark i = true).card = b)
    (hb_pos : 1 ≤ b) :
    let n2 := (Finset.univ.filter fun i : Fin t => mark i = false).card
    let nextIdx : Fin t → Fin t := fun i => ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
    let n3 := (Finset.univ.filter fun i : Fin t => mark i = false ∧ mark (nextIdx i) = false).card
    t - b ≤ n2 ∧ n2 ≤ t - 1 ∧ t - 2 * b ≤ n3 ∧ n3 ≤ t - 2 := by
  intro n2 nextIdx n3
  set marked := Finset.univ.filter fun i : Fin t => mark i = true
  set unmarked := Finset.univ.filter fun i : Fin t => mark i = false
  have hpart : marked.card + unmarked.card = t := by
    have hdisj : Disjoint marked unmarked := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    have hunion : marked ∪ unmarked = Finset.univ := by
      ext i
      simp only [marked, unmarked, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases mark i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hn2_eq : unmarked.card = t - b := by omega
  have hnext_inj : Function.Injective nextIdx := by
    intro i j hij
    have hval : (i.val + 1) % t = (j.val + 1) % t := congrArg Fin.val hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi' : i.val + 1 = t
    · by_cases hj' : j.val + 1 = t
      · omega
      · rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · by_cases hj' : j.val + 1 = t
      · rw [hj', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hnext_bij : Function.Bijective nextIdx :=
    (Finite.injective_iff_bijective).mp hnext_inj
  -- Complement of n3-set is `marked ∪ preimage(marked)`
  set S3 := Finset.univ.filter fun i : Fin t => mark i = false ∧ mark (nextIdx i) = false
  set preMarked := Finset.univ.filter fun i : Fin t => mark (nextIdx i) = true
  have hpre_card : preMarked.card = b := by
    rw [← hb_eq]
    apply Finset.card_bij (fun i _ => nextIdx i)
    · intro i hi
      simp only [preMarked, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [marked, hi]
    · intro i _ j _ h; exact hnext_inj h
    · intro j hj
      obtain ⟨i, rfl⟩ := hnext_bij.2 j
      simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨i, by simp [preMarked, hj], rfl⟩
  have hcomp_card : (marked ∪ preMarked).card + S3.card = t := by
    have hdisj : Disjoint (marked ∪ preMarked) S3 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
      simp only [marked, preMarked, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi1
      rcases hi1 with h1 | h2
      · rw [hi2.1] at h1; cases h1
      · rw [hi2.2] at h2; cases h2
    have hunion : (marked ∪ preMarked) ∪ S3 = Finset.univ := by
      ext i
      simp only [marked, preMarked, S3, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases mark i <;> cases mark (nextIdx i) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hunion_le : (marked ∪ preMarked).card ≤ 2 * b := by
    have h1 := Finset.card_union_le marked preMarked
    omega
  -- If `S3` is nonempty, `marked ∪ preMarked` has at least 2 elements (a marked `i` and its predecessor)
  have hn3_upper : n3 ≤ t - 2 := by
    by_cases hS3 : S3.card = 0
    · change S3.card ≤ t - 2; omega
    · have hmarked_ne : marked.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i0, hi0⟩ := hmarked_ne
      obtain ⟨ip, hip⟩ := hnext_bij.2 i0
      have hip_ne : ip ≠ i0 := by
        intro heq
        subst heq
        have hval : (ip.val + 1) % t = ip.val := congrArg Fin.val hip
        have := ip.isLt
        by_cases h1 : ip.val + 1 = t
        · rw [h1, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hboth : ({i0, ip} : Finset (Fin t)) ⊆ marked ∪ preMarked := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_union_left _ hi0
        · apply Finset.mem_union_right
          simp only [preMarked, Finset.mem_filter, Finset.mem_univ, true_and, hip]
          exact (Finset.mem_filter.mp hi0).2
      have htwo : 2 ≤ (marked ∪ preMarked).card := by
        have hc := Finset.card_le_card hboth
        rw [Finset.card_pair hip_ne.symm] at hc
        exact hc
      change S3.card ≤ t - 2
      omega
  refine ⟨by change t - b ≤ unmarked.card; omega,
          by change unmarked.card ≤ t - 1; omega, ?_, hn3_upper⟩
  change t - 2 * b ≤ S3.card
  omega

/-- Mid-chain path invariant for `checkK4PsiBlock`: any path of `midEdges` from
`u` to `v` has total weight bounded above by `matM[u][v]`. -/
theorem k4_psi_mid_path_le {blk : K4PsiBlock} (hchk : checkK4PsiBlock blk = true)
    (i u : Nat) (hi : i < blk.nT) (hu : u < blk.nT)
    (hreach : blk.halfNeg < matGet blk.matM i u blk.halfNeg)
    (path : List (Nat × Nat × Int)) (v : Nat)
    (hchain : ∀ p ∈ path, p ∈ blk.midEdges.toList)
    (hwalk : path.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none) (some u) = some v) :
    blk.halfNeg < matGet blk.matM i v blk.halfNeg ∧
    matGet blk.matM i u blk.halfNeg + (path.map (fun e => e.2.2)).sum ≤
      matGet blk.matM i v blk.halfNeg := by
  induction path generalizing u with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at hwalk
    subst hwalk
    exact ⟨hreach, by simp⟩
  | cons e rest ih =>
    rcases e with ⟨e1, e2, w⟩
    simp only [List.foldl_cons] at hwalk
    have he1 : u = e1 := by
      by_cases h : (some u == some e1) = true
      · simpa using h
      · have hf : (some u == some e1) = false := Bool.eq_false_iff.mpr h
        have hnone : ∀ l : List (Nat × Nat × Int),
            l.foldl (fun cur x => if cur == some x.1 then some x.2.1 else none) none = none := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ihl => simpa using ihl
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hwalk
        rw [hnone] at hwalk
        cases hwalk
    subst he1
    simp only [beq_self_eq_true, ↓reduceIte] at hwalk
    have hmem : (u, e2, w) ∈ blk.midEdges.toList := hchain _ List.mem_cons_self
    unfold checkK4PsiBlock at hchk
    simp only [Bool.and_eq_true] at hchk
    have hmidAll := hchk.1.1.2
    have hstep := List.all_eq_true.mp hmidAll (u, e2, w) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    have he2lt : e2 < blk.nT := hstep.1.2
    have hiMem : i ∈ List.range blk.nT := List.mem_range.mpr hi
    have hstepI := List.all_eq_true.mp hstep.2 i hiMem
    simp only [hreach, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstepI
    have hrest := ih e2 he2lt hstepI.1
      (fun p hp => hchain p (List.mem_cons_of_mem _ hp)) hwalk
    refine ⟨hrest.1, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    linarith [hstepI.2, hrest.2]

/-- Complete `Psi`-block soundness theorem: any valid `xb ≥ 2` chain
`a --(firstEdge)--> u_0 --(midEdges)--> v --(lastEdge)--> b` has total integer
weight `≤ matD[a][b]` (zero Floyd-Warshall proof required!). -/
theorem k4_psi_block_path_le {blk : K4PsiBlock} (hchk : checkK4PsiBlock blk = true)
    {a u v b : Nat} {wFirst wLast : Int} {midPath : List (Nat × Nat × Int)}
    (hFirst : (a, u, wFirst) ∈ blk.firstEdges.toList)
    (hMid : ∀ p ∈ midPath, p ∈ blk.midEdges.toList)
    (hWalk : midPath.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none) (some u) = some v)
    (hLast : (v, b, wLast) ∈ blk.lastEdges.toList) :
    blk.halfNeg < matGet blk.matD a b blk.halfNeg ∧
    wFirst + (midPath.map (fun e => e.2.2)).sum + wLast ≤
      matGet blk.matD a b blk.halfNeg := by
  have hchk0 := hchk
  unfold checkK4PsiBlock at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hneg : blk.halfNeg < 0 := hchk.1.1.1.1.1.1.1
  have hdiagAll := hchk.1.1.1.2
  have hfirstAll := hchk.1.2
  have hlastAll := hchk.2
  have hfirstE := List.all_eq_true.mp hfirstAll (a, u, wFirst) hFirst
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfirstE
  have halt : a < blk.nT := hfirstE.1.1
  have hult : u < blk.nT := hfirstE.1.2
  have hdiagU : matGet blk.matM u u blk.halfNeg = 0 := by
    have h1 := List.all_eq_true.mp hdiagAll u (List.mem_range.mpr hult)
    simpa using h1
  have hreachU : blk.halfNeg < matGet blk.matM u u blk.halfNeg := by omega
  have hmidRes := k4_psi_mid_path_le hchk0 u u hult hult hreachU midPath v hMid hWalk
  have hvlt : v < blk.nT := by
    have hlastE := List.all_eq_true.mp hlastAll (v, b, wLast) hLast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlastE
    exact hlastE.1.1
  have hfirstV := List.all_eq_true.mp hfirstE.2 v (List.mem_range.mpr hvlt)
  simp only [hmidRes.1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfirstV
  have hlastE := List.all_eq_true.mp hlastAll (v, b, wLast) hLast
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlastE
  have hlastA := List.all_eq_true.mp hlastE.2 a (List.mem_range.mpr halt)
  simp only [hfirstV.1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hlastA
  refine ⟨hlastA.1, ?_⟩
  omega

/-- Soundness of serialized factored `C6` Bellman layers: any feasible chain
through the `L` layers of `fc` has total weight `≤ fc.outMax`. -/
theorem k4_factored_c6_path_le {fc : K4FactoredC6Cert} (hchk : checkK4FactoredC6 fc = true)
    (hnonempty : ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty))
    {s0 : Nat} {w0 : Int} (hInit : (s0, w0) ∈ fc.initWeights.toList)
    (hw0 : fc.halfNeg < w0)
    (steps : List (Nat × Nat × Int)) (sEnd : Nat)
    (hlen : steps.length = fc.stepLayers.size)
    (hmem : ∀ (t : Nat) (ht : t < steps.length),
      steps[t] ∈ (fc.stepLayers.getD t #[]).toList ∧ fc.halfNeg < steps[t].2.2)
    (hwalk : steps.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none) (some s0) = some sEnd) :
    w0 + (steps.map (fun e => e.2.2)).sum ≤ fc.outMax := by
  unfold checkK4FactoredC6 at hchk
  have hnotEmpty : (fc.stepLayers.isEmpty && fc.layerTables.isEmpty) = false :=
    Bool.eq_false_iff.mpr hnonempty
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  obtain ⟨_, ⟨⟨⟨⟨hsz, _⟩, hinitAll⟩, hstepsAll⟩, hlastAll⟩⟩ := hchk
  have hinit0 := List.all_eq_true.mp hinitAll (s0, w0) hInit
  simp only [hw0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hinit0
  -- Prove by induction on prefix length `k ≤ steps.length`
  suffices hinv : ∀ k (hk : k ≤ steps.length),
      ∃ sk,
        (steps.take k).foldl (fun cur e => if cur == some e.1 then some e.2.1 else none) (some s0) = some sk ∧
        sk < fc.nStates ∧
        fc.halfNeg < (fc.layerTables.getD k #[]).getD sk fc.halfNeg ∧
        w0 + ((steps.take k).map (fun e => e.2.2)).sum ≤ (fc.layerTables.getD k #[]).getD sk fc.halfNeg by
    obtain ⟨sk, hfold, hskLt, hskReach, hskLe⟩ := hinv steps.length le_rfl
    rw [List.take_length] at hfold hskLe
    have hlastEq : fc.layerTables.size - 1 = steps.length := by omega
    have hlastCheck := List.all_eq_true.mp hlastAll sk (List.mem_range.mpr hskLt)
    rw [hlastEq] at hlastCheck
    simp only [hskReach, ↓reduceIte, decide_eq_true_eq] at hlastCheck
    omega
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s0, by simp, hinit0.1, hinit0.2.1, by simpa using hinit0.2.2⟩
  | succ k ih =>
    intro hk
    obtain ⟨sk, hfoldK, hskLt, hskReach, hskLe⟩ := ih (Nat.le_of_succ_le hk)
    have htk : k < steps.length := hk
    have htake : steps.take (k + 1) = steps.take k ++ [steps[k]] := List.take_succ_eq_append_getElem htk
    have hstepMem := hmem k htk
    have hstepBound : k < fc.stepLayers.size := by omega
    have hlayerOk := List.all_eq_true.mp hstepsAll k (List.mem_range.mpr hstepBound)
    have htrOk := List.all_eq_true.mp hlayerOk steps[k] hstepMem.1
    rcases hst : steps[k] with ⟨u, v, w⟩
    rw [hst] at hstepMem htrOk htake
    -- Show `sk = u` from `hwalk`
    have hsplit : steps = steps.take (k + 1) ++ steps.drop (k + 1) := (List.take_append_drop _ _).symm
    have hskEqU : sk = u := by
      by_contra hne
      have hneB : (some sk == some u) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
        exact hne
      have hnoneFold : ∀ l : List (Nat × Nat × Int),
          l.foldl (fun cur x => if cur == some x.1 then some x.2.1 else none) none = none := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ihl => simpa using ihl
      rw [hsplit, List.foldl_append, htake, List.foldl_append, hfoldK] at hwalk
      simp only [List.foldl_cons, hneB, Bool.false_eq_true, ↓reduceIte, hnoneFold] at hwalk
      cases hwalk
    subst hskEqU
    simp only [Bool.and_eq_true, decide_eq_true_eq, hskReach, hstepMem.2, and_self, ↓reduceIte] at htrOk
    refine ⟨v, ?_, htrOk.1.2, htrOk.2.1, ?_⟩
    · rw [htake, List.foldl_append, hfoldK]
      simp
    · rw [htake, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega

/-- Exact cycle-telescoping lemma: for any directed chain of edges `(u_i, v_i, w_i)`
with `w_i ≤ Pi[v_i] - Pi[u_i]`, the sum of weights is `≤ Pi[v_end] - Pi[u_start]`. -/
theorem k4_path_telescoping (Pi : Nat → Int) :
    ∀ (edges : List (Nat × Nat × Int)) (uStart uEnd : Nat),
      (∀ e ∈ edges, e.2.2 ≤ Pi e.2.1 - Pi e.1) →
      edges.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none) (some uStart) = some uEnd →
      (edges.map (fun e => e.2.2)).sum ≤ Pi uEnd - Pi uStart := by
  intro edges
  induction edges with
  | nil =>
    intro uStart uEnd _ hwalk
    simp only [List.foldl_nil, Option.some.injEq] at hwalk
    subst hwalk; simp
  | cons e rest ih =>
    intro uStart uEnd hle hwalk
    rcases e with ⟨u, v, w⟩
    simp only [List.foldl_cons] at hwalk
    have hu : uStart = u := by
      by_cases h : (some uStart == some u) = true
      · simpa using h
      · have hf : (some uStart == some u) = false := Bool.eq_false_iff.mpr h
        have hnone : ∀ l : List (Nat × Nat × Int),
            l.foldl (fun cur x => if cur == some x.1 then some x.2.1 else none) none = none := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ihl => simpa using ihl
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hwalk
        rw [hnone] at hwalk; cases hwalk
    subst hu
    simp only [beq_self_eq_true, ↓reduceIte] at hwalk
    have h1 : w ≤ Pi v - Pi uStart := hle _ List.mem_cons_self
    have h2 := ih v uEnd (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hwalk
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Closed-Cycle Telescoping Theorem**: around any closed directed cycle
`uStart → ... → uStart` of edges satisfying `w ≤ Pi[dst] - Pi[src]`,
the sum of edge weights is `≤ 0`. -/
theorem k4_cycle_telescoping (Pi : Nat → Int) (edges : List (Nat × Nat × Int)) (uStart : Nat)
    (hle : ∀ e ∈ edges, e.2.2 ≤ Pi e.2.1 - Pi e.1)
    (hclosed : edges.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none) (some uStart) =
      some uStart) :
    (edges.map (fun e => e.2.2)).sum ≤ 0 := by
  have h := k4_path_telescoping Pi edges uStart uStart hle hclosed
  omega

end CombinatorialSoundness

/-! ### Section 5: Real Semantics, Oracle Binding & Soundness Theorems -/

noncomputable section

theorem K4SliceCert.B0_cast_real {cert : K4SliceCert}
    (h : cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B) :
    (cert.B0 : ℝ) = (cert.B : ℝ) - (cert.a : ℝ) - (cert.e1 : ℝ) - 2 * (cert.e2 : ℝ) := by
  have hsum := cert.B0_add_excised h
  have hsumR : (cert.B0 : ℝ) + (cert.a : ℝ) + (cert.e1 : ℝ) + 2 * (cert.e2 : ℝ) = (cert.B : ℝ) := by
    exact_mod_cast hsum
  linarith

theorem checkK4Slice_header_invariants {cert : K4SliceCert} (hchk : checkK4Slice cert = true) :
    0 < cert.den ∧
    cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B ∧
    (cert.kind = .v4fCm4 → cert.B + 1 = cert.BFull ∧ cert.a = 1 ∧ cert.e2 = 0) ∧
    (cert.kind ≠ .v4fCm4 → cert.B = cert.BFull) := by
  unfold checkK4Slice at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  obtain ⟨hden, _, _, _, hB0, hkind, _⟩ := hchk
  refine ⟨hden, hB0, ?_, ?_⟩
  · intro hk
    rw [hk] at hkind
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hkind
    exact ⟨hkind.2.2.2.2.1, hkind.2.2.1, hkind.2.2.2.1⟩
  · intro hne
    cases hk : cert.kind with
    | v4f =>
      rw [hk] at hkind
      simp only [Bool.and_eq_true, beq_iff_eq] at hkind
      exact hkind.2
    | v5Excl =>
      rw [hk] at hkind
      simp only [Bool.and_eq_true, beq_iff_eq] at hkind
      exact hkind.2
    | v4fCm4 => exact (hne hk).elim

theorem checkK4Slice_B0_le {cert : K4SliceCert} (hchk : checkK4Slice cert = true) :
    cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B :=
  (checkK4Slice_header_invariants hchk).2.1

theorem upperPiRat_ge {num den : Int} (hden : den ≠ 0) :
    ((num : ℝ) / (den : ℝ)) * Real.pi ≤ (upperPiRat num den : ℝ) / (S : ℝ) := by
  unfold upperPiRat
  exact (FixedIv.mul_contains (FixedIv.ofFrac_contains hden) FixedIv.pi_contains).2

theorem sumBoundIdxs_sound {bounds : Array Int} {vals : Nat → ℝ}
    (hb : ∀ idx < bounds.size, vals idx ≤ (bounds.getD idx 0 : ℝ) / (S : ℝ)) :
    ∀ {idxs : List Nat} {acc : Int},
      sumBoundIdxs bounds idxs = some acc →
      (idxs.map vals).sum ≤ (acc : ℝ) / (S : ℝ) := by
  intro idxs
  induction idxs with
  | nil =>
    intro acc h
    simp only [sumBoundIdxs, Option.some.injEq] at h
    subst h; simp
  | cons idx rest ih =>
    intro acc h
    simp only [sumBoundIdxs] at h
    by_cases hlt : bounds.size ≤ idx
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      cases hrec : sumBoundIdxs bounds rest with
      | none => simp [hrec] at h
      | some sub =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have h1 := hb idx (Nat.lt_of_not_ge hlt)
        have h2 := ih hrec
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith

/-- Soundness of the certified face, boundary, and pad upper-bound arrays inside
a `K4SliceCert`. -/
structure K4OracleValid (cert : K4SliceCert)
    (faceVal bndVal padVal : Nat → ℝ) : Prop where
  face_le : ∀ idx < cert.faceBounds.size,
    faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  bnd_le : ∀ idx < cert.bndBounds.size,
    bndVal idx ≤ (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)
  pad_le : ∀ idx < cert.padBounds.size,
    padVal idx ≤ (cert.padBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Direct constructor of `K4OracleValid` from `FaceSpec`, `BoundarySpec`
(covering `C_ij`, `D_cut`, `C_e2`, `C_leaf`), and `PadSpec` (`T_pad`) certificates. -/
theorem k4OracleValid_of_m2_oracles {cert : K4SliceCert}
    {faceVal bndVal padVal : Nat → ℝ}
    (faceSpec : Nat → FaceSpec) (bndSpec : Nat → BoundarySpec) (padSpec : Nat → PadSpec)
    (hFace : ∀ idx < cert.faceBounds.size,
      ∃ ρ t0 t1 t2, FaceDomain (faceSpec idx).ordered ρ t0 t1 t2 ∧
        faceVal idx ≤ faceObj (faceSpec idx) ρ t0 t1 t2 ∧
        faceObj (faceSpec idx) ρ t0 t1 t2 ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hBnd : ∀ idx < cert.bndBounds.size,
      ∃ si sj d etaI, BoundaryDomain (bndSpec idx) si sj d etaI ∧
        bndVal idx ≤ boundaryObj (bndSpec idx) si sj
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) si)
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) sj) d etaI ∧
        boundaryObj (bndSpec idx) si sj
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) si)
          (betaOfS ((bndSpec idx).qNum / (bndSpec idx).qDen) sj) d etaI ≤
          (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hPad : ∀ idx < cert.padBounds.size,
      ∃ u v th thA, PadDomain u v th thA ∧
        padVal idx ≤ padObj (padSpec idx) u v th thA ∧
        padObj (padSpec idx) u v th thA ≤ (cert.padBounds.getD idx 0 : ℝ) / (S : ℝ)) :
    K4OracleValid cert faceVal bndVal padVal where
  face_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hFace idx hlt; exact h1.trans h2
  bnd_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hBnd idx hlt; exact h1.trans h2
  pad_le idx hlt := by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hPad idx hlt; exact h1.trans h2

/-- Real-valued global upper budget `U(f)` of a `K4SliceCert`, using the active
outer-boundary count `cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2`. -/
def evalK4BudgetReal (cert : K4SliceCert) (fVal : Nat) : ℝ :=
  let coreRhs : ℝ :=
    if cert.useIntCore then (cert.dCoreByF.getD (fVal - cert.fLo) 0 : ℝ) / (S : ℝ)
    else (if 0 < cert.fHi then (fVal : ℝ) * ((cert.Fd : ℝ) / (S : ℝ)) else 0) +
         (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ))
  let mTerm : ℝ := if cert.mTau then 0 else (cert.e1 : ℝ) * ((cert.M : ℝ) / (S : ℝ))
  let c2Term : ℝ := if cert.maxC2 then (cert.M2 : ℝ) / (S : ℝ) else 0
  (cert.K : ℝ) * ((cert.A : ℝ) / (S : ℝ)) +
    (cert.B0 : ℝ) * ((cert.Bp : ℝ) / (S : ℝ)) +
    (2 * (cert.d : ℝ) - 2 - (fVal : ℝ)) * ((cert.Cs : ℝ) / (S : ℝ)) +
    coreRhs + mTerm +
    (cert.a : ℝ) * ((cert.Leaf : ℝ) / (S : ℝ)) +
    (cert.e2 : ℝ) * ((cert.Me2 : ℝ) / (S : ℝ)) +
    c2Term -
    (cert.sMin : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) -
    (cert.lamG : ℝ) / (S : ℝ) +
    ((-2 * (cert.L : ℝ)) / (cert.den : ℝ)) * Real.pi

theorem evalK4BudgetReal_B0_expanded {cert : K4SliceCert}
    (hB0 : cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B) (fVal : Nat) :
    evalK4BudgetReal cert fVal =
      (cert.K : ℝ) * ((cert.A : ℝ) / (S : ℝ)) +
      ((cert.B : ℝ) - (cert.a : ℝ) - (cert.e1 : ℝ) - 2 * (cert.e2 : ℝ)) * ((cert.Bp : ℝ) / (S : ℝ)) +
      (2 * (cert.d : ℝ) - 2 - (fVal : ℝ)) * ((cert.Cs : ℝ) / (S : ℝ)) +
      (if cert.useIntCore then (cert.dCoreByF.getD (fVal - cert.fLo) 0 : ℝ) / (S : ℝ)
       else (if 0 < cert.fHi then (fVal : ℝ) * ((cert.Fd : ℝ) / (S : ℝ)) else 0) +
            (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ))) +
      (if cert.mTau then 0 else (cert.e1 : ℝ) * ((cert.M : ℝ) / (S : ℝ))) +
      (cert.a : ℝ) * ((cert.Leaf : ℝ) / (S : ℝ)) +
      (cert.e2 : ℝ) * ((cert.Me2 : ℝ) / (S : ℝ)) +
      (if cert.maxC2 then (cert.M2 : ℝ) / (S : ℝ) else 0) -
      (cert.sMin : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) -
      (cert.lamG : ℝ) / (S : ℝ) +
      ((-2 * (cert.L : ℝ)) / (cert.den : ℝ)) * Real.pi := by
  unfold evalK4BudgetReal
  rw [cert.B0_cast_real hB0]

theorem evalK4BudgetReal_le_hi {cert : K4SliceCert} (hden : cert.den ≠ 0) (fVal : Nat) :
    evalK4BudgetReal cert fVal ≤ (evalK4BudgetHi cert fVal : ℝ) / (S : ℝ) := by
  have hpi : (-2 * ((cert.L : ℝ) / (cert.den : ℝ))) * Real.pi ≤
      (upperPiRat (-2 * cert.L) cert.den : ℝ) / (S : ℝ) := by
    have h := upperPiRat_ge (num := -2 * cert.L) (den := cert.den) hden
    simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, mul_div_assoc] using h
  unfold evalK4BudgetReal evalK4BudgetHi
  cases cert.useIntCore <;> cases cert.mTau <;> cases cert.maxC2 <;>
    by_cases hf : 0 < cert.fHi <;>
    simp only [hf, ↓reduceIte, Bool.false_eq_true, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero,
      add_div, sub_div, mul_div_assoc, zero_div] <;>
    linarith [hpi]

/-- Real evaluation of one directed K4 transition edge against oracle-backed
face/boundary/pad values plus optional `Psi` chain and factored `C6` values. -/
def evalK4EdgeReal (cert : K4SliceCert) (faceVal bndVal padVal : Nat → ℝ)
    (psiVal : Nat → Nat → Nat → ℝ) (fc6Val : Nat → ℝ) (e : K4TransEdge) : ℝ :=
  let n2Pen : ℝ := if e.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0
  let n3Pen : ℝ := if cert.useN3 && e.pbIn && e.cXb0 then
    ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0
  let ang : ℝ := if e.piAngleNum == 0 then 0 else ((e.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi
  let base := (e.faceIdxs.toList.map faceVal).sum +
              (e.bndIdxs.toList.map bndVal).sum +
              (e.padIdxs.toList.map padVal).sum +
              ang + (e.extraConst : ℝ) / (S : ℝ) + n2Pen + n3Pen
  match e.kind with
  | .a2Psi blkIdx a b => base + psiVal blkIdx a b
  | .a3Ear2 (some fc6Idx) => base + fc6Val fc6Idx
  | _ => base

theorem evalK4EdgeReal_le_weight {cert : K4SliceCert} {faceVal bndVal padVal : Nat → ℝ}
    {psiVal : Nat → Nat → Nat → ℝ} {fc6Val : Nat → ℝ} {e : K4TransEdge} {w : Int}
    (hden : cert.den ≠ 0)
    (horacle : K4OracleValid cert faceVal bndVal padVal)
    (hpsi : ∀ blkIdx a b, blkIdx < cert.psiBlocks.size →
      let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
      a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
      psiVal blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ))
    (hfc6 : ∀ fc6Idx, fc6Idx < cert.fc6Certs.size →
      let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
      fc6Val fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ))
    (heval : evalK4EdgeWeight cert e = some w) :
    evalK4EdgeReal cert faceVal bndVal padVal psiVal fc6Val e ≤ (w : ℝ) / (S : ℝ) := by
  unfold evalK4EdgeWeight at heval
  cases hf : sumBoundIdxs cert.faceBounds e.faceIdxs.toList with
  | none => simp [hf] at heval
  | some fSum =>
    cases hb : sumBoundIdxs cert.bndBounds e.bndIdxs.toList with
    | none => simp [hf, hb] at heval
    | some bSum =>
      cases hp : sumBoundIdxs cert.padBounds e.padIdxs.toList with
      | none => simp [hf, hb, hp] at heval
      | some pSum =>
        simp only [hf, hb, hp] at heval
        have hfLe := sumBoundIdxs_sound horacle.face_le hf
        have hbLe := sumBoundIdxs_sound horacle.bnd_le hb
        have hpLe := sumBoundIdxs_sound horacle.pad_le hp
        have hangLe : (if e.piAngleNum == 0 then 0 else ((e.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) ≤
            ((if e.piAngleNum == 0 then 0 else upperPiRat e.piAngleNum cert.den : Int) : ℝ) / (S : ℝ) := by
          by_cases hz : e.piAngleNum == 0
          · simp [hz]
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            exact upperPiRat_ge hden
        have hn2 : (if e.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0) =
            ((if e.cXb0 then cert.mu2Lo - cert.mu2Hi else 0 : Int) : ℝ) / (S : ℝ) := by
          cases e.cXb0 <;> simp
        have hn3 : (if cert.useN3 && e.pbIn && e.cXb0 then ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0) =
            ((if cert.useN3 && e.pbIn && e.cXb0 then cert.mu3Lo - cert.mu3Hi else 0 : Int) : ℝ) / (S : ℝ) := by
          cases (cert.useN3 && e.pbIn && e.cXb0) <;> simp
        have hbaseLe : (e.faceIdxs.toList.map faceVal).sum +
            (e.bndIdxs.toList.map bndVal).sum +
            (e.padIdxs.toList.map padVal).sum +
            (if e.piAngleNum == 0 then 0 else ((e.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
            (e.extraConst : ℝ) / (S : ℝ) +
            (if e.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0) +
            (if cert.useN3 && e.pbIn && e.cXb0 then ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0) ≤
            ((fSum + bSum + pSum +
              (if e.piAngleNum == 0 then 0 else upperPiRat e.piAngleNum cert.den) +
              e.extraConst +
              (if e.cXb0 then cert.mu2Lo - cert.mu2Hi else 0) +
              (if cert.useN3 && e.pbIn && e.cXb0 then cert.mu3Lo - cert.mu3Hi else 0) : Int) : ℝ) / (S : ℝ) := by
          simp only [Int.cast_add, add_div]
          linarith [hfLe, hbLe, hpLe, hangLe, hn2, hn3]
        unfold evalK4EdgeReal
        cases hk : e.kind with
        | a2Psi blkIdx a b =>
          simp only [hk] at heval ⊢
          by_cases hblk : cert.psiBlocks.size ≤ blkIdx
          · simp [hblk] at heval
          · simp only [hblk, ↓reduceIte] at heval
            set blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
            by_cases hab : blk.nT ≤ a ∨ blk.nT ≤ b
            · have habB : (decide (blk.nT ≤ a) || decide (blk.nT ≤ b)) = true := by
                rcases hab with h1 | h2
                · simp [h1]
                · simp [h2]
              simp [habB] at heval
            · push Not at hab
              have habB : (decide (blk.nT ≤ a) || decide (blk.nT ≤ b)) = false := by
                simp [Nat.not_le.mpr hab.1, Nat.not_le.mpr hab.2]
              simp only [habB, Bool.false_eq_true, ↓reduceIte] at heval
              by_cases hdv : matGet blk.matD a b blk.halfNeg ≤ blk.halfNeg
              · simp [hdv] at heval
              · simp only [hdv, ↓reduceIte, Option.some.injEq] at heval
                subst heval
                have hpsiLe := hpsi blkIdx a b (Nat.lt_of_not_ge hblk) hab.1 hab.2 (lt_of_not_ge hdv)
                simp only [Int.cast_add, add_div]
                linarith [hbaseLe, hpsiLe]
        | a3Ear2 optFc =>
          cases optFc with
          | none =>
            simp only [hk, Option.some.injEq] at heval ⊢
            subst heval
            exact hbaseLe
          | some fc6Idx =>
            simp only [hk] at heval ⊢
            by_cases hfc : cert.fc6Certs.size ≤ fc6Idx
            · simp [hfc] at heval
            · simp only [hfc, ↓reduceIte, Option.some.injEq] at heval
              subst heval
              have hfcLe := hfc6 fc6Idx (Nat.lt_of_not_ge hfc)
              simp only [Int.cast_add, add_div]
              linarith [hbaseLe, hfcLe]
        | a1 | a2Xb0 | a2Xb1 | a3 | a3Ear =>
          simp only [hk, Option.some.injEq] at heval ⊢
          subst heval
          exact hbaseLe

/-- Real evaluation of one `cond_B` constraint. -/
def evalK4CondBReal (cert : K4SliceCert) (faceVal : Nat → ℝ) (r : K4CondB) : ℝ :=
  let base : ℝ := if 0 < cert.fHi then (cert.Fd : ℝ) / (S : ℝ) else (cert.Cs : ℝ) / (S : ℝ)
  faceVal r.faceIdx -
    (base + (cert.Z.getD r.t0 0 : ℝ) / (S : ℝ) +
      (cert.Z.getD r.t1 0 : ℝ) / (S : ℝ) + (cert.Z.getD r.t2 0 : ℝ) / (S : ℝ))

/-- Real evaluation of one `cond_C` constraint. -/
def evalK4CondCReal (cert : K4SliceCert) (r : K4CondC) : ℝ :=
  ((-2 * (cert.pTau.getD r.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
    (r.tVal : ℝ) * ((cert.X.getD r.tauIdx 0 : ℝ) / (S : ℝ)) +
    2 * (r.bVal : ℝ) * ((cert.Y.getD r.tauIdx 0 : ℝ) / (S : ℝ)) +
    (r.rVal : ℝ) * ((cert.Z.getD r.tauIdx 0 : ℝ) / (S : ℝ)) +
    (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi r.tVal r.bVal : ℝ) / (S : ℝ) -
    (cert.Dd : ℝ) / (S : ℝ)

/-- Real evaluation of one integer deep-core row (with optional `mAlpha` index). -/
def evalK4IntCoreRowReal (cert : K4SliceCert) (faceVal : Nat → ℝ)
    (r : K4IntCoreRow) (alphaIdx : Option Nat) : ℝ :=
  let fSum := (r.dddFaces.toList.map faceVal).sum
  let dSum := (r.deepSpecs.toList.map fun ds =>
    ((-2 * (cert.pTau.getD ds.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
      (ds.tVal : ℝ) * ((cert.X.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
      2 * (ds.bVal : ℝ) * ((cert.Y.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
      (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal : ℝ) / (S : ℝ)).sum
  let mAdd : ℝ := match alphaIdx with
    | some ai => if cert.mTau then (cert.mAlphaList.getD ai 0 : ℝ) / (S : ℝ) else 0
    | none => 0
  fSum + dSum + mAdd - (cert.dCoreByF.getD (r.fVal - cert.fLo) 0 : ℝ) / (S : ℝ)

theorem checkK4CondB_sound {cert : K4SliceCert} {faceVal : Nat → ℝ} {r : K4CondB}
    (horacle : ∀ idx < cert.faceBounds.size, faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hchk : checkK4CondB cert r = true) :
    evalK4CondBReal cert faceVal r ≤ 0 := by
  unfold checkK4CondB at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hf := horacle r.faceIdx hchk.1.1.1.1
  have hle : ((cert.faceBounds.getD r.faceIdx 0 -
      ((if 0 < cert.fHi then cert.Fd else cert.Cs) +
        cert.Z.getD r.t0 0 + cert.Z.getD r.t1 0 + cert.Z.getD r.t2 0) : Int) : ℝ) / (S : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) S_pos_real.le
  unfold evalK4CondBReal
  by_cases hfh : 0 < cert.fHi <;> simp only [hfh, ↓reduceIte] at hle ⊢ <;>
    (simp only [Int.cast_sub, Int.cast_add, sub_div, add_div] at hle; linarith)

theorem checkK4CondC_sound {cert : K4SliceCert} {r : K4CondC}
    (hden : cert.den ≠ 0) (hchk : checkK4CondC cert r = true) :
    evalK4CondCReal cert r ≤ 0 := by
  unfold checkK4CondC at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hpi : ((-2 * (cert.pTau.getD r.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi ≤
      (upperPiRat (-2 * cert.pTau.getD r.tauIdx 0) cert.den : ℝ) / (S : ℝ) := by
    simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using
      upperPiRat_ge (num := -2 * cert.pTau.getD r.tauIdx 0) (den := cert.den) hden
  have hle : ((upperPiRat (-2 * cert.pTau.getD r.tauIdx 0) cert.den +
      (r.tVal : Int) * cert.X.getD r.tauIdx 0 +
      2 * (r.bVal : Int) * cert.Y.getD r.tauIdx 0 +
      (r.rVal : Int) * cert.Z.getD r.tauIdx 0 +
      evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi r.tVal r.bVal -
      cert.Dd : Int) : ℝ) / (S : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hchk.2) S_pos_real.le
  unfold evalK4CondCReal
  push_cast at hle
  repeat rw [sub_div] at hle
  repeat rw [add_div] at hle
  repeat rw [mul_div_assoc] at hle
  linarith

theorem evalK4DeepSpecs_sound {cert : K4SliceCert} (hden : cert.den ≠ 0) :
    ∀ {specs : List K4DeepSpec} {acc : Int},
      evalK4DeepSpecs cert specs = some acc →
      (specs.map fun ds =>
        ((-2 * (cert.pTau.getD ds.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
          (ds.tVal : ℝ) * ((cert.X.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          2 * (ds.bVal : ℝ) * ((cert.Y.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal : ℝ) / (S : ℝ)).sum ≤
        (acc : ℝ) / (S : ℝ) := by
  intro specs
  induction specs with
  | nil =>
    intro acc h; simp only [evalK4DeepSpecs, Option.some.injEq] at h; subst h; simp
  | cons ds rest ih =>
    intro acc h
    simp only [evalK4DeepSpecs] at h
    by_cases hbad : cert.pTau.size ≤ ds.tauIdx ∨ cert.X.size ≤ ds.tauIdx ∨ cert.Y.size ≤ ds.tauIdx
    · have hbadB : (decide (cert.pTau.size ≤ ds.tauIdx) ||
          decide (cert.X.size ≤ ds.tauIdx) || decide (cert.Y.size ≤ ds.tauIdx)) = true := by
        rcases hbad with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
      simp [hbadB] at h
    · push Not at hbad
      have hbadB : (decide (cert.pTau.size ≤ ds.tauIdx) ||
          decide (cert.X.size ≤ ds.tauIdx) || decide (cert.Y.size ≤ ds.tauIdx)) = false := by
        simp [Nat.not_le.mpr hbad.1, Nat.not_le.mpr hbad.2.1, Nat.not_le.mpr hbad.2.2]
      simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : evalK4DeepSpecs cert rest with
      | none => simp [hrec] at h
      | some sub =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        have hpi : (-2 * ((cert.pTau.getD ds.tauIdx 0 : ℝ) / (cert.den : ℝ))) * Real.pi ≤
            (upperPiRat (-2 * cert.pTau.getD ds.tauIdx 0) cert.den : ℝ) / (S : ℝ) := by
          simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, mul_div_assoc] using
            upperPiRat_ge (num := -2 * cert.pTau.getD ds.tauIdx 0) (den := cert.den) hden
        have hsub := ih hrec
        simp only [mul_div_assoc] at hsub
        simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, Int.cast_ofNat, add_div, mul_div_assoc]
        linarith

theorem checkK4IntCoreRow_sound {cert : K4SliceCert} {faceVal : Nat → ℝ} {r : K4IntCoreRow}
    {alphaIdx : Option Nat} (hden : cert.den ≠ 0)
    (horacle : ∀ idx < cert.faceBounds.size, faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    (hchk : checkK4IntCoreRow cert r = true)
    (halpha : cert.mTau = true → ∃ ai, alphaIdx = some ai ∧ ai ∈ r.admAlphas.toList) :
    evalK4IntCoreRowReal cert faceVal r alphaIdx ≤ 0 := by
  unfold checkK4IntCoreRow at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨_, hbody⟩
  cases hf : sumBoundIdxs cert.faceBounds r.dddFaces.toList with
  | none => simp [hf] at hbody
  | some fSum =>
    cases hd : evalK4DeepSpecs cert r.deepSpecs.toList with
    | none => simp [hf, hd] at hbody
    | some dSum =>
      simp only [hf, hd] at hbody
      have hfLe := sumBoundIdxs_sound horacle hf
      have hdLe := evalK4DeepSpecs_sound hden hd
      unfold evalK4IntCoreRowReal
      cases hmt : cert.mTau with
      | false =>
        simp only [hmt, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody
        have hle : ((fSum + dSum - cert.dCoreByF.getD (r.fVal - cert.fLo) 0 : Int) : ℝ) / (S : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hbody) S_pos_real.le
        have hm0 : (match alphaIdx with | some _ => (0 : ℝ) | none => 0) = 0 := by
          cases alphaIdx <;> rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hm0, add_zero]
        push_cast at hle; rw [sub_div, add_div] at hle
        linarith
      | true =>
        simp only [hmt, ↓reduceIte] at hbody
        obtain ⟨ai, rfl, haiMem⟩ := halpha hmt
        have haiOk := List.all_eq_true.mp hbody ai haiMem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at haiOk
        have hle : ((fSum + dSum + cert.mAlphaList.getD ai 0 -
            cert.dCoreByF.getD (r.fVal - cert.fLo) 0 : Int) : ℝ) / (S : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast haiOk.2) S_pos_real.le
        simp only [↓reduceIte]
        push_cast at hle; repeat rw [sub_div] at hle; repeat rw [add_div] at hle
        linarith

/-- Core realization witness for a K4 physical configuration:
- When `useIntCore = false`: lists of `condB` and `condC` rows from `cert`.
- When `useIntCore = true`: an `intCoreRows` entry matching `coreTuple` (present
  whenever `coreTuple ∉ cert.exclCoreTuples`) plus an admissible `alphaIdx` when
  `mTau = true`. -/
structure K4CoreWitness (cert : K4SliceCert) (faceVal : Nat → ℝ)
    (fVal : Nat) (coreTuple : Option IntCoreTuple) where
  residual : ℝ
  bound_nonpos :
    (∀ ct, coreTuple = some ct → ct ∉ cert.exclCoreTuples) →
    (if cert.useIntCore then
       cert.intCoreRows.toList.all (checkK4IntCoreRow cert) = true
     else
       cert.condB.toList.all (checkK4CondB cert) = true ∧
       cert.condC.toList.all (checkK4CondC cert) = true) →
    cert.den ≠ 0 →
    (∀ idx < cert.faceBounds.size, faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)) →
    residual ≤ 0

/-- Construct a `K4CoreWitness` from explicit `condB` and `condC` lists
(when `useIntCore = false`, including `d = 1` where `bList = []`). -/
def K4CoreWitness.ofCondBC {cert : K4SliceCert} {faceVal : Nat → ℝ} {fVal : Nat}
    (hNoIC : cert.useIntCore = false)
    (bList : List K4CondB) (hbMem : ∀ r ∈ bList, r ∈ cert.condB.toList)
    (cList : List K4CondC) (hcMem : ∀ r ∈ cList, r ∈ cert.condC.toList) :
    K4CoreWitness cert faceVal fVal none where
  residual :=
    (bList.map (evalK4CondBReal cert faceVal)).sum +
    (cList.map (evalK4CondCReal cert)).sum
  bound_nonpos := by
    intro _ hchk hden horacle
    simp only [hNoIC, Bool.false_eq_true, ↓reduceIte] at hchk
    have hbSum : (bList.map (evalK4CondBReal cert faceVal)).sum ≤ 0 := by
      have haux : ∀ l : List K4CondB, (∀ r ∈ l, evalK4CondBReal cert faceVal r ≤ 0) →
          (l.map (evalK4CondBReal cert faceVal)).sum ≤ 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hl; simp only [List.map_cons, List.sum_cons]
          linarith [hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      exact haux bList (fun r hr => checkK4CondB_sound horacle
        (List.all_eq_true.mp hchk.1 r (hbMem r hr)))
    have hcSum : (cList.map (evalK4CondCReal cert)).sum ≤ 0 := by
      have haux : ∀ l : List K4CondC, (∀ r ∈ l, evalK4CondCReal cert r ≤ 0) →
          (l.map (evalK4CondCReal cert)).sum ≤ 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hl; simp only [List.map_cons, List.sum_cons]
          linarith [hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      exact haux cList (fun r hr => checkK4CondC_sound hden
        (List.all_eq_true.mp hchk.2 r (hcMem r hr)))
    linarith

/-- Construct a `K4CoreWitness` from an explicit `intCoreRows` realization
(when `useIntCore = true`), guaranteed to lie in `cert.intCoreRows` whenever
`ct ∉ cert.exclCoreTuples`. -/
def K4CoreWitness.ofIntCore {cert : K4SliceCert} {faceVal : Nat → ℝ} {fVal : Nat}
    {ct : IntCoreTuple} (hIC : cert.useIntCore = true)
    (row : K4IntCoreRow) (alphaIdx : Option Nat)
    (hRowMem : ct ∉ cert.exclCoreTuples → row ∈ cert.intCoreRows.toList)
    (hAlpha : cert.mTau = true → ∃ ai, alphaIdx = some ai ∧ ai ∈ row.admAlphas.toList) :
    K4CoreWitness cert faceVal fVal (some ct) where
  residual := evalK4IntCoreRowReal cert faceVal row alphaIdx
  bound_nonpos := by
    intro hNotExcl hchk hden horacle
    simp only [hIC, ↓reduceIte] at hchk
    have hmem := hRowMem (hNotExcl ct rfl)
    exact checkK4IntCoreRow_sound hden horacle
      (List.all_eq_true.mp hchk row hmem) hAlpha

/-- An oracle-backed physical realization against a `K4SliceCert`:
- `faceVal, bndVal, padVal` upper-bounded by certified oracles (`oracle: K4OracleValid`),
- `psiVal, fc6Val` upper-bounded by the verified `psiBlocks` and `fc6Certs`
  (backed by `k4_psi_block_path_le` and `k4_factored_c6_path_le`),
- `fVal ∈ [cert.fLo, cert.fHi]` and core witness `core`,
- a closed directed cycle `cycleEdges` inside `cert.edges` starting and ending at
  `startState`,
- exact physical telescoping lower bound
  `-(evalK4BudgetReal cert fVal) ≤ core.residual + ∑ e ∈ cycleEdges, evalK4EdgeReal ... e`
  (with `cert.no00 = true` explicitly gated by `hNo00: Prop` inside the caller's
  cycle construction). -/
structure K4Realization (cert : K4SliceCert) where
  faceVal : Nat → ℝ
  bndVal : Nat → ℝ
  padVal : Nat → ℝ
  psiVal : Nat → Nat → Nat → ℝ
  fc6Val : Nat → ℝ
  oracle : K4OracleValid cert faceVal bndVal padVal
  psi_le : ∀ blkIdx a b, blkIdx < cert.psiBlocks.size →
    let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
    psiVal blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ)
  fc6_le : ∀ fc6Idx, fc6Idx < cert.fc6Certs.size →
    let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
    fc6Val fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ)
  fVal : Nat
  hfLo : cert.fLo ≤ fVal
  hfHi : fVal ≤ cert.fHi
  coreTuple : Option IntCoreTuple
  core : K4CoreWitness cert faceVal fVal coreTuple
  startState : Nat
  cycleEdges : List K4TransEdge
  cycle_mem : ∀ e ∈ cycleEdges, e ∈ cert.edges.toList
  cycle_closed :
    cycleEdges.foldl (fun cur e => if cur == some e.src then some e.dst else none)
      (some startState) = some startState
  telescoping :
    -(evalK4BudgetReal cert fVal) ≤
      core.residual +
      (cycleEdges.map (evalK4EdgeReal cert faceVal bndVal padVal psiVal fc6Val)).sum

/-- **Master K4 Slice Exclusion Theorem (`kind ∈ {101, 102, 103}`)**:
if `checkK4Slice cert = true`, then no oracle-backed `K4Realization cert` whose
integer core tuple lies outside `cert.exclCoreTuples` can exist. -/
theorem k4_slice_excluded {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (real : K4Realization cert)
    (hNotExcl : ∀ ct, real.coreTuple = some ct → ct ∉ cert.exclCoreTuples) : False := by
  have hdenPos : 0 < cert.den := (checkK4Slice_header_invariants hchk).1
  unfold checkK4Slice at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨_hHead, hCoreChk⟩, hEdgesAll⟩, hBudgetAll⟩ := hchk
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  -- 1. Core residual ≤ 0
  have hCoreNonpos : real.core.residual ≤ 0 := by
    apply real.core.bound_nonpos hNotExcl _ hdenNe real.oracle.face_le
    cases hic : cert.useIntCore
    · simp only [hic, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCoreChk ⊢
      exact hCoreChk
    · simp only [hic, ↓reduceIte] at hCoreChk ⊢
      exact hCoreChk
  -- 2. Cycle edge sum ≤ 0 via `k4_cycle_telescoping` on serialized `Pi`
  have hEdgeRealLe : ∀ e ∈ real.cycleEdges,
      ∃ w : Int,
        evalK4EdgeReal cert real.faceVal real.bndVal real.padVal real.psiVal real.fc6Val e ≤
          (w : ℝ) / (S : ℝ) ∧
        w ≤ cert.piPotentials.getD e.dst 0 - cert.piPotentials.getD e.src 0 := by
    intro e he
    have heOk : checkK4Edge cert e = true :=
      List.all_eq_true.mp hEdgesAll e (real.cycle_mem e he)
    unfold checkK4Edge at heOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heOk
    cases hew : evalK4EdgeWeight cert e with
    | none => simp [hew] at heOk
    | some w =>
      simp only [hew, decide_eq_true_eq] at heOk
      exact ⟨w, evalK4EdgeReal_le_weight hdenNe real.oracle real.psi_le real.fc6_le hew, heOk.2⟩
  -- Build the integer weighted edge list for `k4_cycle_telescoping`
  let wOf (e : K4TransEdge) : Int := (evalK4EdgeWeight cert e).getD 0
  let triList : List (Nat × Nat × Int) :=
    real.cycleEdges.map fun e => (e.src, e.dst, wOf e)
  have htriLe : ∀ t ∈ triList, t.2.2 ≤
      cert.piPotentials.getD t.2.1 0 - cert.piPotentials.getD t.1 0 := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have heOk := List.all_eq_true.mp hEdgesAll e (real.cycle_mem e he)
    unfold checkK4Edge at heOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heOk
    cases hew : evalK4EdgeWeight cert e with
    | none => simp [hew] at heOk
    | some w =>
      simp only [hew, decide_eq_true_eq] at heOk
      simpa [wOf, hew] using heOk.2
  have htriWalk :
      triList.foldl (fun cur x => if cur == some x.1 then some x.2.1 else none)
        (some real.startState) = some real.startState := by
    have hfoldMap : ∀ (l : List K4TransEdge) (init : Option Nat),
        (l.map fun e => (e.src, e.dst, wOf e)).foldl
          (fun cur x => if cur == some x.1 then some x.2.1 else none) init =
        l.foldl (fun cur e => if cur == some e.src then some e.dst else none) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e rest ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
    rw [hfoldMap]
    exact real.cycle_closed
  have hIntSumLe : (triList.map (fun x => x.2.2)).sum ≤ 0 :=
    k4_cycle_telescoping (fun v => cert.piPotentials.getD v 0) triList real.startState htriLe htriWalk
  have hRealSumLe :
      (real.cycleEdges.map (evalK4EdgeReal cert real.faceVal real.bndVal real.padVal
        real.psiVal real.fc6Val)).sum ≤
      (((triList.map (fun x => x.2.2)).sum : Int) : ℝ) / (S : ℝ) := by
    have haux : ∀ l : List K4TransEdge,
        (∀ e ∈ l, e ∈ cert.edges.toList) →
        (l.map (evalK4EdgeReal cert real.faceVal real.bndVal real.padVal
          real.psiVal real.fc6Val)).sum ≤
        (((l.map fun e => wOf e).sum : Int) : ℝ) / (S : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e rest ih =>
        intro hl
        have heOk := List.all_eq_true.mp hEdgesAll e (hl e List.mem_cons_self)
        unfold checkK4Edge at heOk
        simp only [Bool.and_eq_true] at heOk
        cases hew : evalK4EdgeWeight cert e with
        | none => simp [hew] at heOk
        | some w =>
          have h1 := evalK4EdgeReal_le_weight hdenNe real.oracle real.psi_le real.fc6_le hew
          have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, wOf, hew, Option.getD_some]
          linarith
    have hmapEq : triList.map (fun x => x.2.2) = real.cycleEdges.map (fun e => wOf e) := by
      simp [triList, List.map_map, Function.comp_def]
    rw [hmapEq]
    exact haux real.cycleEdges real.cycle_mem
  have hCycleNonpos :
      (real.cycleEdges.map (evalK4EdgeReal cert real.faceVal real.bndVal real.padVal
        real.psiVal real.fc6Val)).sum ≤ 0 :=
    hRealSumLe.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hIntSumLe) S_pos_real.le)
  -- 3. Strict negativity of `evalK4BudgetReal cert real.fVal`
  have hdfLt : real.fVal - cert.fLo < cert.fHi - cert.fLo + 1 := by
    have := real.hfLo; have := real.hfHi; omega
  have hBudHiNeg : evalK4BudgetHi cert real.fVal < 0 := by
    have hb := List.all_eq_true.mp hBudgetAll (real.fVal - cert.fLo) (List.mem_range.mpr hdfLt)
    have hadd : cert.fLo + (real.fVal - cert.fLo) = real.fVal := Nat.add_sub_of_le real.hfLo
    rw [hadd] at hb
    exact of_decide_eq_true hb
  have hBudRealNeg : evalK4BudgetReal cert real.fVal < 0 :=
    lt_of_le_of_lt (evalK4BudgetReal_le_hi hdenNe real.fVal)
      (div_neg_of_neg_of_pos (by exact_mod_cast hBudHiNeg) S_pos_real)
  linarith [real.telescoping, hCoreNonpos, hCycleNonpos, hBudRealNeg]

/-- **Exact Complement-Set Union Accounting Theorem (`peeled ∪ excl == parent`)**:
if `checkCoreUnion parent peeled excl = true`, every tuple `ct ∈ parent` is
excluded once both `peeled` and `excl` are excluded. -/
theorem k4_union_excluded {parent peeled excl : List IntCoreTuple}
    (hUnion : checkCoreUnion parent peeled excl = true)
    {ct : IntCoreTuple} (hInParent : ct ∈ parent)
    (hPeeled : ct ∈ peeled → False)
    (hExcl : ct ∈ excl → False) : False := by
  have hMem := List.all_eq_true.mp hUnion ct hInParent
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hMem
  rcases hMem with hp | he
  · exact hPeeled hp
  · exact hExcl he

/-- Direct `kind = 102` complement-set discharge: combines a `checkK4Slice`
certificate excluding `parent \ cert.exclCoreTuples` with individual exclusions
on every `ct ∈ cert.exclCoreTuples`. -/
theorem k4_complement_slice_excluded {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (real : K4Realization cert)
    {ct : IntCoreTuple} (hCore : real.coreTuple = some ct)
    (hExcl : ct ∈ cert.exclCoreTuples → False) : False := by
  by_cases hmem : ct ∈ cert.exclCoreTuples
  · exact hExcl hmem
  · exact k4_slice_excluded hchk real (fun ct' h' => by
      have heq : ct' = ct := Option.some.inj (h'.symm.trans hCore)
      subst heq; exact hmem)

end

/-! ### Section 6: Pure-Kernel Self-Check (`decide +kernel`) -/

/-- Minimal valid `d = 2` flow-duality slice certificate with serialized `(Pi, Psi)`
potentials verifying that `checkK4Slice` reduces purely inside the Lean kernel. -/
def sampleK4PsiBlock : K4PsiBlock where
  nT := 2
  halfNeg := -(100 * S)
  firstEdges := #[(0, 0, 0)]
  midEdges := #[(0, 1, -(S / 4))]
  lastEdges := #[(1, 1, 0)]
  matM := #[#[0, -(S / 4)], #[-(100 * S), 0]]
  matFM := #[#[0, -(S / 4)], #[-(100 * S), 0]]
  matD := #[#[0, -(S / 4)], #[-(100 * S), 0]]

def sampleK4Cert : K4SliceCert where
  kind := .v4f
  nTarget := 30
  B := 17
  BFull := 17
  K := 11
  d := 2
  e1 := 0
  a := 0
  e2 := 0
  sMin := 0
  exactS := false
  allowS1 := false
  maxC2 := false
  fLo := 0
  fHi := 0
  useN3 := false
  useIntCore := false
  kOff := 0
  intCoreLe := false
  no00 := false
  mTau := false
  gThrPrice := 0
  mOrig := 0
  exclCoreTuples := []
  den := 100
  L := 100
  pTau := #[0]
  A := S / 16
  Bp := S / 32
  Cs := S / 16
  Fd := 0
  Dd := S / 8
  dCoreByF := #[]
  M := 0
  mAlphaList := #[]
  Leaf := 0
  Me2 := 0
  M2 := 0
  lamEar := 0
  lamG := 0
  mu2Lo := 0
  mu2Hi := 0
  mu3Lo := 0
  mu3Hi := 0
  X := #[0]
  Y := #[0]
  Z := #[0]
  faceBounds := #[-(S / 4)]
  bndBounds := #[-(S / 4)]
  padBounds := #[]
  condB := #[⟨0, 0, 0, 0⟩]
  condC := #[⟨0, 4, 1, 0⟩]
  intCoreRows := #[]
  psiBlocks := #[sampleK4PsiBlock]
  fc6Certs := #[]
  piPotentials := #[0, -(S / 4)]
  edges := #[
    { src := 0, dst := 1, kind := .a2Psi 0 0 1,
      faceIdxs := #[], bndIdxs := #[], padIdxs := #[],
      piAngleNum := 0, extraConst := 0, cXb0 := false, pbIn := false },
    { src := 1, dst := 0, kind := .a1,
      faceIdxs := #[0], bndIdxs := #[0], padIdxs := #[],
      piAngleNum := 0, extraConst := -(S / 16), cXb0 := false, pbIn := false }
  ]

theorem sampleK4Slice_certified : checkK4Slice sampleK4Cert = true := by
  decide +kernel

/-- Valid `d = 2` excised flow-duality slice certificate with `a = 1, e1 = 1, e2 = 1`
(`B = 17`, `B0 = B - a - e1 - 2 * e2 = 13 ≠ B`) calibrated so that the active-boundary
budget `U_hi(0)` using `B0` is strictly negative while raw `B * Bp` would be positive. -/
def sampleK4ExcisedCert : K4SliceCert :=
  { sampleK4Cert with
    K := 10
    e1 := 1
    a := 1
    e2 := 1
    Bp := S / 4
    M := S / 2
    Leaf := S / 2
    Me2 := S / 2 }

theorem sampleK4ExcisedCert_B0 : sampleK4ExcisedCert.B0 = 13 := by
  decide +kernel

theorem sampleK4ExcisedSlice_certified : checkK4Slice sampleK4ExcisedCert = true := by
  decide +kernel

theorem sampleK4Excised_rawB_would_fail :
    0 ≤ evalK4BudgetHi sampleK4ExcisedCert 0 +
      ((sampleK4ExcisedCert.B : Int) - (sampleK4ExcisedCert.B0 : Int)) *
        sampleK4ExcisedCert.Bp := by
  decide +kernel

end DiskCovering.N30.Lower.Energy.FlowDuality
