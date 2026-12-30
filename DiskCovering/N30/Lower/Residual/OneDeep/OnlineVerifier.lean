module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
Online-`VoronoiK2` verifier and complete soundness bridge for all `40` clean
single-deep (`d = 1`) schema-`3011` rows, eliminating the precomputed
`faceBounds` / `bndBounds` (`hLeafWire`) trust gap completely:

1. **Compact Typed `D1OnlineRow` Stream Decoder**:
   Decodes `CompactStream.Payload` carrying only exact integer `D1DualParams`
   (`roleCuts`, `pO/ph1/ph2`, `pS`, `lOO/mOO`, `lOS/mOS`, `lZR/mZR`, `lSS/mSS`,
   `piState`, `piS`, `piTi`, `piTo`) and sparse non-negative radial/chord
   Lagrange multipliers — with zero precomputed `faceBounds` or `bndBounds`.
2. **Canonical Legal-Step Enumeration & Online `VoronoiK2` Bound Certification**:
   Enumerates all canonical legal `D1SpecStep`s, deduplicates their exact
   `D1FaceKey` and `D1BndKey` sets, evaluates EVERY shifted `FaceSpec` and
   `BoundarySpec` online via `NativeKernel.VoronoiK2.evalFaceUpperOnline` and
   `evalBoundaryUpperOnline`, applies certified outward `FixedIv` Lagrange
   shifts, verifies every ring transition inequality (`OneDeepRing.checkD1Transition`),
   strict negativity of the global objective (`evalD1ObjectiveIv`), and exact
   `40`-row coverage against `OneDeepPocketDecomposition.d1Clean40RowClasses`.
3. **End-to-End Soundness (`d1_clean_online_k2_closed`)**:
   Proves unconditionally that from `(D, hT, hR: RegimeD1Clean D)`,
   `hc2: doublePocketCount D ≤ 1`, `hK4Side`, `VoronoiK2OnlineUbSound`, and
   `checkD1Online40RowsPayload payload = true`, `False` follows directly —
   constructing `K2OracleCertified cert` and `checkD1RingLeaf q30Num q30Den cert = true`
   on the fly with zero `hLeafWire` hypothesis.
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier

open DiskCovering.Exact.Certificate
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface (Q0 ResidualTarget)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree doublePocketCount RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (AtScaleU30)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter (K2FaceCert K2BoundaryCert)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
  (RadialSlab GTMode C2Mode R0Mode C2Side D1Transition D1RingLeafCert
   checkRoleCuts checkD1Transition evalD1ObjectiveIv checkD1RingLeaf
   evalScaledFracs evalScaledPiFracs d1_ring_leaf_sound)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization
  (q30Num q30Den q30_div_eq_Q0 q4Rat s0Rat cutToRat roleLoCut roleHiCut
   D1BaseOwnerRole D1OwnerRole D1ShellKind D1ShellLabel D1SSEdgeKind
   D1FaceKey D1BndKey ownerHalfEdgeCut faceEdgeLowerCut faceE0CapSq faceIsEqm
   D1DualParams D1FanChoice D1SpecStep MatchesTransition
   fanChoiceFaceKeys fanChoiceBndKeys fanChoiceEdgeCount fanChoicePiTerms
   interiorBaseRole ValidRoleBin LegalFanChoice)
open DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
  (D1RowClass d1Clean40RowClasses matchesD1Row_of_class
   ShiftedFaceK2Cert ShiftedBndK2Cert K2OracleCertified)
open DiskCovering.N30.Lower.Residual.OneDeep.ExclusionBridge
  (d1Clean_pocketDecomposition d1Clean_regime_partition_sharp
   d1RingRealization_of_k2Oracle_anySlab)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (noP3_pureShell_of_cover ob2_one_deep_b15_b16_excluded_of_cover)
open DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
  (VoronoiK2OnlineUbSound toNKFaceSpec toNKBoundarySpec)

/-! ## Section 1: Enum Codecs, `D1OnlineRow`, and `CompactStream` Decoder -/

/-- Canonical index `0..8` for `D1BaseOwnerRole`. -/
def baseRoleCode : D1BaseOwnerRole → Nat
  | .r1R  => 0
  | .r1T1 => 1
  | .r1A  => 2
  | .r1B  => 3
  | .r2c0 => 4
  | .r2   => 5
  | .r2AB => 6
  | .r3R  => 7
  | .r3B  => 8

/-- Decode `0..8` to `D1BaseOwnerRole`. -/
def baseRoleOfCode : Nat → Option D1BaseOwnerRole
  | 0 => some .r1R
  | 1 => some .r1T1
  | 2 => some .r1A
  | 3 => some .r1B
  | 4 => some .r2c0
  | 5 => some .r2
  | 6 => some .r2AB
  | 7 => some .r3R
  | 8 => some .r3B
  | _ => none

/-- All nine `D1BaseOwnerRole` values in canonical order. -/
def allBaseRoles : List D1BaseOwnerRole :=
  [.r1R, .r1T1, .r1A, .r1B, .r2c0, .r2, .r2AB, .r3R, .r3B]

/-- Canonical index `0..3` for `D1ShellKind`. -/
def shellKindCode : D1ShellKind → Nat
  | .R  => 0
  | .T1 => 1
  | .A  => 2
  | .B  => 3

/-- Decode `0..3` to `D1ShellKind`. -/
def shellKindOfCode : Nat → Option D1ShellKind
  | 0 => some .R
  | 1 => some .T1
  | 2 => some .A
  | 3 => some .B
  | _ => none

/-- Canonical index `0..15` for `D1ShellLabel` (`g ≤ 3`). -/
def shellLabelCode (sl : D1ShellLabel) : Nat :=
  shellKindCode sl.1 * 4 + sl.2

/-- Decode `0..15` to `D1ShellLabel`. -/
def shellLabelOfCode (c : Nat) : Option D1ShellLabel :=
  if c < 16 then
    match shellKindOfCode (c / 4) with
    | some sk => some (sk, c % 4)
    | none => none
  else none

/-- Canonical index `0..7` for `D1SSEdgeKind`. -/
def ssEdgeCode : D1SSEdgeKind → Nat
  | .c0  => 0
  | .c1  => 1
  | .c2  => 2
  | .e1  => 3
  | .RA  => 4
  | .RB  => 5
  | .RBo => 6
  | .AB  => 7

/-- Decode `0..7` to `D1SSEdgeKind`. -/
def ssEdgeOfCode : Nat → Option D1SSEdgeKind
  | 0 => some .c0
  | 1 => some .c1
  | 2 => some .c2
  | 3 => some .e1
  | 4 => some .RA
  | 5 => some .RB
  | 6 => some .RBo
  | 7 => some .AB
  | _ => none

def gTModeOfCode : Nat → Option GTMode
  | 0 => some .all
  | 1 => some .tle2
  | 2 => some .tge3
  | _ => none

def c2ModeOfCode : Nat → Option C2Mode
  | 0 => some .all
  | 1 => some .m00
  | 2 => some .m0p
  | 3 => some .mp0
  | 4 => some .mpp
  | _ => none

def r0ModeOfCode : Nat → Option R0Mode
  | 0 => some .all
  | 1 => some .eq2
  | 2 => some .ge3
  | _ => none

def c2SideOfCode : Nat → Option C2Side
  | 0 => some .all
  | 1 => some .side2L
  | 2 => some .side2R
  | _ => none

/-- Sparse non-negative face Lagrange multipliers `(lm1, nu1, lm2, nu2, kp)` over `row.den`. -/
structure D1FaceLag where
  lm1 : Int := 0
  nu1 : Int := 0
  lm2 : Int := 0
  nu2 : Int := 0
  kp  : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- Sparse non-negative boundary Lagrange multipliers `(gil, gih, gjl, gjh)` over `row.den`. -/
structure D1BndLag where
  gil : Int := 0
  gih : Int := 0
  gjl : Int := 0
  gjh : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- Decoded online `d = 1` ring row containing exact `D1DualParams` and sparse
Lagrange multipliers (zero precomputed `faceBounds` / `bndBounds`). -/
structure D1OnlineRow where
  B : Nat
  k : Nat
  h : Nat
  hasZeroFan : Bool
  gTMode : GTMode
  c2Mode : C2Mode
  r0Mode : R0Mode
  c2Side : C2Side
  den : Int
  denPi : Int
  tolDiv : Int
  /-- Size-9 array indexed by `baseRoleCode`. -/
  rawCuts : Array (List (Int × Int))
  /-- Size-10 prefix sums of bin counts `(rawCuts[rb].length + 1)`. -/
  ownerOffsets : Array Nat
  numOwners : Nat
  /-- Flat owner-role lookup table of size `numOwners`. -/
  ownerByIdx : Array D1OwnerRole
  L : Int
  pZ : Int
  mu1 : Int
  mu2 : Int
  mu0 : Int
  muM : Int
  muT3 : Int
  muR0 : Int
  hCyc : Int
  muB : Int
  lZR : Int
  mZR : Int
  /-- Size-8 arrays indexed by `ssEdgeCode`. -/
  lSS : Array Int
  mSS : Array Int
  /-- Size-16 array indexed by `shellLabelCode`. -/
  pS : Array Int
  /-- Size-`numOwners` arrays indexed by flat owner index. -/
  pO : Array Int
  ph1 : Array Int
  ph2 : Array Int
  /-- Size-`numOwners * 16` arrays indexed by `oid * 16 + slCode`. -/
  lOS : Array Int
  mOS : Array Int
  /-- Size-`numOwners * numOwners` arrays indexed by `oL * numOwners + oR`. -/
  lOO : Array Int
  mOO : Array Int
  /-- Size-`numOwners * 3` array indexed by `oid * 3 + g`. -/
  piState : Array Int
  /-- Size-`numOwners * 4` array indexed by `oid * 4 + skCode`. -/
  piS : Array Int
  /-- Size-`numOwners` arrays. -/
  piTi : Array Int
  piTo : Array Int
  /-- Size-`numOwners * numOwners` array of boundary Lagrange multipliers. -/
  bndLags : Array D1BndLag
  /-- Sparse list of face Lagrange multipliers keyed by `D1FaceKey`. -/
  faceLags : List (D1FaceKey × D1FaceLag)

/-- Parameter class header extracted from a decoded `D1OnlineRow`. -/
def D1OnlineRow.rowClass (r : D1OnlineRow) : D1RowClass :=
  ⟨r.B, r.k, r.h, r.hasZeroFan, r.gTMode, r.c2Mode, r.r0Mode, r.c2Side⟩

/-- Pure cursor over `Array Int` for deterministic stream decoding. -/
structure Cursor where
  arr : Array Int
  pos : Nat

@[inline] def Cursor.readInt (c : Cursor) : Option (Int × Cursor) :=
  if h : c.pos < c.arr.size then
    some (c.arr[c.pos], ⟨c.arr, c.pos + 1⟩)
  else none

@[inline] def Cursor.readNat (c : Cursor) : Option (Nat × Cursor) :=
  match c.readInt with
  | some (z, c') => if 0 ≤ z then some (z.toNat, c') else none
  | none => none

@[inline] def Cursor.readBool (c : Cursor) : Option (Bool × Cursor) :=
  match c.readNat with
  | some (0, c') => some (false, c')
  | some (1, c') => some (true, c')
  | _ => none

def readPairsList : Nat → Cursor → Option (List (Int × Int) × Cursor)
  | 0, c => some ([], c)
  | n + 1, c => do
    let (a, c) ← c.readInt
    let (b, c) ← c.readInt
    let (rest, c) ← readPairsList n c
    some ((a, b) :: rest, c)

def readCutsTable : Nat → Array (List (Int × Int)) → Cursor → Option (Array (List (Int × Int)) × Cursor)
  | 0, tbl, c => some (tbl, c)
  | n + 1, tbl, c => do
    let (rb, c) ← c.readNat
    if rb < 9 then
      let (m, c) ← c.readNat
      let (cs, c) ← readPairsList m c
      readCutsTable n (tbl.set! rb cs) c
    else none

def buildOwnerTables (rawCuts : Array (List (Int × Int))) :
    Array Nat × Nat × Array D1OwnerRole :=
  let rec go (idx cur : Nat) (offs : Array Nat) (owners : Array D1OwnerRole) :
      Array Nat × Nat × Array D1OwnerRole :=
    if idx < 9 then
      let offs' := offs.push cur
      let cs := rawCuts.getD idx []
      let nBins := cs.length + 1
      let rb := (baseRoleOfCode idx).getD .r1R
      let owners' := (List.range nBins).foldl (fun acc b => acc.push (rb, b)) owners
      go (idx + 1) (cur + nBins) offs' owners'
    else
      (offs.push cur, cur, owners)
  termination_by 9 - idx
  go 0 0 #[] #[]

def readSSEdges : Nat → Array Int → Array Int → Cursor → Option (Array Int × Array Int × Cursor)
  | 0, lArr, mArr, c => some (lArr, mArr, c)
  | n + 1, lArr, mArr, c => do
    let (lv, c) ← c.readInt
    let (mv, c) ← c.readInt
    readSSEdges n (lArr.push lv) (mArr.push mv) c

def readIntVec : Nat → Array Int → Cursor → Option (Array Int × Cursor)
  | 0, acc, c => some (acc, c)
  | n + 1, acc, c => do
    let (v, c) ← c.readInt
    readIntVec n (acc.push v) c

def readOwnerTriples : Nat → Array Int → Array Int → Array Int → Cursor →
    Option (Array Int × Array Int × Array Int × Cursor)
  | 0, pO, ph1, ph2, c => some (pO, ph1, ph2, c)
  | n + 1, pO, ph1, ph2, c => do
    let (a, c) ← c.readInt
    let (b, c) ← c.readInt
    let (d, c) ← c.readInt
    readOwnerTriples n (pO.push a) (ph1.push b) (ph2.push d) c

def readSparseLOS (numOwners : Nat) : Nat → Array Int → Array Int → Cursor →
    Option (Array Int × Array Int × Cursor)
  | 0, lArr, mArr, c => some (lArr, mArr, c)
  | n + 1, lArr, mArr, c => do
    let (oid, c) ← c.readNat
    let (slc, c) ← c.readNat
    let (lv, c) ← c.readInt
    let (mv, c) ← c.readInt
    if oid < numOwners && slc < 16 then
      let idx := oid * 16 + slc
      readSparseLOS numOwners n (lArr.set! idx lv) (mArr.set! idx mv) c
    else none

def readSparseLOO (numOwners : Nat) : Nat → Array Int → Array Int → Cursor →
    Option (Array Int × Array Int × Cursor)
  | 0, lArr, mArr, c => some (lArr, mArr, c)
  | n + 1, lArr, mArr, c => do
    let (oL, c) ← c.readNat
    let (oR, c) ← c.readNat
    let (lv, c) ← c.readInt
    let (mv, c) ← c.readInt
    if oL < numOwners && oR < numOwners then
      let idx := oL * numOwners + oR
      readSparseLOO numOwners n (lArr.set! idx lv) (mArr.set! idx mv) c
    else none

def readSparsePi2 (numOwners stride : Nat) : Nat → Array Int → Cursor →
    Option (Array Int × Cursor)
  | 0, arr, c => some (arr, c)
  | n + 1, arr, c => do
    let (oid, c) ← c.readNat
    let (k, c) ← c.readNat
    let (v, c) ← c.readInt
    if oid < numOwners && k < stride then
      readSparsePi2 numOwners stride n (arr.set! (oid * stride + k) v) c
    else none

def readSparsePi1 (numOwners : Nat) : Nat → Array Int → Cursor →
    Option (Array Int × Cursor)
  | 0, arr, c => some (arr, c)
  | n + 1, arr, c => do
    let (oid, c) ← c.readNat
    let (v, c) ← c.readInt
    if oid < numOwners then
      readSparsePi1 numOwners n (arr.set! oid v) c
    else none

def readSparseBndLags (numOwners : Nat) : Nat → Array D1BndLag → Cursor →
    Option (Array D1BndLag × Cursor)
  | 0, arr, c => some (arr, c)
  | n + 1, arr, c => do
    let (oL, c) ← c.readNat
    let (oR, c) ← c.readNat
    let (gil, c) ← c.readNat
    let (gih, c) ← c.readNat
    let (gjl, c) ← c.readNat
    let (gjh, c) ← c.readNat
    if oL < numOwners && oR < numOwners then
      let idx := oL * numOwners + oR
      readSparseBndLags numOwners n (arr.set! idx ⟨gil, gih, gjl, gjh⟩) c
    else none

def readSparseFaceLags (owners : Array D1OwnerRole) : Nat → List (D1FaceKey × D1FaceLag) → Cursor →
    Option (List (D1FaceKey × D1FaceLag) × Cursor)
  | 0, acc, c => some (acc.reverse, c)
  | n + 1, acc, c => do
    let (tag, c) ← c.readNat
    let (fk, c) ←
      match tag with
      | 0 => do
        let (ekC, c) ← c.readNat
        let (gL, c) ← c.readNat
        let (gR, c) ← c.readNat
        let ek ← ssEdgeOfCode ekC
        some (D1FaceKey.zss ek gL gR, c)
      | 1 => do
        let (oid, c) ← c.readNat
        let (ekC, c) ← c.readNat
        let (eqmB, c) ← c.readBool
        let (slLC, c) ← c.readNat
        let (slRC, c) ← c.readNat
        if oid < owners.size then
          let ek ← ssEdgeOfCode ekC
          let sL ← shellLabelOfCode slLC
          let sR ← shellLabelOfCode slRC
          some (D1FaceKey.sso (owners.getD oid (.r1R, 0)) ek eqmB sL sR, c)
        else none
      | 2 => do
        let (oLId, c) ← c.readNat
        let (oRId, c) ← c.readNat
        let (slC, c) ← c.readNat
        if oLId < owners.size && oRId < owners.size then
          let sl ← shellLabelOfCode slC
          some (D1FaceKey.soo (owners.getD oLId (.r1R, 0)) (owners.getD oRId (.r1R, 0)) sl, c)
        else none
      | _ => none
    let (lm1, c) ← c.readNat
    let (nu1, c) ← c.readNat
    let (lm2, c) ← c.readNat
    let (nu2, c) ← c.readNat
    let (kp, c) ← c.readNat
    readSparseFaceLags owners n ((fk, ⟨lm1, nu1, lm2, nu2, kp⟩) :: acc) c

/-- Decode one `D1OnlineRow` from `Cursor`. -/
def decodeD1OnlineRow (c : Cursor) : Option (D1OnlineRow × Cursor) := do
  let (B, c) ← c.readNat
  let (k, c) ← c.readNat
  let (h, c) ← c.readNat
  let (hasZeroFan, c) ← c.readBool
  let (gTC, c) ← c.readNat
  let (c2C, c) ← c.readNat
  let (r0C, c) ← c.readNat
  let (sdC, c) ← c.readNat
  let gTMode ← gTModeOfCode gTC
  let c2Mode ← c2ModeOfCode c2C
  let r0Mode ← r0ModeOfCode r0C
  let c2Side ← c2SideOfCode sdC
  let (den, c) ← c.readInt
  let (denPi, c) ← c.readInt
  let (tolDiv, c) ← c.readInt
  let (nCutRoles, c) ← c.readNat
  let (rawCuts, c) ← readCutsTable nCutRoles (Array.replicate 9 []) c
  let (ownerOffsets, numOwners, ownerByIdx) := buildOwnerTables rawCuts
  let (L, c) ← c.readInt
  let (pZ, c) ← c.readInt
  let (mu1, c) ← c.readInt
  let (mu2, c) ← c.readInt
  let (mu0, c) ← c.readInt
  let (muM, c) ← c.readInt
  let (muT3, c) ← c.readInt
  let (muR0, c) ← c.readInt
  let (hCyc, c) ← c.readInt
  let (muB, c) ← c.readInt
  let (lZR, c) ← c.readInt
  let (mZR, c) ← c.readInt
  let (lSS, mSS, c) ← readSSEdges 8 #[] #[] c
  let (pS, c) ← readIntVec 16 #[] c
  let (pO, ph1, ph2, c) ← readOwnerTriples numOwners #[] #[] #[] c
  let (nLOS, c) ← c.readNat
  let (lOS, mOS, c) ← readSparseLOS numOwners nLOS
    (Array.replicate (numOwners * 16) 0) (Array.replicate (numOwners * 16) 0) c
  let (nLOO, c) ← c.readNat
  let (lOO, mOO, c) ← readSparseLOO numOwners nLOO
    (Array.replicate (numOwners * numOwners) 0) (Array.replicate (numOwners * numOwners) 0) c
  let (nPiSt, c) ← c.readNat
  let (piState, c) ← readSparsePi2 numOwners 3 nPiSt (Array.replicate (numOwners * 3) 0) c
  let (nPiS, c) ← c.readNat
  let (piS, c) ← readSparsePi2 numOwners 4 nPiS (Array.replicate (numOwners * 4) 0) c
  let (nPiTi, c) ← c.readNat
  let (piTi, c) ← readSparsePi1 numOwners nPiTi (Array.replicate numOwners 0) c
  let (nPiTo, c) ← c.readNat
  let (piTo, c) ← readSparsePi1 numOwners nPiTo (Array.replicate numOwners 0) c
  let (nBLag, c) ← c.readNat
  let (bndLags, c) ← readSparseBndLags numOwners nBLag
    (Array.replicate (numOwners * numOwners) default) c
  let (nFLag, c) ← c.readNat
  let (faceLags, c) ← readSparseFaceLags ownerByIdx nFLag [] c
  some (
    { B := B, k := k, h := h, hasZeroFan := hasZeroFan
      gTMode := gTMode, c2Mode := c2Mode, r0Mode := r0Mode, c2Side := c2Side
      den := den, denPi := denPi, tolDiv := tolDiv
      rawCuts := rawCuts, ownerOffsets := ownerOffsets, numOwners := numOwners
      ownerByIdx := ownerByIdx
      L := L, pZ := pZ, mu1 := mu1, mu2 := mu2, mu0 := mu0, muM := muM
      muT3 := muT3, muR0 := muR0, hCyc := hCyc, muB := muB, lZR := lZR, mZR := mZR
      lSS := lSS, mSS := mSS, pS := pS, pO := pO, ph1 := ph1, ph2 := ph2
      lOS := lOS, mOS := mOS, lOO := lOO, mOO := mOO
      piState := piState, piS := piS, piTi := piTi, piTo := piTo
      bndLags := bndLags, faceLags := faceLags }, c)

def decodeD1OnlineRowsAux : Nat → List D1OnlineRow → Cursor → Option (List D1OnlineRow × Cursor)
  | 0, acc, c => some (acc.reverse, c)
  | n + 1, acc, c => do
    let (row, c) ← decodeD1OnlineRow c
    decodeD1OnlineRowsAux n (row :: acc) c

/-- Decode the full list of `D1OnlineRow`s from a flat integer array (requiring exact consumption). -/
def decodeD1OnlineRows (data : Array Int) : Option (List D1OnlineRow) := do
  let (n, c) ← (Cursor.mk data 0).readNat
  let (rows, c) ← decodeD1OnlineRowsAux n [] c
  if c.pos == data.size then some rows else none

/-- Decode the full list of `D1OnlineRow`s directly from a `CompactStream.Payload`. -/
def decodeD1OnlineRowsFromPayload (payload : CompactStream.Payload) : Option (List D1OnlineRow) :=
  match payload.decode with
  | none => none
  | some data => decodeD1OnlineRows data

/-! ## Section 2: Canonical Role Normalization, Legal-Step Enumeration & Deduplication -/

/-- Derived pocket counts `(so, c1, c2, hM)` for `r: D1OnlineRow` at `nTarget = 30`. -/
def D1OnlineRow.so (r : D1OnlineRow) : Nat := 29 - r.B - r.k
def D1OnlineRow.c1 (r : D1OnlineRow) : Nat := 2 * r.h - r.so
def D1OnlineRow.c2 (r : D1OnlineRow) : Nat := r.so - r.h
def D1OnlineRow.hM (r : D1OnlineRow) : Nat := r.k - r.h

/-- Canonical base-role normalization: aliases unused `.r2c0` (when `hM = 0`) and
unused `.r3B` (when `c2 = 0`) to `.r2`. -/
def D1OnlineRow.normBase (r : D1OnlineRow) (rb : D1BaseOwnerRole) : D1BaseOwnerRole :=
  if r.hM == 0 && rb == .r2c0 then .r2
  else if r.c2 == 0 && rb == .r3B then .r2
  else rb

def D1OnlineRow.normOwner (r : D1OnlineRow) (o : D1OwnerRole) : D1OwnerRole :=
  (r.normBase o.1, o.2)

def D1OnlineRow.normFan (r : D1OnlineRow) : D1FanChoice → D1FanChoice
  | .zero => .zero
  | .one => .one
  | .twoSplit m1 m2 => .twoSplit (r.normOwner m1) (r.normOwner m2)

def D1OnlineRow.normFaceKey (r : D1OnlineRow) : D1FaceKey → D1FaceKey
  | .zss ek gL gR => .zss ek gL gR
  | .sss1 gL gR gT => .sss1 gL gR gT
  | .sss2aL gL gR gB => .sss2aL gL gR gB
  | .sss2bL gL gB gA => .sss2bL gL gB gA
  | .sss2aR gL gR gB => .sss2aR gL gR gB
  | .sss2bR gR gA gB => .sss2bR gR gA gB
  | .sso o ek eqm sL sR => .sso (r.normOwner o) ek eqm sL sR
  | .soo oL oR s => .soo (r.normOwner oL) (r.normOwner oR) s

def D1OnlineRow.normBndKey (r : D1OnlineRow) (bk : D1BndKey) : D1BndKey :=
  (r.normOwner bk.1, r.normOwner bk.2)

def D1OnlineRow.normStep (r : D1OnlineRow) : D1SpecStep → D1SpecStep
  | .midFan sl m1 m2 => .midFan sl (r.normOwner m1) (r.normOwner m2)
  | .midT3First m1 m2 => .midT3First (r.normOwner m1) (r.normOwner m2)
  | .midT3Rest m1 m2 => .midT3Rest (r.normOwner m1) (r.normOwner m2)
  | .mainC0 oIn ox gL gR fanL eqm =>
      .mainC0 (r.normOwner oIn) (r.normOwner ox) gL gR (r.normFan fanL) eqm
  | .mainC1 oIn ox rn gL gR gT fanL fanT =>
      .mainC1 (r.normOwner oIn) (r.normOwner ox) (r.normOwner rn) gL gR gT
        (r.normFan fanL) (r.normFan fanT)
  | .mainC2L oIn ox om rn gL gR gA gB fanL fanA fanB =>
      .mainC2L (r.normOwner oIn) (r.normOwner ox) (r.normOwner om) (r.normOwner rn)
        gL gR gA gB (r.normFan fanL) (r.normFan fanA) (r.normFan fanB)
  | .mainC2R oIn ox om rn gL gR gA gB fanL fanB fanA =>
      .mainC2R (r.normOwner oIn) (r.normOwner ox) (r.normOwner om) (r.normOwner rn)
        gL gR gA gB (r.normFan fanL) (r.normFan fanB) (r.normFan fanA)

private theorem normBase_idem (r : D1OnlineRow) (rb : D1BaseOwnerRole) :
    r.normBase (r.normBase rb) = r.normBase rb := by
  unfold D1OnlineRow.normBase
  cases rb <;> split_ifs <;> simp_all

private theorem normOwner_idem (r : D1OnlineRow) (o : D1OwnerRole) :
    r.normOwner (r.normOwner o) = r.normOwner o := by
  unfold D1OnlineRow.normOwner
  simp [normBase_idem]

private theorem normFaceKey_idem (r : D1OnlineRow) (fk : D1FaceKey) :
    r.normFaceKey (r.normFaceKey fk) = r.normFaceKey fk := by
  cases fk <;> simp [D1OnlineRow.normFaceKey, normOwner_idem]

private theorem normBndKey_idem (r : D1OnlineRow) (bk : D1BndKey) :
    r.normBndKey (r.normBndKey bk) = r.normBndKey bk := by
  simp [D1OnlineRow.normBndKey, normOwner_idem]

/-- Effective role cut list for base role `rb` (respecting `normBase`). -/
def D1OnlineRow.effCuts (r : D1OnlineRow) (rb : D1BaseOwnerRole) : List (Int × Int) :=
  r.rawCuts.getD (baseRoleCode (r.normBase rb)) []

/-- Flat owner index in `0 .. r.numOwners - 1` after `normOwner`. -/
def D1OnlineRow.ownerIdx (r : D1OnlineRow) (o : D1OwnerRole) : Nat :=
  let o' := r.normOwner o
  r.ownerOffsets.getD (baseRoleCode o'.1) 0 + o'.2

private theorem effCuts_normBase (r : D1OnlineRow) (rb : D1BaseOwnerRole) :
    r.effCuts (r.normBase rb) = r.effCuts rb := by
  simp [D1OnlineRow.effCuts, normBase_idem]

private theorem ownerIdx_normOwner (r : D1OnlineRow) (o : D1OwnerRole) :
    r.ownerIdx (r.normOwner o) = r.ownerIdx o := by
  simp [D1OnlineRow.ownerIdx, normOwner_idem]

/-- List of valid owner roles `(rb, b)` for base role `rb`. -/
def D1OnlineRow.roleOpts (r : D1OnlineRow) (rb : D1BaseOwnerRole) : List D1OwnerRole :=
  (List.range ((r.effCuts rb).length + 1)).map fun b => (rb, b)

/-- Valid `R`-ring fan-degree list (`[0, 1, 2]` if `hasZeroFan`, else `[1, 2]`). -/
def D1OnlineRow.gRVals (r : D1OnlineRow) : List Nat :=
  if r.hasZeroFan then [0, 1, 2] else [1, 2]

/-- Valid `T1` fan-degree list (`[1, 2, 3]` if `gTMode = tge3`, else `[1, 2]`). -/
def D1OnlineRow.gTVals (r : D1OnlineRow) : List Nat :=
  if r.gTMode == .tge3 then [1, 2, 3] else [1, 2]

/-- Valid canonical incoming-owner base roles for `main*` steps. -/
def D1OnlineRow.inBaseRoles (r : D1OnlineRow) : List D1BaseOwnerRole :=
  (if 0 < r.hM then [.r2c0] else []) ++
  [.r2] ++
  (if r.hasZeroFan then [.r3R] else []) ++
  (if r.hasZeroFan && 0 < r.c2 then [.r3B] else [])

/-- Enumerate all legal `D1FanChoice` options for `(sl, oL, oR)`. -/
def D1OnlineRow.enumFanChoices (r : D1OnlineRow) (sl : D1ShellLabel) (oL oR : D1OwnerRole) :
    List D1FanChoice :=
  if sl.2 == 0 then
    if oL == oR then [.zero] else []
  else if sl.2 == 1 then
    [.one]
  else if sl.2 == 2 || (sl.1 == .T1 && r.gTMode == .tge3 && sl.2 == 3) then
    let opts := r.roleOpts (interiorBaseRole sl.1)
    if sl.1 == .T1 && r.gTMode != .all && sl.2 == 2 then
      opts.map fun m => .twoSplit m m
    else
      opts.flatMap fun m1 => opts.map fun m2 => .twoSplit m1 m2
  else []

/-- Enumerate ALL canonical legal `D1SpecStep`s for `r: D1OnlineRow`. -/
def D1OnlineRow.enumLegalSteps (r : D1OnlineRow) : List D1SpecStep :=
  let midFanKinds : List D1ShellKind :=
    [.R] ++
    (if 0 < r.c1 && r.gTMode == .all then [.T1] else []) ++
    (if 0 < r.c2 then [.A, .B] else [])
  let midFanSteps : List D1SpecStep :=
    midFanKinds.flatMap fun sk =>
      let opts := r.roleOpts (interiorBaseRole sk)
      opts.flatMap fun m1 => opts.map fun m2 => .midFan (sk, 2) m1 m2
  let midT3Steps : List D1SpecStep :=
    if r.gTMode == .tge3 && 0 < r.c1 then
      let opts := r.roleOpts .r1T1
      (opts.flatMap fun m1 => opts.map fun m2 => .midT3First m1 m2) ++
      (opts.flatMap fun m1 => opts.map fun m2 => .midT3Rest m1 m2)
    else []
  let inRoles : List D1OwnerRole := r.inBaseRoles.flatMap r.roleOpts
  let gRList := r.gRVals
  let gTList := r.gTVals
  let o2cOpts := r.roleOpts .r2c0
  let o2Opts := r.roleOpts .r2
  let o2ABOpts := r.roleOpts .r2AB
  let o3ROpts := r.roleOpts .r3R
  let o3BOpts := r.roleOpts .r3B
  let mainC0Steps : List D1SpecStep :=
    if 0 < r.hM then
      inRoles.flatMap fun oIn =>
        gRList.flatMap fun gL =>
          if gL == 0 && oIn.1 != .r3R then []
          else
            gRList.flatMap fun gR =>
              if r.r0Mode == .eq2 && gL == 0 && gR == 0 then []
              else
                let eqm := decide (1 ≤ gL ∧ 1 ≤ gR)
                let oxList :=
                  if gL == 0 then [oIn]
                  else if eqm then o2cOpts
                  else o3ROpts
                oxList.flatMap fun ox =>
                  (r.enumFanChoices (.R, gL) oIn ox).map fun fanL =>
                    .mainC0 oIn ox gL gR fanL eqm
    else []
  let mainC1Steps : List D1SpecStep :=
    if 0 < r.c1 then
      inRoles.flatMap fun oIn =>
        gRList.flatMap fun gL =>
          if gL == 0 && oIn.1 != .r3R then []
          else
            gRList.flatMap fun gR =>
              if r.r0Mode == .eq2 && gL == 0 && gR == 0 then []
              else
                let oxList := if gL == 0 then [oIn] else o2Opts
                let rnList := if 1 ≤ gR then o2Opts else o3ROpts
                gTList.flatMap fun gT =>
                  oxList.flatMap fun ox =>
                    rnList.flatMap fun rn =>
                      (r.enumFanChoices (.R, gL) oIn ox).flatMap fun fanL =>
                        (r.enumFanChoices (.T1, gT) ox rn).map fun fanT =>
                          .mainC1 oIn ox rn gL gR gT fanL fanT
    else []
  let c2ModeAllows (gL gR : Nat) : Bool :=
    match r.c2Mode with
    | .all => true
    | .m00 => gL == 0 && gR == 0
    | .m0p => gL == 0 && 1 ≤ gR
    | .mp0 => 1 ≤ gL && gR == 0
    | .mpp => 1 ≤ gL && 1 ≤ gR
  let mainC2LSteps : List D1SpecStep :=
    if 0 < r.c2 && r.c2Side != .side2R then
      inRoles.flatMap fun oIn =>
        gRList.flatMap fun gL =>
          if gL == 0 && oIn.1 != .r3R then []
          else
            gRList.flatMap fun gR =>
              if !c2ModeAllows gL gR then []
              else
                let oxList := if gL == 0 then [oIn] else o2Opts
                [1, 2].flatMap fun gA =>
                  gRList.flatMap fun gB =>
                    let omList :=
                      if 1 ≤ gB then o2ABOpts
                      else if 1 ≤ gR then o3BOpts
                      else o3ROpts
                    oxList.flatMap fun ox =>
                      omList.flatMap fun om =>
                        let rnList :=
                          if gB == 0 then [om]
                          else if 1 ≤ gR then o2Opts
                          else o3ROpts
                        rnList.flatMap fun rn =>
                          (r.enumFanChoices (.R, gL) oIn ox).flatMap fun fanL =>
                            (r.enumFanChoices (.A, gA) ox om).flatMap fun fanA =>
                              (r.enumFanChoices (.B, gB) om rn).map fun fanB =>
                                .mainC2L oIn ox om rn gL gR gA gB fanL fanA fanB
    else []
  let mainC2RSteps : List D1SpecStep :=
    if 0 < r.c2 && r.c2Side != .side2L then
      inRoles.flatMap fun oIn =>
        gRList.flatMap fun gL =>
          if gL == 0 && oIn.1 != .r3R then []
          else
            gRList.flatMap fun gR =>
              if !c2ModeAllows gL gR then []
              else
                [1, 2].flatMap fun gA =>
                  gRList.flatMap fun gB =>
                    let oxList :=
                      if gL == 0 then [oIn]
                      else if 1 ≤ gB then o2Opts
                      else o3BOpts
                    let rnList := if 1 ≤ gR then o2Opts else o3ROpts
                    oxList.flatMap fun ox =>
                      let omList := if gB == 0 then [ox] else o2ABOpts
                      omList.flatMap fun om =>
                        rnList.flatMap fun rn =>
                          (r.enumFanChoices (.R, gL) oIn ox).flatMap fun fanL =>
                            (r.enumFanChoices (.B, gB) ox om).flatMap fun fanB =>
                              (r.enumFanChoices (.A, gA) om rn).map fun fanA =>
                                .mainC2R oIn ox om rn gL gR gA gB fanL fanB fanA
    else []
  midFanSteps ++ midT3Steps ++ mainC0Steps ++ mainC1Steps ++ mainC2LSteps ++ mainC2RSteps

/-- Linear-order deduplication into an `Array`. -/
def dedupList {α : Type} [BEq α] (xs : List α) : Array α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

/-- Exact index lookup in an array (`arr.size` if absent). -/
def findIdxInAux {α : Type} [BEq α] (arr : Array α) (x : α) (i : Nat) : Nat :=
  if h : i < arr.size then
    if arr[i] == x then i else findIdxInAux arr x (i + 1)
  else arr.size
termination_by arr.size - i

@[inline] def findIdxIn {α : Type} [BEq α] (arr : Array α) (x : α) : Nat :=
  findIdxInAux arr x 0

private theorem mem_dedupList_foldl {α : Type} [DecidableEq α] (xs : List α) (init : Array α) :
    ∀ y, (y ∈ init.toList ∨ y ∈ xs) →
      y ∈ (xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) init).toList := by
  induction xs generalizing init with
  | nil =>
    intro y hy
    rcases hy with h | h
    · exact h
    · cases h
  | cons x rest ih =>
    intro y hy
    simp only [List.foldl_cons]
    have hstep : y ∈ (if init.contains x then init else init.push x).toList ∨ y ∈ rest := by
      rcases hy with hIn | hCons
      · left
        split_ifs
        · exact hIn
        · simp [hIn]
      · simp only [List.mem_cons] at hCons
        rcases hCons with rfl | hRest
        · left
          split_ifs with hc
          · exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc)
          · simp
        · exact Or.inr hRest
    exact ih _ y hstep

theorem mem_dedupList {α : Type} [DecidableEq α] {xs : List α} {x : α} (hx : x ∈ xs) :
    x ∈ (dedupList xs).toList :=
  mem_dedupList_foldl xs #[] x (Or.inr hx)

private theorem findIdxInAux_spec {α : Type} [DecidableEq α] (arr : Array α) (x : α) :
    ∀ i, (∀ j, j < i → ∀ hj : j < arr.size, arr[j]'hj ≠ x) →
      x ∈ arr.toList →
      findIdxInAux arr x i < arr.size ∧
      arr.getD (findIdxInAux arr x i) x = x := by
  intro i
  induction hn : arr.size - i generalizing i with
  | zero =>
    intro hPrev hMem
    have hge : arr.size ≤ i := by omega
    obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hMem
    have hjSz : j < arr.size := by simpa using hjLt
    exact absurd (by simpa using hjEq) (hPrev j (by omega) hjSz)
  | succ k ih =>
    intro hPrev hMem
    have hi : i < arr.size := by omega
    rw [findIdxInAux]
    simp only [hi, ↓reduceDIte]
    by_cases hEq : (arr[i] == x) = true
    · simp only [hEq, ↓reduceIte]
      have hval : arr[i] = x := by simpa using hEq
      exact ⟨hi, by simp [Array.getD, hi, hval]⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      have hne : arr[i] ≠ x := by simpa using hEq
      exact ih (i + 1) (by omega) (fun j hj hjSz => by
        by_cases hji : j = i
        · subst hji; exact hne
        · exact hPrev j (by omega) hjSz) hMem

theorem findIdxIn_spec {α : Type} [DecidableEq α] {arr : Array α} {x : α}
    (hx : x ∈ arr.toList) :
    findIdxIn arr x < arr.size ∧ arr.getD (findIdxIn arr x) x = x :=
  findIdxInAux_spec arr x 0 (fun _ h => by omega) hx

/-! ### Exact `D1RingLeafCert` and `D1DualParams` Construction -/

/-- Build a `D1RingLeafCert` header from `r: D1OnlineRow`, populated with online
`faceBounds`, `bndBounds`, and `transitions`. -/
def D1OnlineRow.mkLeafCert (r : D1OnlineRow)
    (faceBounds bndBounds : Array Int) (transitions : Array D1Transition) : D1RingLeafCert where
  nTarget := 30
  B := r.B
  k := r.k
  h := r.h
  hasZeroFan := r.hasZeroFan
  gTMode := r.gTMode
  c2Mode := r.c2Mode
  r0Mode := r.r0Mode
  c2Side := r.c2Side
  slab := ⟨0, S⟩
  den := r.den
  denPi := r.denPi
  L := r.L
  pZ := r.pZ
  mu1 := r.mu1
  mu2 := r.mu2
  mu0 := r.mu0
  muM := r.muM
  muT3 := r.muT3
  muR0 := r.muR0
  hCyc := r.hCyc
  muB := r.muB
  faceBounds := faceBounds
  bndBounds := bndBounds
  transitions := transitions

/-- Construct `D1DualParams cert` directly from `r: D1OnlineRow`, canonical
face/boundary index tables `(faces, bnds)`, and verified `rawCuts`. -/
def D1OnlineRow.mkDualParams (r : D1OnlineRow)
    (faces : Array D1FaceKey) (bnds : Array D1BndKey)
    (hCuts : ∀ rb : D1BaseOwnerRole, checkRoleCuts q30Num q30Den (r.effCuts rb) = true)
    (cert : D1RingLeafCert) : D1DualParams cert where
  roleCuts := r.effCuts
  roleCuts_valid := hCuts
  pO o := r.pO.getD (r.ownerIdx o) 0
  ph1 o := r.ph1.getD (r.ownerIdx o) 0
  ph2 o := r.ph2.getD (r.ownerIdx o) 0
  pS sl := r.pS.getD (shellLabelCode sl) 0
  lOO oL oR := r.lOO.getD (r.ownerIdx oL * r.numOwners + r.ownerIdx oR) 0
  mOO oL oR := r.mOO.getD (r.ownerIdx oL * r.numOwners + r.ownerIdx oR) 0
  lOS o sl := r.lOS.getD (r.ownerIdx o * 16 + shellLabelCode sl) 0
  mOS o sl := r.mOS.getD (r.ownerIdx o * 16 + shellLabelCode sl) 0
  lZR := r.lZR
  mZR := r.mZR
  lSS ek := r.lSS.getD (ssEdgeCode ek) 0
  mSS ek := r.mSS.getD (ssEdgeCode ek) 0
  piState o g := r.piState.getD (r.ownerIdx o * 3 + g) 0
  piS o sk := r.piS.getD (r.ownerIdx o * 4 + shellKindCode sk) 0
  piTi o := r.piTi.getD (r.ownerIdx o) 0
  piTo o := r.piTo.getD (r.ownerIdx o) 0
  faceIdx fk := findIdxIn faces (r.normFaceKey fk)
  bndIdx bk := findIdxIn bnds (r.normBndKey bk)

/-- Self-loop-simplified transition for `checkD1Transition`: cancels `(-1, x) + (1, x)`
on `midFan` / `midT3Rest` self-loops (`m1 == m2`) with zero ULP slack while remaining
provably `MatchesTransition`-equivalent to `st.toTransition cert P`. -/
def stepToCheckTrans (cert : D1RingLeafCert) (P : D1DualParams cert)
    (st : D1SpecStep) : D1Transition :=
  match st with
  | .midFan _ m1 m2 =>
    if m1 == m2 then
      let tr := st.toTransition cert P
      { tr with piTerms := #[(-1, cert.muB)] }
    else st.toTransition cert P
  | .midT3Rest m1 m2 =>
    if m1 == m2 then
      let tr := st.toTransition cert P
      { tr with piTerms := #[(-1, cert.muB)] }
    else st.toTransition cert P
  | _ => st.toTransition cert P

theorem stepToCheckTrans_matches (cert : D1RingLeafCert) (P : D1DualParams cert)
    (st : D1SpecStep) :
    MatchesTransition cert (stepToCheckTrans cert P st) (st.toTransition cert P) := by
  cases st with
  | midFan sl m1 m2 =>
    dsimp only [stepToCheckTrans]
    by_cases hEq : (m1 == m2) = true
    · simp only [hEq, ↓reduceIte]
      have h12 : m1 = m2 := by simpa using hEq
      subst h12
      refine ⟨fun _ => rfl, fun _ => rfl, rfl, ?_, rfl, rfl⟩
      simp [D1SpecStep.toTransition, evalScaledFracs]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      exact MatchesTransition.refl _ _
  | midT3Rest m1 m2 =>
    dsimp only [stepToCheckTrans]
    by_cases hEq : (m1 == m2) = true
    · simp only [hEq, ↓reduceIte]
      have h12 : m1 = m2 := by simpa using hEq
      subst h12
      refine ⟨fun _ => rfl, fun _ => rfl, rfl, ?_, rfl, rfl⟩
      simp [D1SpecStep.toTransition, evalScaledFracs]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      exact MatchesTransition.refl _ _
  | _ => exact MatchesTransition.refl _ _

/-! ### Normalization Invariance & Completeness of `enumLegalSteps` -/

private theorem normStep_faceKeys (r : D1OnlineRow) (st : D1SpecStep) :
    (r.normStep st).faceKeys = st.faceKeys.map r.normFaceKey := by
  have hfan (oL oR : D1OwnerRole) (sl : D1ShellLabel) (fc : D1FanChoice) :
      fanChoiceFaceKeys (r.normOwner oL) (r.normOwner oR) sl (r.normFan fc) =
      (fanChoiceFaceKeys oL oR sl fc).map r.normFaceKey := by
    cases fc <;> rfl
  cases st <;> simp [D1OnlineRow.normStep, D1SpecStep.faceKeys, D1OnlineRow.normFaceKey, hfan]

private theorem normStep_bndKeys (r : D1OnlineRow) (st : D1SpecStep) :
    (r.normStep st).bndKeys = st.bndKeys.map r.normBndKey := by
  have hfan (oL oR : D1OwnerRole) (fc : D1FanChoice) :
      fanChoiceBndKeys (r.normOwner oL) (r.normOwner oR) (r.normFan fc) =
      (fanChoiceBndKeys oL oR fc).map r.normBndKey := by
    cases fc <;> rfl
  cases st <;> simp [D1OnlineRow.normStep, D1SpecStep.bndKeys, D1OnlineRow.normBndKey, hfan]

private theorem normStep_toTransition (r : D1OnlineRow)
    (faces : Array D1FaceKey) (bnds : Array D1BndKey)
    (hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true)
    (cert : D1RingLeafCert) (st : D1SpecStep) :
    (r.normStep st).toTransition cert (r.mkDualParams faces bnds hCuts cert) =
    st.toTransition cert (r.mkDualParams faces bnds hCuts cert) := by
  set P := r.mkDualParams faces bnds hCuts cert
  have hF : ((r.normStep st).faceKeys.map fun fk => (P.faceIdx fk, 1)) =
      (st.faceKeys.map fun fk => (P.faceIdx fk, 1)) := by
    rw [normStep_faceKeys, List.map_map]
    refine List.map_congr_left fun fk _ => ?_
    simp [P, D1OnlineRow.mkDualParams, normFaceKey_idem]
  have hB : ((r.normStep st).bndKeys.map fun bk => (P.bndIdx bk, 1)) =
      (st.bndKeys.map fun bk => (P.bndIdx bk, 1)) := by
    rw [normStep_bndKeys, List.map_map]
    refine List.map_congr_left fun bk _ => ?_
    simp [P, D1OnlineRow.mkDualParams, normBndKey_idem]
  have hEC (fc : D1FanChoice) : fanChoiceEdgeCount (r.normFan fc) = fanChoiceEdgeCount fc := by
    cases fc <;> rfl
  have hFPi (sl : D1ShellLabel) (fc : D1FanChoice) :
      fanChoicePiTerms P sl (r.normFan fc) = fanChoicePiTerms P sl fc := by
    cases fc with
    | zero => rfl
    | one => rfl
    | twoSplit m1 m2 =>
      simp [D1OnlineRow.normFan, fanChoicePiTerms, P, D1OnlineRow.mkDualParams, ownerIdx_normOwner]
  have hPiSt (o : D1OwnerRole) (g : Nat) : P.piState (r.normOwner o) g = P.piState o g := by
    simp [P, D1OnlineRow.mkDualParams, ownerIdx_normOwner]
  have hPiS (o : D1OwnerRole) (sk : D1ShellKind) : P.piS (r.normOwner o) sk = P.piS o sk := by
    simp [P, D1OnlineRow.mkDualParams, ownerIdx_normOwner]
  have hPiTi (o : D1OwnerRole) : P.piTi (r.normOwner o) = P.piTi o := by
    simp [P, D1OnlineRow.mkDualParams, ownerIdx_normOwner]
  have hPiTo (o : D1OwnerRole) : P.piTo (r.normOwner o) = P.piTo o := by
    simp [P, D1OnlineRow.mkDualParams, ownerIdx_normOwner]
  cases st
  · unfold D1SpecStep.toTransition
    change ({ faceTerms := _, bndTerms := _, dualTerms := #[], piTerms := _, piAngleTerms := #[], nEq := 0 } : D1Transition) = _
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hPiS, hPiS]
  · unfold D1SpecStep.toTransition
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hPiTi, hPiTo]
  · unfold D1SpecStep.toTransition
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hPiTo, hPiTo]
  · unfold D1SpecStep.toTransition
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hEC, hPiSt, hPiSt, hFPi]
  · unfold D1SpecStep.toTransition
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hEC, hEC, hPiSt, hPiSt, hFPi, hFPi]
  · unfold D1SpecStep.toTransition
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hEC, hEC, hEC, hPiSt, hPiSt, hFPi, hFPi, hFPi]
  · unfold D1SpecStep.toTransition
    dsimp only [D1OnlineRow.normStep] at hF hB ⊢
    rw [hF, hB, hEC, hEC, hEC, hPiSt, hPiSt, hFPi, hFPi, hFPi]

private theorem normBase_interior (r : D1OnlineRow) (sk : D1ShellKind) :
    r.normBase (interiorBaseRole sk) = interiorBaseRole sk := by
  cases sk <;> simp [interiorBaseRole, D1OnlineRow.normBase]

private theorem normBase_r2 (r : D1OnlineRow) : r.normBase .r2 = .r2 := by
  simp [D1OnlineRow.normBase]

private theorem normBase_r3R (r : D1OnlineRow) : r.normBase .r3R = .r3R := by
  simp [D1OnlineRow.normBase]

private theorem normBase_r2AB (r : D1OnlineRow) : r.normBase .r2AB = .r2AB := by
  simp [D1OnlineRow.normBase]

private theorem normBase_r2c0_of_pos (r : D1OnlineRow) (h : 0 < r.hM) :
    r.normBase .r2c0 = .r2c0 := by
  have hne : (r.hM == 0) = false := by
    cases hm : r.hM with
    | zero => omega
    | succ _ => rfl
  simp [D1OnlineRow.normBase, hne]

private theorem normBase_r3B_of_pos (r : D1OnlineRow) (h : 0 < r.c2) :
    r.normBase .r3B = .r3B := by
  have hne : (r.c2 == 0) = false := by
    cases hc : r.c2 with
    | zero => omega
    | succ _ => rfl
  simp [D1OnlineRow.normBase, hne]

private theorem mem_roleOpts_of_valid {r : D1OnlineRow} {faces : Array D1FaceKey}
    {bnds : Array D1BndKey} {hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true}
    {cert : D1RingLeafCert} {o : D1OwnerRole} {rb : D1BaseOwnerRole}
    (h1 : o.1 = rb) (hv : ValidRoleBin (r.mkDualParams faces bnds hCuts cert) o) :
    o ∈ r.roleOpts rb := by
  rcases o with ⟨b0, idx⟩
  dsimp only at h1 hv
  subst h1
  unfold ValidRoleBin D1OnlineRow.mkDualParams at hv
  dsimp only at hv
  unfold D1OnlineRow.roleOpts
  rw [List.mem_map]
  exact ⟨idx, List.mem_range.mpr (by omega), rfl⟩

private theorem normOwner_mem_inRoles {r : D1OnlineRow} {faces : Array D1FaceKey}
    {bnds : Array D1BndKey} {hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true}
    {cert : D1RingLeafCert} {oIn : D1OwnerRole}
    (hZero : cert.hasZeroFan = r.hasZeroFan)
    (hIn : oIn.1 = .r2c0 ∨ oIn.1 = .r2 ∨
      (oIn.1 = .r3R ∧ cert.hasZeroFan = true) ∨ (oIn.1 = .r3B ∧ cert.hasZeroFan = true))
    (hVal : ValidRoleBin (r.mkDualParams faces bnds hCuts cert) oIn) :
    r.normOwner oIn ∈ r.inBaseRoles.flatMap r.roleOpts := by
  rw [List.mem_flatMap]
  have hValN : ValidRoleBin (r.mkDualParams faces bnds hCuts cert) (r.normOwner oIn) := by
    unfold ValidRoleBin D1OnlineRow.mkDualParams at hVal ⊢
    dsimp only [D1OnlineRow.normOwner] at hVal ⊢
    rwa [effCuts_normBase]
  refine ⟨(r.normOwner oIn).1, ?_, mem_roleOpts_of_valid rfl hValN⟩
  dsimp only [D1OnlineRow.normOwner, D1OnlineRow.inBaseRoles]
  rw [hZero] at hIn
  rcases hIn with h | h | ⟨h, hz⟩ | ⟨h, hz⟩
  · rw [h]
    by_cases hm : 0 < r.hM
    · rw [normBase_r2c0_of_pos r hm]; simp [hm]
    · have hm0 : r.hM = 0 := by omega
      simp [D1OnlineRow.normBase, hm0]
  · rw [h, normBase_r2]; simp
  · rw [h, normBase_r3R, hz]; simp
  · rw [h, hz]
    by_cases hc : 0 < r.c2
    · rw [normBase_r3B_of_pos r hc]; simp [hc]
    · have hc0 : r.c2 = 0 := by omega
      simp [D1OnlineRow.normBase, hc0]

private theorem normFan_mem_enumFanChoices {r : D1OnlineRow} {faces : Array D1FaceKey}
    {bnds : Array D1BndKey} {hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true}
    {cert : D1RingLeafCert} {sl : D1ShellLabel} {oL oR : D1OwnerRole} {fc : D1FanChoice}
    (hgT : cert.gTMode = r.gTMode)
    (hLeg : LegalFanChoice (r.mkDualParams faces bnds hCuts cert) sl oL oR fc) :
    r.normFan fc ∈ r.enumFanChoices sl (r.normOwner oL) (r.normOwner oR) := by
  cases fc with
  | zero =>
    obtain ⟨h0, hEq⟩ := hLeg
    subst hEq
    simp [D1OnlineRow.normFan, D1OnlineRow.enumFanChoices, h0]
  | one =>
    change sl.2 = 1 at hLeg
    simp [D1OnlineRow.normFan, D1OnlineRow.enumFanChoices, hLeg]
  | twoSplit m1 m2 =>
    obtain ⟨h23, hm1, hm2, hv1, hv2, hT2⟩ := hLeg
    have hm1N : r.normOwner m1 = m1 := by
      rcases m1 with ⟨b1, i1⟩
      dsimp only at hm1
      simp [D1OnlineRow.normOwner, hm1, normBase_interior]
    have hm2N : r.normOwner m2 = m2 := by
      rcases m2 with ⟨b2, i2⟩
      dsimp only at hm2
      simp [D1OnlineRow.normOwner, hm2, normBase_interior]
    have hMem1 : m1 ∈ r.roleOpts (interiorBaseRole sl.1) := mem_roleOpts_of_valid hm1 hv1
    have hMem2 : m2 ∈ r.roleOpts (interiorBaseRole sl.1) := mem_roleOpts_of_valid hm2 hv2
    rw [D1OnlineRow.normFan, hm1N, hm2N]
    unfold D1OnlineRow.enumFanChoices
    rw [hgT] at h23 hT2
    rcases h23 with h2 | ⟨hSk, hGt, h3⟩
    · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, beq_iff_eq, ↓reduceIte]
      by_cases hcond : sl.1 = .T1 ∧ r.gTMode ≠ .all
      · have hEq := hT2 ⟨hcond.1, hcond.2, h2⟩
        subst hEq
        rw [hcond.1] at hMem1
        simp [hcond.1, hcond.2, hMem1]
      · simp [hcond, hMem1, hMem2]
    · rw [hSk] at hMem1 hMem2
      simp [hSk, hGt, h3]
      exact ⟨hMem1, hMem2⟩

private theorem mem_gRVals_of_legal {r : D1OnlineRow} {g : Nat}
    (hg : g = 1 ∨ g = 2 ∨ (g = 0 ∧ r.hasZeroFan = true)) : g ∈ r.gRVals := by
  unfold D1OnlineRow.gRVals
  rcases hg with rfl | rfl | ⟨rfl, hz⟩
  · cases r.hasZeroFan <;> simp
  · cases r.hasZeroFan <;> simp
  · simp [hz]

private theorem mem_gTVals_of_legal {r : D1OnlineRow} {gT : Nat}
    (hg : gT = 1 ∨ gT = 2 ∨ (gT = 3 ∧ r.gTMode = .tge3)) : gT ∈ r.gTVals := by
  unfold D1OnlineRow.gTVals
  rcases hg with rfl | rfl | ⟨rfl, ht⟩
  · cases r.gTMode <;> simp
  · cases r.gTMode <;> simp
  · simp [ht]

/-- **Completeness of `enumLegalSteps`**: for EVERY legal `st: D1SpecStep`, its
canonical normalized image `r.normStep st` belongs to `r.enumLegalSteps`. -/
theorem normStep_mem_enumLegalSteps (r : D1OnlineRow)
    (faces : Array D1FaceKey) (bnds : Array D1BndKey)
    (hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true)
    (faceBounds bndBounds : Array Int) (transitions : Array D1Transition)
    (st : D1SpecStep)
    (hLeg : st.Legal (r.mkLeafCert faceBounds bndBounds transitions)
      (r.mkDualParams faces bnds hCuts (r.mkLeafCert faceBounds bndBounds transitions))) :
    r.normStep st ∈ r.enumLegalSteps := by
  let cert := r.mkLeafCert faceBounds bndBounds transitions
  let P := r.mkDualParams faces bnds hCuts cert
  have hso : cert.nTarget - 1 - cert.B - cert.k = r.so := rfl
  have hc1 : 2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k) = r.c1 := rfl
  have hc2 : (cert.nTarget - 1 - cert.B - cert.k) - cert.h = r.c2 := rfl
  have hhM : cert.k - cert.h = r.hM := rfl
  unfold D1OnlineRow.enumLegalSteps
  cases st with
  | midFan sl m1 m2 =>
    obtain ⟨hsl2, hnotT, hkind, hm1, hm2, hv1, hv2⟩ := hLeg
    have hm1N : r.normOwner m1 = m1 := by
      rcases m1 with ⟨b1, i1⟩; dsimp only at hm1
      simp [D1OnlineRow.normOwner, hm1, normBase_interior]
    have hm2N : r.normOwner m2 = m2 := by
      rcases m2 with ⟨b2, i2⟩; dsimp only at hm2
      simp [D1OnlineRow.normOwner, hm2, normBase_interior]
    simp only [D1OnlineRow.normStep, hm1N, hm2N]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ ?_))))
    rw [List.mem_flatMap]
    refine ⟨sl.1, ?_, ?_⟩
    · rcases hkind with hR | ⟨hT1, hc1p⟩ | ⟨hAB, hc2p⟩
      · simp [hR]
      · have hAll : r.gTMode = .all := by
          by_contra hne; exact hnotT ⟨hT1, hne⟩
        change 0 < r.c1 at hc1p
        simp [hT1, hAll, hc1p]
      · change 0 < r.c2 at hc2p
        rcases hAB with hA | hB
        · simp [hA, hc2p]
        · simp [hB, hc2p]
    · rw [List.mem_flatMap]
      refine ⟨m1, mem_roleOpts_of_valid hm1 hv1, List.mem_map.mpr ⟨m2, mem_roleOpts_of_valid hm2 hv2, ?_⟩⟩
      rcases sl with ⟨sk, g⟩; dsimp only at hsl2; subst hsl2; rfl
  | midT3First m1 m2 =>
    obtain ⟨hgT, hc1p, hm1, hm2, hv1, hv2⟩ := hLeg
    have hm1N : r.normOwner m1 = m1 := by
      rcases m1 with ⟨b1, i1⟩; dsimp only at hm1
      simp [D1OnlineRow.normOwner, hm1, D1OnlineRow.normBase]
    have hm2N : r.normOwner m2 = m2 := by
      rcases m2 with ⟨b2, i2⟩; dsimp only at hm2
      simp [D1OnlineRow.normOwner, hm2, D1OnlineRow.normBase]
    simp only [D1OnlineRow.normStep, hm1N, hm2N]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_))))
    change r.gTMode = .tge3 at hgT
    change 0 < r.c1 at hc1p
    have hcond : (r.gTMode == .tge3 && decide (0 < r.c1)) = true := by
      simp [hgT, hc1p]
    simp only [hcond, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨m1, mem_roleOpts_of_valid hm1 hv1, List.mem_map.mpr ⟨m2, mem_roleOpts_of_valid hm2 hv2, rfl⟩⟩)
  | midT3Rest m1 m2 =>
    obtain ⟨hgT, hc1p, hm1, hm2, hv1, hv2⟩ := hLeg
    have hm1N : r.normOwner m1 = m1 := by
      rcases m1 with ⟨b1, i1⟩; dsimp only at hm1
      simp [D1OnlineRow.normOwner, hm1, D1OnlineRow.normBase]
    have hm2N : r.normOwner m2 = m2 := by
      rcases m2 with ⟨b2, i2⟩; dsimp only at hm2
      simp [D1OnlineRow.normOwner, hm2, D1OnlineRow.normBase]
    simp only [D1OnlineRow.normStep, hm1N, hm2N]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ?_))))
    change r.gTMode = .tge3 at hgT
    change 0 < r.c1 at hc1p
    have hcond : (r.gTMode == .tge3 && decide (0 < r.c1)) = true := by
      simp [hgT, hc1p]
    simp only [hcond, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨m1, mem_roleOpts_of_valid hm1 hv1, List.mem_map.mpr ⟨m2, mem_roleOpts_of_valid hm2 hv2, rfl⟩⟩)
  | mainC0 oIn ox gL gR fanL eqm =>
    obtain ⟨hhMp, hvIn, hvOx, hgL, hgR, hgL0, hInRole, heqm, hNotR0, hOx, hFanL⟩ := hLeg
    change 0 < r.hM at hhMp
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    simp only [hhMp, ↓reduceIte, D1OnlineRow.normStep]
    refine List.mem_flatMap.mpr ⟨r.normOwner oIn,
      normOwner_mem_inRoles rfl hInRole hvIn, ?_⟩
    refine List.mem_flatMap.mpr ⟨gL, mem_gRVals_of_legal hgL, ?_⟩
    have hNoSkip1 : (gL == 0 && (r.normOwner oIn).1 != .r3R) = false := by
      by_cases hg0 : gL = 0
      · have h3R := hgL0 hg0
        simp [hg0, D1OnlineRow.normOwner, h3R, normBase_r3R]
      · simp [hg0]
    simp only [hNoSkip1, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gR, mem_gRVals_of_legal hgR, ?_⟩
    have hNoSkip2 : (r.r0Mode == .eq2 && gL == 0 && gR == 0) = false := by
      cases hr0 : r.r0Mode
      · rfl
      · simp only [beq_self_eq_true, Bool.true_and]
        by_cases hL : gL = 0
        · have hRn : gR ≠ 0 := fun hR0 => hNotR0 ⟨hr0, hL, hR0⟩
          simp [hL, hRn]
        · simp [hL]
      · rfl
    simp only [hNoSkip2, Bool.false_eq_true, ↓reduceIte]
    have hOxMem : r.normOwner ox ∈
        (if gL == 0 then [r.normOwner oIn]
         else if decide (1 ≤ gL ∧ 1 ≤ gR) then r.roleOpts .r2c0
         else r.roleOpts .r3R) := by
      by_cases hg0 : gL = 0
      · simp only [hg0, ↓reduceIte] at hOx ⊢
        simp [hOx]
      · simp only [hg0, ↓reduceIte, beq_iff_eq] at hOx ⊢
        rw [← heqm]
        by_cases hE : eqm = true
        · simp only [hE, ↓reduceIte] at hOx ⊢
          have hOxN : r.normOwner ox = ox := by
            rcases ox with ⟨b, i⟩; dsimp only at hOx
            simp [D1OnlineRow.normOwner, hOx, normBase_r2c0_of_pos r hhMp]
          rw [hOxN]
          exact mem_roleOpts_of_valid hOx hvOx
        · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hOx ⊢
          have hOxN : r.normOwner ox = ox := by
            rcases ox with ⟨b, i⟩; dsimp only at hOx
            simp [D1OnlineRow.normOwner, hOx, normBase_r3R]
          rw [hOxN]
          exact mem_roleOpts_of_valid hOx hvOx
    refine List.mem_flatMap.mpr ⟨r.normOwner ox, hOxMem, ?_⟩
    refine List.mem_map.mpr ⟨r.normFan fanL, normFan_mem_enumFanChoices rfl hFanL, ?_⟩
    rw [heqm]
  | mainC1 oIn ox rn gL gR gT fanL fanT =>
    obtain ⟨hc1p, hvIn, hvOx, hvRn, hgL, hgR, hgT, hgL0, hInRole, hNotR0, hOx, hRn, hFanL, hFanT⟩ := hLeg
    change 0 < r.c1 at hc1p
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [hc1p, ↓reduceIte, D1OnlineRow.normStep]
    refine List.mem_flatMap.mpr ⟨r.normOwner oIn, normOwner_mem_inRoles rfl hInRole hvIn, ?_⟩
    refine List.mem_flatMap.mpr ⟨gL, mem_gRVals_of_legal hgL, ?_⟩
    have hNoSkip1 : (gL == 0 && (r.normOwner oIn).1 != .r3R) = false := by
      by_cases hg0 : gL = 0
      · simp [hg0, D1OnlineRow.normOwner, hgL0 hg0, normBase_r3R]
      · simp [hg0]
    simp only [hNoSkip1, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gR, mem_gRVals_of_legal hgR, ?_⟩
    have hNoSkip2 : (r.r0Mode == .eq2 && gL == 0 && gR == 0) = false := by
      cases hr0 : r.r0Mode
      · rfl
      · simp only [beq_self_eq_true, Bool.true_and]
        by_cases hL : gL = 0
        · have hRn0 : gR ≠ 0 := fun hR0 => hNotR0 ⟨hr0, hL, hR0⟩
          simp [hL, hRn0]
        · simp [hL]
      · rfl
    simp only [hNoSkip2, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gT, mem_gTVals_of_legal hgT, ?_⟩
    have hOxMem : r.normOwner ox ∈ (if gL == 0 then [r.normOwner oIn] else r.roleOpts .r2) := by
      by_cases hg0 : gL = 0
      · simp only [hg0, ↓reduceIte] at hOx ⊢; simp [hOx]
      · simp only [hg0, ↓reduceIte, beq_iff_eq] at hOx ⊢
        have hOxN : r.normOwner ox = ox := by
          rcases ox with ⟨b, i⟩; dsimp only at hOx
          simp [D1OnlineRow.normOwner, hOx, normBase_r2]
        rw [hOxN]; exact mem_roleOpts_of_valid hOx hvOx
    have hRnMem : r.normOwner rn ∈ (if 1 ≤ gR then r.roleOpts .r2 else r.roleOpts .r3R) := by
      by_cases h1 : 1 ≤ gR
      · simp only [h1, ↓reduceIte] at hRn ⊢
        have hRnN : r.normOwner rn = rn := by
          rcases rn with ⟨b, i⟩; dsimp only at hRn
          simp [D1OnlineRow.normOwner, hRn, normBase_r2]
        rw [hRnN]; exact mem_roleOpts_of_valid hRn hvRn
      · simp only [h1, ↓reduceIte] at hRn ⊢
        have hRnN : r.normOwner rn = rn := by
          rcases rn with ⟨b, i⟩; dsimp only at hRn
          simp [D1OnlineRow.normOwner, hRn, normBase_r3R]
        rw [hRnN]; exact mem_roleOpts_of_valid hRn hvRn
    refine List.mem_flatMap.mpr ⟨r.normOwner ox, hOxMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normOwner rn, hRnMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normFan fanL, normFan_mem_enumFanChoices rfl hFanL, ?_⟩
    exact List.mem_map.mpr ⟨r.normFan fanT, normFan_mem_enumFanChoices rfl hFanT, rfl⟩
  | mainC2L oIn ox om rn gL gR gA gB fanL fanA fanB =>
    obtain ⟨hc2p, hSide, hvIn, hvOx, hvOm, hvRn, hgL, hgR, hgA, hgB, hc2m, hgL0, hInRole,
      hOx, hOm, hRn, hFanL, hFanA, hFanB⟩ := hLeg
    change 0 < r.c2 at hc2p
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    have hCond : (decide (0 < r.c2) && r.c2Side != .side2R) = true := by
      change r.c2Side ≠ .side2R at hSide
      simp [hc2p, hSide]
    simp only [hCond, ↓reduceIte, D1OnlineRow.normStep]
    refine List.mem_flatMap.mpr ⟨r.normOwner oIn, normOwner_mem_inRoles rfl hInRole hvIn, ?_⟩
    refine List.mem_flatMap.mpr ⟨gL, mem_gRVals_of_legal hgL, ?_⟩
    have hNoSkip1 : (gL == 0 && (r.normOwner oIn).1 != .r3R) = false := by
      by_cases hg0 : gL = 0
      · simp [hg0, D1OnlineRow.normOwner, hgL0 hg0, normBase_r3R]
      · simp [hg0]
    simp only [hNoSkip1, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gR, mem_gRVals_of_legal hgR, ?_⟩
    have hC2Ok : (match r.c2Mode with
      | .all => true | .m00 => gL == 0 && gR == 0 | .m0p => gL == 0 && decide (1 ≤ gR)
      | .mp0 => decide (1 ≤ gL) && gR == 0 | .mpp => decide (1 ≤ gL) && decide (1 ≤ gR)) = true := by
      cases hm : r.c2Mode <;> simp [hm, D1OnlineRow.mkLeafCert] at hc2m ⊢ <;> exact hc2m
    simp only [hC2Ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gA, by rcases hgA with rfl | rfl <;> simp, ?_⟩
    refine List.mem_flatMap.mpr ⟨gB, mem_gRVals_of_legal hgB, ?_⟩
    have hOxMem : r.normOwner ox ∈ (if gL == 0 then [r.normOwner oIn] else r.roleOpts .r2) := by
      by_cases hg0 : gL = 0
      · simp only [hg0, ↓reduceIte] at hOx ⊢; simp [hOx]
      · simp only [hg0, ↓reduceIte, beq_iff_eq] at hOx ⊢
        have hOxN : r.normOwner ox = ox := by
          rcases ox with ⟨b, i⟩; dsimp only at hOx
          simp [D1OnlineRow.normOwner, hOx, normBase_r2]
        rw [hOxN]; exact mem_roleOpts_of_valid hOx hvOx
    have hOmMem : r.normOwner om ∈
        (if 1 ≤ gB then r.roleOpts .r2AB else if 1 ≤ gR then r.roleOpts .r3B else r.roleOpts .r3R) := by
      by_cases h1 : 1 ≤ gB
      · simp only [h1, ↓reduceIte] at hOm ⊢
        have hOmN : r.normOwner om = om := by
          rcases om with ⟨b, i⟩; dsimp only at hOm
          simp [D1OnlineRow.normOwner, hOm, normBase_r2AB]
        rw [hOmN]; exact mem_roleOpts_of_valid hOm hvOm
      · simp only [h1, ↓reduceIte] at hOm ⊢
        by_cases h2 : 1 ≤ gR
        · simp only [h2, ↓reduceIte] at hOm ⊢
          have hOmN : r.normOwner om = om := by
            rcases om with ⟨b, i⟩; dsimp only at hOm
            simp [D1OnlineRow.normOwner, hOm, normBase_r3B_of_pos r hc2p]
          rw [hOmN]; exact mem_roleOpts_of_valid hOm hvOm
        · simp only [h2, ↓reduceIte] at hOm ⊢
          have hOmN : r.normOwner om = om := by
            rcases om with ⟨b, i⟩; dsimp only at hOm
            simp [D1OnlineRow.normOwner, hOm, normBase_r3R]
          rw [hOmN]; exact mem_roleOpts_of_valid hOm hvOm
    have hRnMem : r.normOwner rn ∈
        (if gB == 0 then [r.normOwner om] else if 1 ≤ gR then r.roleOpts .r2 else r.roleOpts .r3R) := by
      by_cases hg0 : gB = 0
      · simp only [hg0, ↓reduceIte] at hRn ⊢; simp [hRn]
      · simp only [hg0, ↓reduceIte, beq_iff_eq] at hRn ⊢
        by_cases h2 : 1 ≤ gR
        · simp only [h2, ↓reduceIte] at hRn ⊢
          have hRnN : r.normOwner rn = rn := by
            rcases rn with ⟨b, i⟩; dsimp only at hRn
            simp [D1OnlineRow.normOwner, hRn, normBase_r2]
          rw [hRnN]; exact mem_roleOpts_of_valid hRn hvRn
        · simp only [h2, ↓reduceIte] at hRn ⊢
          have hRnN : r.normOwner rn = rn := by
            rcases rn with ⟨b, i⟩; dsimp only at hRn
            simp [D1OnlineRow.normOwner, hRn, normBase_r3R]
          rw [hRnN]; exact mem_roleOpts_of_valid hRn hvRn
    refine List.mem_flatMap.mpr ⟨r.normOwner ox, hOxMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normOwner om, hOmMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normOwner rn, hRnMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normFan fanL, normFan_mem_enumFanChoices rfl hFanL, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normFan fanA, normFan_mem_enumFanChoices rfl hFanA, ?_⟩
    exact List.mem_map.mpr ⟨r.normFan fanB, normFan_mem_enumFanChoices rfl hFanB, rfl⟩
  | mainC2R oIn ox om rn gL gR gA gB fanL fanB fanA =>
    obtain ⟨hc2p, hSide, hvIn, hvOx, hvOm, hvRn, hgL, hgR, hgA, hgB, hc2m, hgL0, hInRole,
      hOx, hOm, hRn, hFanL, hFanB, hFanA⟩ := hLeg
    change 0 < r.c2 at hc2p
    refine List.mem_append_right _ ?_
    have hCond : (decide (0 < r.c2) && r.c2Side != .side2L) = true := by
      change r.c2Side ≠ .side2L at hSide
      simp [hc2p, hSide]
    simp only [hCond, ↓reduceIte, D1OnlineRow.normStep]
    refine List.mem_flatMap.mpr ⟨r.normOwner oIn, normOwner_mem_inRoles rfl hInRole hvIn, ?_⟩
    refine List.mem_flatMap.mpr ⟨gL, mem_gRVals_of_legal hgL, ?_⟩
    have hNoSkip1 : (gL == 0 && (r.normOwner oIn).1 != .r3R) = false := by
      by_cases hg0 : gL = 0
      · simp [hg0, D1OnlineRow.normOwner, hgL0 hg0, normBase_r3R]
      · simp [hg0]
    simp only [hNoSkip1, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gR, mem_gRVals_of_legal hgR, ?_⟩
    have hC2Ok : (match r.c2Mode with
      | .all => true | .m00 => gL == 0 && gR == 0 | .m0p => gL == 0 && decide (1 ≤ gR)
      | .mp0 => decide (1 ≤ gL) && gR == 0 | .mpp => decide (1 ≤ gL) && decide (1 ≤ gR)) = true := by
      cases hm : r.c2Mode <;> simp [hm, D1OnlineRow.mkLeafCert] at hc2m ⊢ <;> exact hc2m
    simp only [hC2Ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨gA, by rcases hgA with rfl | rfl <;> simp, ?_⟩
    refine List.mem_flatMap.mpr ⟨gB, mem_gRVals_of_legal hgB, ?_⟩
    have hOxMem : r.normOwner ox ∈
        (if gL == 0 then [r.normOwner oIn] else if 1 ≤ gB then r.roleOpts .r2 else r.roleOpts .r3B) := by
      by_cases hg0 : gL = 0
      · simp only [hg0, ↓reduceIte] at hOx ⊢; simp [hOx]
      · simp only [hg0, ↓reduceIte, beq_iff_eq] at hOx ⊢
        by_cases h1 : 1 ≤ gB
        · simp only [h1, ↓reduceIte] at hOx ⊢
          have hOxN : r.normOwner ox = ox := by
            rcases ox with ⟨b, i⟩; dsimp only at hOx
            simp [D1OnlineRow.normOwner, hOx, normBase_r2]
          rw [hOxN]; exact mem_roleOpts_of_valid hOx hvOx
        · simp only [h1, ↓reduceIte] at hOx ⊢
          have hOxN : r.normOwner ox = ox := by
            rcases ox with ⟨b, i⟩; dsimp only at hOx
            simp [D1OnlineRow.normOwner, hOx, normBase_r3B_of_pos r hc2p]
          rw [hOxN]; exact mem_roleOpts_of_valid hOx hvOx
    have hOmMem : r.normOwner om ∈ (if gB == 0 then [r.normOwner ox] else r.roleOpts .r2AB) := by
      by_cases hg0 : gB = 0
      · simp only [hg0, ↓reduceIte] at hOm ⊢; simp [hOm]
      · simp only [hg0, ↓reduceIte, beq_iff_eq] at hOm ⊢
        have hOmN : r.normOwner om = om := by
          rcases om with ⟨b, i⟩; dsimp only at hOm
          simp [D1OnlineRow.normOwner, hOm, normBase_r2AB]
        rw [hOmN]; exact mem_roleOpts_of_valid hOm hvOm
    have hRnMem : r.normOwner rn ∈ (if 1 ≤ gR then r.roleOpts .r2 else r.roleOpts .r3R) := by
      by_cases h2 : 1 ≤ gR
      · simp only [h2, ↓reduceIte] at hRn ⊢
        have hRnN : r.normOwner rn = rn := by
          rcases rn with ⟨b, i⟩; dsimp only at hRn
          simp [D1OnlineRow.normOwner, hRn, normBase_r2]
        rw [hRnN]; exact mem_roleOpts_of_valid hRn hvRn
      · simp only [h2, ↓reduceIte] at hRn ⊢
        have hRnN : r.normOwner rn = rn := by
          rcases rn with ⟨b, i⟩; dsimp only at hRn
          simp [D1OnlineRow.normOwner, hRn, normBase_r3R]
        rw [hRnN]; exact mem_roleOpts_of_valid hRn hvRn
    refine List.mem_flatMap.mpr ⟨r.normOwner ox, hOxMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normOwner om, hOmMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normOwner rn, hRnMem, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normFan fanL, normFan_mem_enumFanChoices rfl hFanL, ?_⟩
    refine List.mem_flatMap.mpr ⟨r.normFan fanB, normFan_mem_enumFanChoices rfl hFanB, ?_⟩
    exact List.mem_map.mpr ⟨r.normFan fanA, normFan_mem_enumFanChoices rfl hFanA, rfl⟩

/-! ## Section 3: Online `VoronoiK2` Face & Boundary Evaluators + Soundness -/

/-- Pure lookup of sparse face Lagrange multipliers by canonical `D1FaceKey`. -/
def lookupFaceLag (lags : List (D1FaceKey × D1FaceLag)) (fk : D1FaceKey) : D1FaceLag :=
  match lags.find? (fun p => p.1 == fk) with
  | some (_, v) => v
  | none => default

/-- Pure lookup of boundary Lagrange multipliers after `normOwner`. -/
def D1OnlineRow.lookupBndLag (r : D1OnlineRow) (bk : D1BndKey) : D1BndLag :=
  r.bndLags.getD (r.ownerIdx bk.1 * r.numOwners + r.ownerIdx bk.2) default

/-- Pure computable upper square-root witness `e0Ub: ℚ` satisfying `0 ≤ e0Ub` and
`c ≤ e0Ub ^ 2` (using `Nat.sqrt` as an untrusted hint and explicitly checking
`decide (c ≤ q ^ 2)`). -/
def computeE0Ub (c : ℚ) : Option ℚ :=
  let cIv := FixedIv.ofRat c
  if cIv.hi < 0 then none
  else
    let hs : Nat := cIv.hi.toNat * S.toNat
    let u : Nat := FixedIv.sqrtHiAux hs
    let q : ℚ := (u : ℚ) / (S : ℚ)
    if decide (c ≤ q ^ 2) then some q else none

theorem computeE0Ub_sound {c q : ℚ} (h : computeE0Ub c = some q) :
    0 ≤ q ∧ c ≤ q ^ 2 := by
  unfold computeE0Ub at h
  dsimp only at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨?_, of_decide_eq_true h2⟩
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num [S])

/-- Pure base `FaceSpec` for `r: D1OnlineRow` on `fk: D1FaceKey` (identical to
`D1DualParams.baseFaceSpec`). -/
def D1OnlineRow.baseFaceSpecRaw (r : D1OnlineRow) (fk : D1FaceKey) : FaceSpec :=
  let q : Int → ℚ := fun x => (x : ℚ) / (r.den : ℚ)
  let pO : D1OwnerRole → Int := fun o => r.pO.getD (r.ownerIdx o) 0
  let pS : D1ShellLabel → Int := fun sl => r.pS.getD (shellLabelCode sl) 0
  let lOO : D1OwnerRole → D1OwnerRole → Int := fun oL oR =>
    r.lOO.getD (r.ownerIdx oL * r.numOwners + r.ownerIdx oR) 0
  let mOO : D1OwnerRole → D1OwnerRole → Int := fun oL oR =>
    r.mOO.getD (r.ownerIdx oL * r.numOwners + r.ownerIdx oR) 0
  let lOS : D1OwnerRole → D1ShellLabel → Int := fun o sl =>
    r.lOS.getD (r.ownerIdx o * 16 + shellLabelCode sl) 0
  let mOS : D1OwnerRole → D1ShellLabel → Int := fun o sl =>
    r.mOS.getD (r.ownerIdx o * 16 + shellLabelCode sl) 0
  let lSS : D1SSEdgeKind → Int := fun ek => r.lSS.getD (ssEdgeCode ek) 0
  let mSS : D1SSEdgeKind → Int := fun ek => r.mSS.getD (ssEdgeCode ek) 0
  match fk with
  | .zss ek gL gR =>
      ⟨q r.pZ, q (pS (.R, gL)), q (pS (.R, gR)),
       q (lSS ek), -q r.lZR, q r.lZR,
       q (mSS ek), -q r.mZR, q r.mZR, false⟩
  | .sss1 gL gR gT =>
      ⟨q (pS (.R, gL)), q (pS (.R, gR)), q (pS (.T1, gT)),
       q (lSS .e1), q (lSS .e1), -q (lSS .c1),
       q (mSS .e1), q (mSS .e1), -q (mSS .c1), false⟩
  | .sss2aL gL gR gB =>
      ⟨q (pS (.R, gL)), q (pS (.R, gR)), q (pS (.B, gB)),
       q (lSS .RBo), q (lSS .RB), -q (lSS .c2),
       q (mSS .RBo), q (mSS .RB), -q (mSS .c2), false⟩
  | .sss2bL gL gB gA =>
      ⟨q (pS (.R, gL)), q (pS (.B, gB)), q (pS (.A, gA)),
       q (lSS .AB), q (lSS .RA), -q (lSS .RB),
       q (mSS .AB), q (mSS .RA), -q (mSS .RB), false⟩
  | .sss2aR gL gR gB =>
      ⟨q (pS (.R, gL)), q (pS (.R, gR)), q (pS (.B, gB)),
       q (lSS .RB), q (lSS .RBo), -q (lSS .c2),
       q (mSS .RB), q (mSS .RBo), -q (mSS .c2), false⟩
  | .sss2bR gR gA gB =>
      ⟨q (pS (.R, gR)), q (pS (.A, gA)), q (pS (.B, gB)),
       q (lSS .AB), -q (lSS .RB), q (lSS .RA),
       q (mSS .AB), -q (mSS .RB), q (mSS .RA), false⟩
  | .sso o ek _ sL sR =>
      ⟨q (pO o), q (pS sL), q (pS sR),
       -q (lSS ek), q (lOS o sR), -q (lOS o sL),
       -q (mSS ek), q (mOS o sR), -q (mOS o sL), false⟩
  | .soo oL oR s =>
      ⟨q (pS s), q (pO oL), q (pO oR),
       q (lOO oL oR), q (lOS oR s), -q (lOS oL s),
       q (mOO oL oR), q (mOS oR s), -q (mOS oL s), false⟩

/-- Pure base `BoundarySpec` for `r: D1OnlineRow` on `bk: D1BndKey` (identical to
`D1DualParams.baseBndSpec`). -/
def D1OnlineRow.baseBndSpecRaw (r : D1OnlineRow) (bk : D1BndKey) : BoundarySpec :=
  let q : Int → ℚ := fun x => (x : ℚ) / (r.den : ℚ)
  let pO : D1OwnerRole → Int := fun o => r.pO.getD (r.ownerIdx o) 0
  let ph1 : D1OwnerRole → Int := fun o => r.ph1.getD (r.ownerIdx o) 0
  let ph2 : D1OwnerRole → Int := fun o => r.ph2.getD (r.ownerIdx o) 0
  let lOO : D1OwnerRole → D1OwnerRole → Int := fun oL oR =>
    r.lOO.getD (r.ownerIdx oL * r.numOwners + r.ownerIdx oR) 0
  let mOO : D1OwnerRole → D1OwnerRole → Int := fun oL oR =>
    r.mOO.getD (r.ownerIdx oL * r.numOwners + r.ownerIdx oR) 0
  ⟨q30Num, q30Den, q r.L, q (pO bk.1), q (pO bk.2),
   q (lOO bk.1 bk.2), q (mOO bk.1 bk.2),
   q (ph1 bk.1), q (ph1 bk.2), q (ph2 bk.1), q (ph2 bk.2),
   0, 0, true, 0, 4⟩

private theorem baseFaceSpecRaw_eq_dual (r : D1OnlineRow)
    (faces : Array D1FaceKey) (bnds : Array D1BndKey)
    (hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true)
    (faceBounds bndBounds : Array Int) (transitions : Array D1Transition)
    (fk : D1FaceKey) :
    r.baseFaceSpecRaw fk =
      (r.mkDualParams faces bnds hCuts (r.mkLeafCert faceBounds bndBounds transitions)).baseFaceSpec fk := by
  cases fk <;> rfl

private theorem baseBndSpecRaw_eq_dual (r : D1OnlineRow)
    (faces : Array D1FaceKey) (bnds : Array D1BndKey)
    (hCuts : ∀ rb, checkRoleCuts q30Num q30Den (r.effCuts rb) = true)
    (faceBounds bndBounds : Array Int) (transitions : Array D1Transition)
    (bk : D1BndKey) :
    r.baseBndSpecRaw bk =
      (r.mkDualParams faces bnds hCuts (r.mkLeafCert faceBounds bndBounds transitions)).baseBndSpec bk :=
  rfl

private theorem baseFaceSpecRaw_norm (r : D1OnlineRow) (fk : D1FaceKey) :
    r.baseFaceSpecRaw (r.normFaceKey fk) = r.baseFaceSpecRaw fk := by
  cases fk <;> simp [D1OnlineRow.baseFaceSpecRaw, D1OnlineRow.normFaceKey, ownerIdx_normOwner]

private theorem baseBndSpecRaw_norm (r : D1OnlineRow) (bk : D1BndKey) :
    r.baseBndSpecRaw (r.normBndKey bk) = r.baseBndSpecRaw bk := by
  simp [D1OnlineRow.baseBndSpecRaw, D1OnlineRow.normBndKey, ownerIdx_normOwner]

private theorem faceEdgeLowerCut_norm (r : D1OnlineRow) (fk : D1FaceKey) (q : Fin 3) :
    faceEdgeLowerCut r.effCuts (r.normFaceKey fk) q = faceEdgeLowerCut r.effCuts fk q := by
  have hOwn (o : D1OwnerRole) :
      ownerHalfEdgeCut r.effCuts (r.normOwner o) = ownerHalfEdgeCut r.effCuts o := by
    simp [ownerHalfEdgeCut, D1OnlineRow.normOwner, effCuts_normBase]
  fin_cases q
  · rfl
  · cases fk <;> simp [faceEdgeLowerCut, D1OnlineRow.normFaceKey, hOwn]
  · cases fk <;> simp [faceEdgeLowerCut, D1OnlineRow.normFaceKey, hOwn]

private theorem faceE0CapSq_norm (r : D1OnlineRow) (fk : D1FaceKey) :
    faceE0CapSq r.effCuts (r.normFaceKey fk) = faceE0CapSq r.effCuts fk := by
  have hOwn (o : D1OwnerRole) :
      ownerHalfEdgeCut r.effCuts (r.normOwner o) = ownerHalfEdgeCut r.effCuts o := by
    simp [ownerHalfEdgeCut, D1OnlineRow.normOwner, effCuts_normBase]
  cases fk with
  | zss ek _ _ => cases ek <;> rfl
  | sso o ek _ _ _ => cases ek <;> simp [faceE0CapSq, D1OnlineRow.normFaceKey, hOwn]
  | _ => rfl

private theorem faceIsEqm_norm (r : D1OnlineRow) (fk : D1FaceKey) :
    faceIsEqm (r.normFaceKey fk) = faceIsEqm fk := by
  cases fk with
  | sso _ ek eqm _ _ => cases ek <;> cases eqm <;> rfl
  | _ => rfl

/-- **Online `VoronoiK2` Shifted Face Evaluator**:
constructs the exact shifted `FaceSpec` from `r: D1OnlineRow` and `fk: D1FaceKey`,
calls `NativeKernel.VoronoiK2.evalFaceUpperOnline` at tolerance `S / r.tolDiv`,
and applies certified outward `FixedIv` Lagrange shifts (`lm1, nu1, lm2, nu2, kp`). -/
def evalShiftedFaceOnline (r : D1OnlineRow) (fk : D1FaceKey) : Option Int :=
  let spBase := r.baseFaceSpecRaw fk
  let isEqm := faceIsEqm fk
  let muM : ℚ := (r.muM : ℚ) / (r.den : ℚ)
  let q1Opt := faceEdgeLowerCut r.effCuts fk 1
  let q2Opt := faceEdgeLowerCut r.effCuts fk 2
  let e0CapOpt := faceE0CapSq r.effCuts fk
  let raw := lookupFaceLag r.faceLags fk
  let lm1I : Int := if q1Opt.isSome then max 0 raw.lm1 else 0
  let nu1I : Int := if q1Opt.isSome then max 0 raw.nu1 else 0
  let lm2I : Int := if q2Opt.isSome then max 0 raw.lm2 else 0
  let nu2I : Int := if q2Opt.isSome then max 0 raw.nu2 else 0
  let kpI  : Int := if e0CapOpt.isSome then max 0 raw.kp else 0
  let lm1 : ℚ := (lm1I : ℚ) / (r.den : ℚ)
  let nu1 : ℚ := (nu1I : ℚ) / (r.den : ℚ)
  let lm2 : ℚ := (lm2I : ℚ) / (r.den : ℚ)
  let nu2 : ℚ := (nu2I : ℚ) / (r.den : ℚ)
  let kp  : ℚ := (kpI  : ℚ) / (r.den : ℚ)
  let e0UbOpt : Option ℚ :=
    match e0CapOpt with
    | none => some 0
    | some c => if kpI == 0 then some 1 else computeE0Ub c
  match e0UbOpt with
  | none => none
  | some e0Ub =>
    let spShift : FaceSpec :=
      ⟨spBase.p0, spBase.p1, spBase.p2,
       spBase.l0 + 0 - kp - (if isEqm then muM else 0),
       spBase.l1 + lm1,
       spBase.l2 + lm2,
       spBase.m0 + 0,
       spBase.m1 + nu1,
       spBase.m2 + nu2,
       false⟩
    let tolRaw : Int := S / r.tolDiv
    match NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec spShift) tolRaw with
    | none => none
    | some (baseBoundRaw, _) =>
      let q1 : ℚ := q1Opt.getD 0
      let q2 : ℚ := q2Opt.getD 0
      let shIv : FixedIv :=
        FixedIv.sub
          (FixedIv.sub
            (FixedIv.sub
              (FixedIv.sub
                (FixedIv.mul (FixedIv.ofRat kp) (FixedIv.sq (FixedIv.ofRat e0Ub)))
                (FixedIv.mul (FixedIv.ofRat lm1) (FixedIv.sq (FixedIv.ofRat q1))))
              (FixedIv.mul (FixedIv.ofRat nu1) (FixedIv.ofRat q1)))
            (FixedIv.mul (FixedIv.ofRat lm2) (FixedIv.sq (FixedIv.ofRat q2))))
          (FixedIv.mul (FixedIv.ofRat nu2) (FixedIv.ofRat q2))
      some (baseBoundRaw + shIv.hi)

/-- **Online `VoronoiK2` Shifted Boundary Evaluator**:
constructs the exact shifted `BoundarySpec` from `r: D1OnlineRow` and `bk: D1BndKey`,
calls `NativeKernel.VoronoiK2.evalBoundaryUpperOnline` at tolerance `S / r.tolDiv`,
and applies certified outward `FixedIv` radial-cut shifts (`gil, gih, gjl, gjh`). -/
def evalShiftedBndOnline (r : D1OnlineRow) (bk : D1BndKey) : Option Int :=
  let spBase := r.baseBndSpecRaw bk
  let isEqm : Bool := decide (bk.2.1 = .r2c0)
  let muM : ℚ := (r.muM : ℚ) / (r.den : ℚ)
  let liOpt := cutToRat (roleLoCut (r.effCuts bk.1.1) bk.1.2)
  let hiOpt := cutToRat (roleHiCut (r.effCuts bk.1.1) bk.1.2)
  let ljOpt := cutToRat (roleLoCut (r.effCuts bk.2.1) bk.2.2)
  let hjOpt := cutToRat (roleHiCut (r.effCuts bk.2.1) bk.2.2)
  let raw := r.lookupBndLag bk
  let gilI : Int := if liOpt.isSome then max 0 raw.gil else 0
  let gihI : Int := if hiOpt.isSome then max 0 raw.gih else 0
  let gjlI : Int := if ljOpt.isSome then max 0 raw.gjl else 0
  let gjhI : Int := if hjOpt.isSome then max 0 raw.gjh else 0
  let gil : ℚ := (gilI : ℚ) / (r.den : ℚ)
  let gih : ℚ := (gihI : ℚ) / (r.den : ℚ)
  let gjl : ℚ := (gjlI : ℚ) / (r.den : ℚ)
  let gjh : ℚ := (gjhI : ℚ) / (r.den : ℚ)
  let spShift : BoundarySpec :=
    ⟨spBase.qNum, spBase.qDen, spBase.L, spBase.pi, spBase.pj, spBase.lx, spBase.le,
     spBase.p1i + gil - gih,
     spBase.p1j - gjl + gjh - (if isEqm then muM * s0Rat / 2 else 0),
     spBase.p2i,
     spBase.p2j + (if isEqm then muM / 4 else 0),
     spBase.wi, spBase.wj, spBase.enforceLo, spBase.cutMult, spBase.lMaxSq⟩
  let tolRaw : Int := S / r.tolDiv
  match NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec spShift) tolRaw with
  | none => none
  | some (baseBoundRaw, _) =>
    let li : ℚ := liOpt.getD 0
    let hi : ℚ := hiOpt.getD 0
    let lj : ℚ := ljOpt.getD 0
    let hj : ℚ := hjOpt.getD 0
    let shIv : FixedIv :=
      FixedIv.add
        (FixedIv.sub
          (FixedIv.add
            (FixedIv.neg (FixedIv.mul (FixedIv.ofRat gil) (FixedIv.ofRat li)))
            (FixedIv.mul (FixedIv.ofRat gih) (FixedIv.ofRat hi)))
          (FixedIv.mul (FixedIv.ofRat gjl) (FixedIv.ofRat lj)))
        (FixedIv.mul (FixedIv.ofRat gjh) (FixedIv.ofRat hj))
    some (baseBoundRaw + shIv.hi)

/-- Map an `Option`-returning evaluator over an `Array` sequentially, collecting results. -/
def mapOptionArrayAux {α β : Type} (f : α → Option β) (arr : Array α) (i : Nat)
    (acc : Array β) : Option (Array β) :=
  if h : i < arr.size then
    match f arr[i] with
    | none => none
    | some v => mapOptionArrayAux f arr (i + 1) (acc.push v)
  else some acc
termination_by arr.size - i

@[inline] def mapOptionArray {α β : Type} (f : α → Option β) (arr : Array α) :
    Option (Array β) :=
  mapOptionArrayAux f arr 0 (Array.emptyWithCapacity arr.size)

private theorem mapOptionArrayAux_spec {α β : Type} (f : α → Option β) (arr : Array α) :
    ∀ (i : Nat) (acc res : Array β),
      i ≤ arr.size →
      acc.size = i →
      (∀ (j : Nat) (hjA : j < arr.size) (hjAcc : j < acc.size),
        f (arr[j]'hjA) = some (acc[j]'hjAcc)) →
      mapOptionArrayAux f arr i acc = some res →
      res.size = arr.size ∧
      ∀ (j : Nat) (hj : j < arr.size) (hjR : j < res.size),
        f (arr[j]'hj) = some (res[j]'hjR) := by
  intro i
  induction hn : arr.size - i generalizing i with
  | zero =>
    intro acc res hiLe hAccSz hPrev hRun
    have hge : ¬ (i < arr.size) := by omega
    rw [mapOptionArrayAux] at hRun
    simp only [hge, ↓reduceDIte, Option.some.injEq] at hRun
    subst hRun
    exact ⟨by omega, fun j hj hjR => hPrev j hj hjR⟩
  | succ k ih =>
    intro acc res hiLe hAccSz hPrev hRun
    have hi : i < arr.size := by omega
    rw [mapOptionArrayAux] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    cases hfi : f arr[i] with
    | none => simp [hfi] at hRun
    | some v =>
      simp only [hfi] at hRun
      refine ih (i + 1) (by omega) (acc.push v) res (by omega) (by simp [hAccSz]) ?_ hRun
      intro j hjA hjPush
      by_cases hlt : j < acc.size
      · rw [Array.getElem_push_lt hlt]
        exact hPrev j hjA hlt
      · have hjeq : j = i := by simp [hAccSz] at hjPush hlt; omega
        subst hjeq
        rw [hfi]
        have hpe : (acc.push v)[acc.size] = v := Array.getElem_push_eq
        simpa [hAccSz] using hpe.symm

theorem mapOptionArray_spec {α β : Type} {f : α → Option β} {arr : Array α} {res : Array β}
    (hRun : mapOptionArray f arr = some res) :
    res.size = arr.size ∧
    ∀ (j : Nat) (hj : j < arr.size) (hjR : j < res.size),
      f (arr[j]'hj) = some (res[j]'hjR) :=
  mapOptionArrayAux_spec f arr 0 _ res (Nat.zero_le _) rfl (fun _ _ h => by simp at h) hRun

/-! ### Exact Soundness of `evalShiftedFaceOnline` and `evalShiftedBndOnline` -/

theorem faceE0CapSq_le_one (cuts : D1BaseOwnerRole → List (Int × Int)) (fk : D1FaceKey)
    {c : ℚ} (hc : faceE0CapSq cuts fk = some c) : c ≤ 1 := by
  cases fk with
  | zss ek _ _ =>
    cases ek <;> simp [faceE0CapSq] at hc
    subst hc
    have hsq : (0 : ℚ) ≤ q4Rat ^ 2 := sq_nonneg _
    linarith
  | sso o ek _ _ _ =>
    cases ek <;> simp [faceE0CapSq] at hc
    subst hc
    have hsq : (0 : ℚ) ≤ ownerHalfEdgeCut cuts o ^ 2 := sq_nonneg _
    linarith
  | _ => simp [faceE0CapSq] at hc

theorem rat_div_nonneg_of_max0 {x den : Int} (hden : 0 < den) :
    (0 : ℚ) ≤ ((max 0 x : Int) : ℚ) / (den : ℚ) := by
  apply div_nonneg
  · exact_mod_cast le_max_left (0 : Int) x
  · exact_mod_cast hden.le

/-- **Soundness of `evalShiftedFaceOnline`**: constructs `ShiftedFaceK2Cert` directly
from `VoronoiK2OnlineUbSound` and `evalShiftedFaceOnline r fk = some boundRaw`. -/
noncomputable def evalShiftedFaceOnline_sound (hSound : VoronoiK2OnlineUbSound)
    {r : D1OnlineRow} (hDenPos : 0 < r.den)
    {fk : D1FaceKey} {boundRaw : Int}
    (hEval : evalShiftedFaceOnline r fk = some boundRaw) :
    ShiftedFaceK2Cert (r.baseFaceSpecRaw fk) (faceIsEqm fk)
      ((r.muM : ℚ) / (r.den : ℚ))
      (faceEdgeLowerCut r.effCuts fk 0)
      (faceEdgeLowerCut r.effCuts fk 1)
      (faceEdgeLowerCut r.effCuts fk 2)
      (faceE0CapSq r.effCuts fk)
      boundRaw := by
  unfold evalShiftedFaceOnline at hEval
  dsimp only at hEval
  set q1Opt := faceEdgeLowerCut r.effCuts fk 1
  set q2Opt := faceEdgeLowerCut r.effCuts fk 2
  set e0CapOpt := faceE0CapSq r.effCuts fk
  set raw := lookupFaceLag r.faceLags fk
  set lm1I : Int := if q1Opt.isSome then max 0 raw.lm1 else 0
  set nu1I : Int := if q1Opt.isSome then max 0 raw.nu1 else 0
  set lm2I : Int := if q2Opt.isSome then max 0 raw.lm2 else 0
  set nu2I : Int := if q2Opt.isSome then max 0 raw.nu2 else 0
  set kpI  : Int := if e0CapOpt.isSome then max 0 raw.kp else 0
  set lm1 : ℚ := (lm1I : ℚ) / (r.den : ℚ)
  set nu1 : ℚ := (nu1I : ℚ) / (r.den : ℚ)
  set lm2 : ℚ := (lm2I : ℚ) / (r.den : ℚ)
  set nu2 : ℚ := (nu2I : ℚ) / (r.den : ℚ)
  set kp  : ℚ := (kpI  : ℚ) / (r.den : ℚ)
  cases hE0 : (match e0CapOpt with
    | none => some (0 : ℚ)
    | some c => if kpI == 0 then some 1 else computeE0Ub c) with
  | none =>
    rw [hE0] at hEval
    cases hEval
  | some e0Ub =>
    rw [hE0] at hEval
    dsimp only at hEval
    set spShift : FaceSpec :=
      ⟨(r.baseFaceSpecRaw fk).p0, (r.baseFaceSpecRaw fk).p1, (r.baseFaceSpecRaw fk).p2,
       (r.baseFaceSpecRaw fk).l0 + 0 - kp - (if faceIsEqm fk then (r.muM : ℚ) / (r.den : ℚ) else 0),
       (r.baseFaceSpecRaw fk).l1 + lm1,
       (r.baseFaceSpecRaw fk).l2 + lm2,
       (r.baseFaceSpecRaw fk).m0 + 0,
       (r.baseFaceSpecRaw fk).m1 + nu1,
       (r.baseFaceSpecRaw fk).m2 + nu2,
       false⟩
    cases hK2 : NativeKernel.VoronoiK2.evalFaceUpperOnline (toNKFaceSpec spShift) (S / r.tolDiv) with
    | none =>
      rw [hK2] at hEval
      cases hEval
    | some res =>
      rcases res with ⟨baseBoundRaw, fb⟩
      rw [hK2] at hEval
      simp only [Option.some.injEq] at hEval
      have he0Props : 0 ≤ e0Ub ∧ ∀ c : ℚ, e0CapOpt = some c → c ≤ e0Ub ^ 2 := by
        cases hCap : e0CapOpt with
        | none =>
          rw [hCap] at hE0
          simp only [Option.some.injEq] at hE0
          subst hE0
          exact ⟨le_rfl, fun _ h => by cases h⟩
        | some c0 =>
          rw [hCap] at hE0
          by_cases hkp0 : (kpI == 0) = true
          · simp only [hkp0, ↓reduceIte, Option.some.injEq] at hE0
            subst hE0
            refine ⟨by norm_num, fun c hc => ?_⟩
            simp only [Option.some.injEq] at hc; subst hc
            have hle1 := faceE0CapSq_le_one r.effCuts fk hCap
            linarith
          · simp only [hkp0, Bool.false_eq_true, ↓reduceIte] at hE0
            obtain ⟨hnn, hle⟩ := computeE0Ub_sound hE0
            refine ⟨hnn, fun c hc => ?_⟩
            simp only [Option.some.injEq] at hc; subst hc
            exact hle
      have hShCont :
          (FixedIv.sub
            (FixedIv.sub
              (FixedIv.sub
                (FixedIv.sub
                  (FixedIv.mul (FixedIv.ofRat kp) (FixedIv.sq (FixedIv.ofRat e0Ub)))
                  (FixedIv.mul (FixedIv.ofRat lm1) (FixedIv.sq (FixedIv.ofRat (q1Opt.getD 0)))))
                (FixedIv.mul (FixedIv.ofRat nu1) (FixedIv.ofRat (q1Opt.getD 0))))
              (FixedIv.mul (FixedIv.ofRat lm2) (FixedIv.sq (FixedIv.ofRat (q2Opt.getD 0)))))
            (FixedIv.mul (FixedIv.ofRat nu2) (FixedIv.ofRat (q2Opt.getD 0)))).Contains
            ((kp : ℝ) * (e0Ub : ℝ) ^ 2
             - (lm1 : ℝ) * ((q1Opt.getD 0 : ℚ) : ℝ) ^ 2
             - (nu1 : ℝ) * ((q1Opt.getD 0 : ℚ) : ℝ)
             - (lm2 : ℝ) * ((q2Opt.getD 0 : ℚ) : ℝ) ^ 2
             - (nu2 : ℝ) * ((q2Opt.getD 0 : ℚ) : ℝ)) := by
        exact FixedIv.sub_contains
          (FixedIv.sub_contains
            (FixedIv.sub_contains
              (FixedIv.sub_contains
                (FixedIv.mul_contains (FixedIv.ofRat_contains kp)
                  (FixedIv.sq_contains (FixedIv.ofRat_contains e0Ub)))
                (FixedIv.mul_contains (FixedIv.ofRat_contains lm1)
                  (FixedIv.sq_contains (FixedIv.ofRat_contains (q1Opt.getD 0)))))
              (FixedIv.mul_contains (FixedIv.ofRat_contains nu1)
                (FixedIv.ofRat_contains (q1Opt.getD 0))))
            (FixedIv.mul_contains (FixedIv.ofRat_contains lm2)
              (FixedIv.sq_contains (FixedIv.ofRat_contains (q2Opt.getD 0)))))
          (FixedIv.mul_contains (FixedIv.ofRat_contains nu2)
            (FixedIv.ofRat_contains (q2Opt.getD 0)))
      refine
        { lm0 := 0, lm1 := lm1, lm2 := lm2
          nu0 := 0, nu1 := nu1, nu2 := nu2
          kp := kp, e0Ub := e0Ub, baseBoundRaw := baseBoundRaw, spOrdered := false
          lm0_nonneg := le_rfl
          lm1_nonneg := by
            dsimp only [lm1, lm1I]
            split_ifs
            · exact rat_div_nonneg_of_max0 hDenPos
            · simp
          lm2_nonneg := by
            dsimp only [lm2, lm2I]
            split_ifs
            · exact rat_div_nonneg_of_max0 hDenPos
            · simp
          nu0_nonneg := le_rfl
          nu1_nonneg := by
            dsimp only [nu1, nu1I]
            split_ifs
            · exact rat_div_nonneg_of_max0 hDenPos
            · simp
          nu2_nonneg := by
            dsimp only [nu2, nu2I]
            split_ifs
            · exact rat_div_nonneg_of_max0 hDenPos
            · simp
          kp_nonneg := by
            dsimp only [kp, kpI]
            split_ifs
            · exact rat_div_nonneg_of_max0 hDenPos
            · simp
          e0Ub_nonneg := he0Props.1
          q0_gate := fun _ => ⟨rfl, rfl⟩
          q1_gate := fun hq => by
            dsimp only [lm1, nu1, lm1I, nu1I]
            change q1Opt = none at hq
            simp [hq]
          q2_gate := fun hq => by
            dsimp only [lm2, nu2, lm2I, nu2I]
            change q2Opt = none at hq
            simp [hq]
          kp_gate := fun hq => by
            dsimp only [kp, kpI]
            change e0CapOpt = none at hq
            simp [hq]
          kp_cap := he0Props.2
          cert := ⟨Or.inl rfl, fun hDom =>
            hSound.face_sound (toNKFaceSpec spShift) (S / r.tolDiv) baseBoundRaw fb hK2 hDom⟩
          bound_le := by
            rw [← hEval]
            push_cast
            rw [add_div]
            have hhi := hShCont.2
            linarith }

/-- **Soundness of `evalShiftedBndOnline`**: constructs `ShiftedBndK2Cert` directly
from `VoronoiK2OnlineUbSound` and `evalShiftedBndOnline r bk = some boundRaw`. -/
noncomputable def evalShiftedBndOnline_sound (hSound : VoronoiK2OnlineUbSound)
    {r : D1OnlineRow} (hDenPos : 0 < r.den)
    {bk : D1BndKey} {boundRaw : Int}
    (hEval : evalShiftedBndOnline r bk = some boundRaw) :
    ShiftedBndK2Cert (r.baseBndSpecRaw bk) (decide (bk.2.1 = .r2c0))
      ((r.muM : ℚ) / (r.den : ℚ))
      (cutToRat (roleLoCut (r.effCuts bk.1.1) bk.1.2))
      (cutToRat (roleHiCut (r.effCuts bk.1.1) bk.1.2))
      (cutToRat (roleLoCut (r.effCuts bk.2.1) bk.2.2))
      (cutToRat (roleHiCut (r.effCuts bk.2.1) bk.2.2))
      boundRaw := by
  unfold evalShiftedBndOnline at hEval
  dsimp only at hEval
  set liOpt := cutToRat (roleLoCut (r.effCuts bk.1.1) bk.1.2)
  set hiOpt := cutToRat (roleHiCut (r.effCuts bk.1.1) bk.1.2)
  set ljOpt := cutToRat (roleLoCut (r.effCuts bk.2.1) bk.2.2)
  set hjOpt := cutToRat (roleHiCut (r.effCuts bk.2.1) bk.2.2)
  set raw := r.lookupBndLag bk
  set gilI : Int := if liOpt.isSome then max 0 raw.gil else 0
  set gihI : Int := if hiOpt.isSome then max 0 raw.gih else 0
  set gjlI : Int := if ljOpt.isSome then max 0 raw.gjl else 0
  set gjhI : Int := if hjOpt.isSome then max 0 raw.gjh else 0
  set gil : ℚ := (gilI : ℚ) / (r.den : ℚ)
  set gih : ℚ := (gihI : ℚ) / (r.den : ℚ)
  set gjl : ℚ := (gjlI : ℚ) / (r.den : ℚ)
  set gjh : ℚ := (gjhI : ℚ) / (r.den : ℚ)
  set spBase := r.baseBndSpecRaw bk
  set spShift : BoundarySpec :=
    ⟨spBase.qNum, spBase.qDen, spBase.L, spBase.pi, spBase.pj, spBase.lx, spBase.le,
     spBase.p1i + gil - gih,
     spBase.p1j - gjl + gjh - (if decide (bk.2.1 = .r2c0) then (r.muM : ℚ) / (r.den : ℚ) * s0Rat / 2 else 0),
     spBase.p2i,
     spBase.p2j + (if decide (bk.2.1 = .r2c0) then (r.muM : ℚ) / (r.den : ℚ) / 4 else 0),
     spBase.wi, spBase.wj, spBase.enforceLo, spBase.cutMult, spBase.lMaxSq⟩
  cases hK2 : NativeKernel.VoronoiK2.evalBoundaryUpperOnline (toNKBoundarySpec spShift) (S / r.tolDiv) with
  | none =>
    rw [hK2] at hEval
    cases hEval
  | some res =>
    rcases res with ⟨baseBoundRaw, fb⟩
    rw [hK2] at hEval
    simp only [Option.some.injEq] at hEval
    have hQ : AtScaleU30 spShift := q30_div_eq_Q0
    have hShCont :
        (FixedIv.add
          (FixedIv.sub
            (FixedIv.add
              (FixedIv.neg (FixedIv.mul (FixedIv.ofRat gil) (FixedIv.ofRat (liOpt.getD 0))))
              (FixedIv.mul (FixedIv.ofRat gih) (FixedIv.ofRat (hiOpt.getD 0))))
            (FixedIv.mul (FixedIv.ofRat gjl) (FixedIv.ofRat (ljOpt.getD 0))))
          (FixedIv.mul (FixedIv.ofRat gjh) (FixedIv.ofRat (hjOpt.getD 0)))).Contains
          (-((gil : ℝ) * ((liOpt.getD 0 : ℚ) : ℝ))
           + (gih : ℝ) * ((hiOpt.getD 0 : ℚ) : ℝ)
           - (gjl : ℝ) * ((ljOpt.getD 0 : ℚ) : ℝ)
           + (gjh : ℝ) * ((hjOpt.getD 0 : ℚ) : ℝ)) := by
      exact FixedIv.add_contains
        (FixedIv.sub_contains
          (FixedIv.add_contains
            (FixedIv.neg_contains
              (FixedIv.mul_contains (FixedIv.ofRat_contains gil)
                (FixedIv.ofRat_contains (liOpt.getD 0))))
            (FixedIv.mul_contains (FixedIv.ofRat_contains gih)
              (FixedIv.ofRat_contains (hiOpt.getD 0))))
          (FixedIv.mul_contains (FixedIv.ofRat_contains gjl)
            (FixedIv.ofRat_contains (ljOpt.getD 0))))
        (FixedIv.mul_contains (FixedIv.ofRat_contains gjh)
          (FixedIv.ofRat_contains (hjOpt.getD 0)))
    refine
      { gil := gil, gih := gih, gjl := gjl, gjh := gjh, baseBoundRaw := baseBoundRaw
        gil_nonneg := by
          dsimp only [gil, gilI]; split_ifs
          · exact rat_div_nonneg_of_max0 hDenPos
          · simp
        gih_nonneg := by
          dsimp only [gih, gihI]; split_ifs
          · exact rat_div_nonneg_of_max0 hDenPos
          · simp
        gjl_nonneg := by
          dsimp only [gjl, gjlI]; split_ifs
          · exact rat_div_nonneg_of_max0 hDenPos
          · simp
        gjh_nonneg := by
          dsimp only [gjh, gjhI]; split_ifs
          · exact rat_div_nonneg_of_max0 hDenPos
          · simp
        li_gate := fun h => by dsimp only [gil, gilI]; change liOpt = none at h; simp [h]
        hi_gate := fun h => by dsimp only [gih, gihI]; change hiOpt = none at h; simp [h]
        lj_gate := fun h => by dsimp only [gjl, gjlI]; change ljOpt = none at h; simp [h]
        hj_gate := fun h => by dsimp only [gjh, gjhI]; change hjOpt = none at h; simp [h]
        hlmax := by norm_num [spBase, D1OnlineRow.baseBndSpecRaw]
        cert := ⟨hQ, fun hDom =>
          hSound.bnd_sound (toNKBoundarySpec spShift) (S / r.tolDiv) baseBoundRaw fb hQ hK2 hDom⟩
        bound_le := by
          rw [← hEval]
          push_cast
          rw [add_div]
          have hhi := hShCont.2
          linarith }

/-! ## Section 4: Per-Row & 40-Row Online Verifiers and Soundness Bridge -/

/-- Pure-`Bool` header, sign, and cut validation for one `D1OnlineRow`. -/
def checkD1OnlineRowHeader (r : D1OnlineRow) : Bool :=
  0 < r.den && 0 < r.denPi && 0 < r.tolDiv &&
  1 ≤ r.B && 1 ≤ r.k &&
  r.B + r.k + 1 ≤ 30 &&
  r.h ≤ r.so && r.so ≤ 2 * r.h && r.h ≤ r.k &&
  (r.gTMode == .all || 0 < r.c1) &&
  (r.c2Mode == .all || r.c2 == 1) &&
  (r.c2Side == .all || r.c2 == 1) &&
  (r.r0Mode == .all || (r.c2Mode == .m00 && r.hasZeroFan && 3 ≤ r.k && r.c2 == 1)) &&
  0 ≤ r.L && 0 ≤ r.muM &&
  (if r.hM == 0 then r.muM == 0 else true) &&
  (if r.hasZeroFan then 0 ≤ r.mu0 else r.mu0 == 0) &&
  (if r.gTMode == .tge3 then 0 ≤ r.muT3 else r.muT3 == 0) &&
  (match r.r0Mode with
   | .all => r.muR0 == 0
   | .eq2 => true
   | .ge3 => 0 ≤ r.muR0) &&
  allBaseRoles.all (fun rb => checkRoleCuts q30Num q30Den (r.effCuts rb))

/-- Pure-`Bool` online verifier for ONE `D1OnlineRow`:
1. Validates header, signs, and all per-role radial cut lists.
2. Enumerates all canonical legal `D1SpecStep`s and deduplicates their faces and boundary pairs.
3. Evaluates EVERY face and EVERY boundary pair online via `NativeKernel.VoronoiK2`.
4. Checks EVERY ring transition via `OneDeepRing.checkD1Transition` and checks strict
   negativity of `OneDeepRing.evalD1ObjectiveIv`. -/
def checkD1OnlineRow (r : D1OnlineRow) : Bool :=
  if hHdr : checkD1OnlineRowHeader r then
    let steps := r.enumLegalSteps
    let faces := dedupList (steps.flatMap D1SpecStep.faceKeys)
    let bnds  := dedupList (steps.flatMap D1SpecStep.bndKeys)
    match mapOptionArray (evalShiftedFaceOnline r) faces,
          mapOptionArray (evalShiftedBndOnline r) bnds with
    | some faceBounds, some bndBounds =>
      have hCuts : ∀ rb : D1BaseOwnerRole, checkRoleCuts q30Num q30Den (r.effCuts rb) = true := by
        unfold checkD1OnlineRowHeader at hHdr
        have hAll : allBaseRoles.all (fun rb => checkRoleCuts q30Num q30Den (r.effCuts rb)) = true := by
          simp only [Bool.and_eq_true] at hHdr
          exact hHdr.2
        intro rb
        have hMem : rb ∈ allBaseRoles := by cases rb <;> simp [allBaseRoles]
        exact List.all_eq_true.mp hAll rb hMem
      let cert0 := r.mkLeafCert faceBounds bndBounds #[]
      let P := r.mkDualParams faces bnds hCuts cert0
      let trans := (steps.map (stepToCheckTrans cert0 P)).toArray
      let cert := r.mkLeafCert faceBounds bndBounds trans
      trans.toList.all (checkD1Transition q30Num q30Den cert) &&
      decide ((evalD1ObjectiveIv cert r.c1 r.c2).hi < 0)
    | _, _ => false
  else false

/-- Pure-`Bool` online verifier for all `40` clean `d = 1` rows from a `CompactStream.Payload`:
1. Decodes the `CompactStream.Payload` into `List D1OnlineRow`.
2. Checks exact `40`-row class coverage against `d1Clean40RowClasses`.
3. Runs `checkD1OnlineRow` (online `VoronoiK2` face + boundary bounds + ring transitions +
   objective `< 0`) on every row. -/
def checkD1Online40RowsPayload (payload : CompactStream.Payload) : Bool :=
  match decodeD1OnlineRowsFromPayload payload with
  | none => false
  | some rows =>
    !rows.isEmpty &&
    d1Clean40RowClasses.all (fun rc => rows.any (fun r => r.rowClass == rc)) &&
    rows.all checkD1OnlineRow

/-! ### Exact Soundness Bridge (`checkD1OnlineRow_sound`, `d1_clean_online_k2_closed`) -/

private theorem q30_check_bounds : (0 : Int) < q30Den ∧ 4 * q30Den < q30Num := by
  decide +kernel

private theorem checkD1RingLeaf_of_header (r : D1OnlineRow)
    (faceBounds bndBounds : Array Int) (trans : Array D1Transition)
    (hHdr : checkD1OnlineRowHeader r = true)
    (hTransAll : trans.toList.all (checkD1Transition q30Num q30Den
      (r.mkLeafCert faceBounds bndBounds trans)) = true)
    (hObjNeg : (evalD1ObjectiveIv (r.mkLeafCert faceBounds bndBounds trans) r.c1 r.c2).hi < 0) :
    checkD1RingLeaf q30Num q30Den (r.mkLeafCert faceBounds bndBounds trans) = true := by
  unfold checkD1OnlineRowHeader at hHdr
  simp only [Bool.and_eq_true] at hHdr
  rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDenPos, hDenPiPos⟩, _⟩, hB1⟩, hk1⟩,
    hSum30⟩, hhSo⟩, hSo2h⟩, hhk⟩, hgTOk⟩, hc2Ok⟩, hsdOk⟩, hr0Ok⟩,
    hLnn⟩, hMuMnn⟩, _⟩, hMu0Sign⟩, hMuT3Sign⟩, hMuR0Sign⟩, _⟩
  unfold checkD1RingLeaf
  dsimp only [D1OnlineRow.mkLeafCert]
  have hq1 : decide ((0 : Int) < q30Den) = true := by decide
  have hq2 : decide (4 * q30Den < q30Num) = true := by decide
  have hSlab : decide ((0 : Int) ≤ S) = true := by decide
  have hObjB : decide ((evalD1ObjectiveIv (r.mkLeafCert faceBounds bndBounds trans) r.c1 r.c2).hi < 0) = true :=
    decide_eq_true hObjNeg
  simp only [D1OnlineRow.so, D1OnlineRow.c1, D1OnlineRow.c2] at hhSo hSo2h hgTOk hc2Ok hsdOk hr0Ok hObjB
  simp only [Bool.and_eq_true]
  tauto

private noncomputable def buildK2OracleCertified (hSound : VoronoiK2OnlineUbSound)
    (r : D1OnlineRow) (faces : Array D1FaceKey) (bnds : Array D1BndKey)
    (faceBounds bndBounds : Array Int) (trans : Array D1Transition)
    (hDenPos : 0 < r.den) (hDenPiPos : 0 < r.denPi)
    (hMuMnn : 0 ≤ r.muM)
    (hMuM0 : (if r.hM == 0 then r.muM == 0 else true) = true)
    (hMu0Sign : (if r.hasZeroFan then decide (0 ≤ r.mu0) else r.mu0 == 0) = true)
    (hMuT3Sign : (if r.gTMode == .tge3 then decide (0 ≤ r.muT3) else r.muT3 == 0) = true)
    (hMuR0Sign : (match r.r0Mode with | .all => r.muR0 == 0 | .eq2 => true | .ge3 => decide (0 ≤ r.muR0)) = true)
    (hCuts : ∀ rb : D1BaseOwnerRole, checkRoleCuts q30Num q30Den (r.effCuts rb) = true)
    (hFacesDef : faces = dedupList (r.enumLegalSteps.flatMap D1SpecStep.faceKeys))
    (hBndsDef : bnds = dedupList (r.enumLegalSteps.flatMap D1SpecStep.bndKeys))
    (hF : mapOptionArray (evalShiftedFaceOnline r) faces = some faceBounds)
    (hB : mapOptionArray (evalShiftedBndOnline r) bnds = some bndBounds)
    (hTrDef : trans = (r.enumLegalSteps.map
      (stepToCheckTrans (r.mkLeafCert faceBounds bndBounds #[])
        (r.mkDualParams faces bnds hCuts (r.mkLeafCert faceBounds bndBounds #[])))).toArray) :
    K2OracleCertified (r.mkLeafCert faceBounds bndBounds trans) := by
  let cert := r.mkLeafCert faceBounds bndBounds trans
  let P := r.mkDualParams faces bnds hCuts cert
  obtain ⟨hFSz, hFEv⟩ := mapOptionArray_spec hF
  obtain ⟨hBSz, hBEv⟩ := mapOptionArray_spec hB
  exact
    { den_pos := hDenPos
      denPi_pos := hDenPiPos
      muM_nonneg := hMuMnn
      mu0_nonneg := fun hz => by
        change r.hasZeroFan = true at hz
        change 0 ≤ r.mu0
        simpa [hz] using hMu0Sign
      muT3_nonneg := fun ht => by
        change r.gTMode = .tge3 at ht
        change 0 ≤ r.muT3
        simpa [ht] using hMuT3Sign
      muR0_nonneg := fun hr => by
        change r.r0Mode = .ge3 at hr
        change 0 ≤ r.muR0
        simpa [hr] using hMuR0Sign
      params := P
      faceCert := fun st hLeg fk hfk => by
        have hStMem : r.normStep st ∈ r.enumLegalSteps :=
          normStep_mem_enumLegalSteps r faces bnds hCuts faceBounds bndBounds trans st hLeg
        have hFkMem : r.normFaceKey fk ∈ faces.toList := by
          rw [hFacesDef]
          refine mem_dedupList (List.mem_flatMap.mpr ⟨r.normStep st, hStMem, ?_⟩)
          rw [normStep_faceKeys]
          exact List.mem_map.mpr ⟨fk, hfk, rfl⟩
        obtain ⟨hIdxLt, hIdxEq⟩ := findIdxIn_spec hFkMem
        set idx := findIdxIn faces (r.normFaceKey fk)
        have hFaceAt : faces[idx]'hIdxLt = r.normFaceKey fk := by
          simpa [Array.getD, hIdxLt] using hIdxEq
        have hIdxFb : idx < faceBounds.size := by omega
        have hEv := hFEv idx hIdxLt hIdxFb
        rw [hFaceAt] at hEv
        have hBoundEq : cert.faceBounds.getD (P.faceIdx fk) 0 = faceBounds[idx]'hIdxFb := by
          change faceBounds.getD idx 0 = faceBounds[idx]'hIdxFb
          simp [Array.getD, hIdxFb]
        rw [hBoundEq]
        have hSh := evalShiftedFaceOnline_sound hSound hDenPos hEv
        rw [baseFaceSpecRaw_norm, faceIsEqm_norm, faceEdgeLowerCut_norm,
          faceEdgeLowerCut_norm, faceEdgeLowerCut_norm, faceE0CapSq_norm] at hSh
        rw [← baseFaceSpecRaw_eq_dual r faces bnds hCuts faceBounds bndBounds trans fk]
        exact hSh
      bndCert := fun st hLeg bk hbk => by
        have hStMem : r.normStep st ∈ r.enumLegalSteps :=
          normStep_mem_enumLegalSteps r faces bnds hCuts faceBounds bndBounds trans st hLeg
        have hBkMem : r.normBndKey bk ∈ bnds.toList := by
          rw [hBndsDef]
          refine mem_dedupList (List.mem_flatMap.mpr ⟨r.normStep st, hStMem, ?_⟩)
          rw [normStep_bndKeys]
          exact List.mem_map.mpr ⟨bk, hbk, rfl⟩
        obtain ⟨hIdxLt, hIdxEq⟩ := findIdxIn_spec hBkMem
        set idx := findIdxIn bnds (r.normBndKey bk)
        have hBndAt : bnds[idx]'hIdxLt = r.normBndKey bk := by
          simpa [Array.getD, hIdxLt] using hIdxEq
        have hIdxBb : idx < bndBounds.size := by omega
        have hEv := hBEv idx hIdxLt hIdxBb
        rw [hBndAt] at hEv
        have hBoundEq : cert.bndBounds.getD (P.bndIdx bk) 0 = bndBounds[idx]'hIdxBb := by
          change bndBounds.getD idx 0 = bndBounds[idx]'hIdxBb
          simp [Array.getD, hIdxBb]
        rw [hBoundEq]
        have hSh := evalShiftedBndOnline_sound hSound hDenPos hEv
        rw [baseBndSpecRaw_norm] at hSh
        have hCutsEq1 : r.effCuts (r.normBndKey bk).1.1 = r.effCuts bk.1.1 := effCuts_normBase r bk.1.1
        have hCutsEq2 : r.effCuts (r.normBndKey bk).2.1 = r.effCuts bk.2.1 := effCuts_normBase r bk.2.1
        have hBin1 : (r.normBndKey bk).1.2 = bk.1.2 := rfl
        have hBin2 : (r.normBndKey bk).2.2 = bk.2.2 := rfl
        rw [hCutsEq1, hCutsEq2, hBin1, hBin2] at hSh
        by_cases hhM0 : r.hM = 0
        · have hMuMZero : r.muM = 0 := by simpa [hhM0] using hMuM0
          have hMuMRat : ((r.muM : ℚ) / (r.den : ℚ)) = 0 := by simp [hMuMZero]
          refine
            { gil := hSh.gil, gih := hSh.gih, gjl := hSh.gjl, gjh := hSh.gjh
              baseBoundRaw := hSh.baseBoundRaw
              gil_nonneg := hSh.gil_nonneg, gih_nonneg := hSh.gih_nonneg
              gjl_nonneg := hSh.gjl_nonneg, gjh_nonneg := hSh.gjh_nonneg
              li_gate := hSh.li_gate, hi_gate := hSh.hi_gate
              lj_gate := hSh.lj_gate, hj_gate := hSh.hj_gate
              hlmax := hSh.hlmax
              cert := by
                have hc := hSh.cert
                have hsp : P.baseBndSpec bk = r.baseBndSpecRaw bk :=
                  (baseBndSpecRaw_eq_dual r faces bnds hCuts faceBounds bndBounds trans bk).symm
                rw [hsp]
                simpa [D1OnlineRow.mkLeafCert, hMuMRat] using hc
              bound_le := hSh.bound_le }
        · have hEqmEq : decide ((r.normBndKey bk).2.1 = .r2c0) = decide (bk.2.1 = .r2c0) := by
            have hne : (r.hM == 0) = false := by
              cases hm : r.hM with
              | zero => exact (hhM0 hm).elim
              | succ _ => rfl
            cases hb : bk.2.1 <;>
              simp [D1OnlineRow.normBndKey, D1OnlineRow.normOwner, D1OnlineRow.normBase, hne, hb]
            split_ifs <;> decide
          rw [hEqmEq] at hSh
          exact hSh
      transComplete := fun st hLeg => by
        have hStMem : r.normStep st ∈ r.enumLegalSteps :=
          normStep_mem_enumLegalSteps r faces bnds hCuts faceBounds bndBounds trans st hLeg
        let cert0 := r.mkLeafCert faceBounds bndBounds #[]
        let P0 := r.mkDualParams faces bnds hCuts cert0
        refine ⟨stepToCheckTrans cert0 P0 (r.normStep st), ?_, ?_⟩
        · change stepToCheckTrans cert0 P0 (r.normStep st) ∈ trans.toList
          rw [hTrDef, List.toList_toArray]
          exact List.mem_map.mpr ⟨r.normStep st, hStMem, rfl⟩
        · have hEqTr : (r.normStep st).toTransition cert P = st.toTransition cert P :=
            normStep_toTransition r faces bnds hCuts cert st
          have hEq0 : stepToCheckTrans cert0 P0 (r.normStep st) =
              stepToCheckTrans cert P (r.normStep st) := rfl
          rw [hEq0, ← hEqTr]
          exact stepToCheckTrans_matches cert P (r.normStep st) }

private theorem checkD1OnlineRow_sound (hSound : VoronoiK2OnlineUbSound)
    {r : D1OnlineRow} (hOk : checkD1OnlineRow r = true) :
    ∃ cert : D1RingLeafCert,
      r.rowClass.matchesCert cert ∧
      checkD1RingLeaf q30Num q30Den cert = true ∧
      Nonempty (K2OracleCertified cert) := by
  unfold checkD1OnlineRow at hOk
  split_ifs at hOk with hHdr
  dsimp only at hOk
  generalize hFacesDef : dedupList (r.enumLegalSteps.flatMap D1SpecStep.faceKeys) = faces at hOk
  generalize hBndsDef : dedupList (r.enumLegalSteps.flatMap D1SpecStep.bndKeys) = bnds at hOk
  cases hF : mapOptionArray (evalShiftedFaceOnline r) faces with
  | none =>
    rw [hF] at hOk
    cases hOk
  | some faceBounds =>
    cases hB : mapOptionArray (evalShiftedBndOnline r) bnds with
    | none =>
      rw [hF, hB] at hOk
      cases hOk
    | some bndBounds =>
      rw [hF, hB] at hOk
      dsimp only at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      rcases hOk with ⟨hTransAll, hObjNeg⟩
      have hHdrCopy := hHdr
      unfold checkD1OnlineRowHeader at hHdrCopy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdrCopy
      rcases hHdrCopy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDenPos, hDenPiPos⟩, _hTolPos⟩, _⟩, _⟩,
        _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
        _⟩, hMuMnn⟩, hMuM0⟩, hMu0Sign⟩, hMuT3Sign⟩, hMuR0Sign⟩, hCutsAll⟩
      have hCuts : ∀ rb : D1BaseOwnerRole, checkRoleCuts q30Num q30Den (r.effCuts rb) = true := by
        intro rb
        exact List.all_eq_true.mp hCutsAll rb (by cases rb <;> simp [allBaseRoles])
      let cert0 := r.mkLeafCert faceBounds bndBounds #[]
      let P0 := r.mkDualParams faces bnds hCuts cert0
      let trans := (r.enumLegalSteps.map (stepToCheckTrans cert0 P0)).toArray
      have hLeafOk : checkD1RingLeaf q30Num q30Den (r.mkLeafCert faceBounds bndBounds trans) = true :=
        checkD1RingLeaf_of_header r faceBounds bndBounds trans hHdr hTransAll hObjNeg
      have hK2 : K2OracleCertified (r.mkLeafCert faceBounds bndBounds trans) :=
        buildK2OracleCertified hSound r faces bnds faceBounds bndBounds trans
          hDenPos hDenPiPos hMuMnn hMuM0 hMu0Sign hMuT3Sign hMuR0Sign hCuts
          hFacesDef.symm hBndsDef.symm hF hB rfl
      exact ⟨r.mkLeafCert faceBounds bndBounds trans,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hLeafOk, ⟨hK2⟩⟩

/-- **Master Online-`VoronoiK2` Clean `d = 1` Closure (`d1_clean_online_k2_closed`)**:
closes ALL of `RegimeD1Clean D` across `B ∈ {15..19}` directly from
`checkD1Online40RowsPayload payload = true` and `VoronoiK2OnlineUbSound`,
with **no `hLeafWire`**, **no precomputed `faceBounds`/`bndBounds`**,
and automatic discharge of `hNoP3` and `B ∈ {15, 16}` (`OB2`). -/
theorem d1_clean_online_k2_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hc2 : doublePocketCount D ≤ 1)
    (hK4Side :
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False)
    (hSound : VoronoiK2OnlineUbSound)
    (payload : CompactStream.Payload)
    (hPay : checkD1Online40RowsPayload payload = true) :
    False := by
  have hNoP3 := fun s hs => (noP3_pureShell_of_cover D hT hR.1 s hs).1
  rcases d1Clean_regime_partition_sharp D hT hR hNoP3 hc2 with
    h1516 | hK4 | ⟨row, hRowMem, hRowMatch⟩
  · exact ob2_one_deep_b15_b16_excluded_of_cover D hT hR.1 hR.2.1 (h1516.imp And.left And.left)
  · exact hK4Side hK4
  · unfold checkD1Online40RowsPayload at hPay
    cases hDec : decodeD1OnlineRowsFromPayload payload with
    | none => simp [hDec] at hPay
    | some rows =>
      simp only [hDec, Bool.and_eq_true, List.all_eq_true] at hPay
      rcases hPay with ⟨⟨_, hCov⟩, hAllOk⟩
      obtain ⟨r, hrMem, hrEq⟩ := List.any_eq_true.mp (hCov row hRowMem)
      have hrcEq : r.rowClass = row := by simpa using hrEq
      have hrOk : checkD1OnlineRow r = true := hAllOk r hrMem
      obtain ⟨cert, hMatchCert, hLeafOk, ⟨hK2⟩⟩ := checkD1OnlineRow_sound hSound hrOk
      rw [hrcEq] at hMatchCert
      have hReal := d1RingRealization_of_k2Oracle_anySlab D hT hR
        (d1Clean_pocketDecomposition D hT hR hNoP3) cert
        (matchesD1Row_of_class hMatchCert hRowMatch) hK2
      exact d1_ring_leaf_sound hLeafOk hReal

/-- Core `B ∈ {17, 18}` specialization of `d1_clean_online_k2_closed` (when `hK4Side`
is dispatched separately). -/
theorem d1_clean_40_rows_core_online_k2_closed
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hc2 : doublePocketCount D ≤ 1)
    (hB : D.B = 17 ∨ D.B = 18)
    (hNot17k9 : D.B = 17 → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≠ 9)
    (hSound : VoronoiK2OnlineUbSound)
    (payload : CompactStream.Payload)
    (hPay : checkD1Online40RowsPayload payload = true) :
    False :=
  d1_clean_online_k2_closed D hT hR hc2 (fun hK4 => by
    rcases hK4 with ⟨h17, hk9⟩ | ⟨h19, _⟩
    · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp
        (show 0 < (DeepSites D).card by
          have hd : (DeepSites D).card = 1 := by
            simpa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_card] using hR.2.1
          omega)
      exact hNot17k9 h17 v0 hv0 (hk9 v0 hv0)
    · rcases hB with h17 | h18 <;> omega) hSound payload hPay

end DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier
