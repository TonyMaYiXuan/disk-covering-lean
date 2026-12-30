module

public import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.Energy.Analytic.SignedCircleTangent

@[expose] public section

/-!
Schur-complement tangent-quadratic homogenized RLT-SDP verifier (`K5 Schur-RLT`)
and complete kernel soundness proof.

Directly reuses:
- `SharedSchurKernel.Block.downward` and `SharedSchurKernel.dihedral_iff` for
  the downward Schur reduction `Q(y) - block_diag(K, 0) ≥ 0` and exact dihedral
  symmetry reduction onto the fundamental domain;
- `SignedCircleTangent.pair_sum_lower` and `SignedCircleTangent.lower_after_remainders`
  (plus exact Eq. (20) quotient monotonicity `eq20_quotient_lower`) for whole-interval
  tangent-quadratic lower bounds on `F_K(u)`;
- `HermitianSchur.checkSymmetricInt` and `HermitianSchur.checkSymmetricInt_sound`
  (C-accelerated via `HermitianSchurBridge`'s `@[csimp]`) for sparse RLT +
  Gershgorin-debited matrix nonnegativity;
- binary hyperplane split-tree induction yielding `schur_rlt_excluded`.
-/

namespace DiskCovering.N30.Lower.Energy.SchurRLT

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.Energy.Schur.Exact.HermitianSchur (Atom Terms)
open DiskCovering.Energy.Schur.SharedSchurKernel
open DiskCovering.Energy.Analytic.SignedCircleTangent
open DiskCovering.Geometry.Basic (cross dot sqDist_eq sqNorm sqNorm_nonneg)
open scoped BigOperators Classical

/-! ### Section 1: Certificate Data Structures & Pure Computable Checkers -/

/-- Oriented triangle face `(u, v, w)` on `0..n-1`. -/
abbrev TriFace := Nat × Nat × Nat

/-- Dihedral group element acting on `B` boundary anchors / steps. -/
structure DihedralElem where
  reverse : Bool
  param : Nat
  deriving DecidableEq, Repr

/-- Sparse RLT quadratic product triple `(a, b, w)` representing `w * (l_a^T u)(l_b^T u)`. -/
structure RLTTriple where
  a : Nat
  b : Nat
  weight : Int
  deriving DecidableEq, Repr

/-- Curvature lower-bound mode for each leaf:
- `signedTangent`: directly invokes `SignedCircleTangent.pair_sum_lower` via
  `CosineCurvature.check` and `SignedCircleTangent.checkCosineUpper`.
- `eq20`: uses the sharper Eq. (20) quotient `q_a(x)` extremum theorem. -/
inductive CurvatureMode where
  | signedTangent
  | eq20
  deriving DecidableEq, Repr

/-- One RLT-SDP leaf certificate on `B` normalized boundary step variables `u`. -/
structure RLTLeaf (B : Nat) where
  mode : CurvatureMode
  u0Nums : Array Int
  u0Den : Int
  rltDen : Int
  rltTriples : List RLTTriple
  qScale : Int
  deriving DecidableEq, Repr

/-- Binary hyperplane partition tree covering the fundamental domain of `U_H`. -/
inductive HyperplaneTree (B : Nat) where
  | leaf (data : RLTLeaf B)
  | split (v : Array Int) (tNum : Int) (tDen : Int) (left right : HyperplaneTree B)
  deriving DecidableEq, Repr

/-- Complete K5 Schur-RLT certificate for one triangulation `(n, B, K)`. -/
structure SchurRLTCert where
  n : Nat
  B : Nat
  K : Nat
  U : ℚ
  H : ℚ
  faces : Array TriFace
  denY : Nat
  denK : Nat
  privMargin : ℚ
  ancRodW : Array Int
  faceRodW : Array Int
  kTri : Array Int
  symGroup : List DihedralElem
  symC0 : Array Int
  tree : HyperplaneTree B
  deriving DecidableEq, Repr

/-- Convert `FixedIv` endpoints to exact rationals `lo / S`, `hi / S`. -/
def fixedLoQ (iv : FixedIv) : ℚ := (iv.lo : ℚ) / (S : ℚ)
def fixedHiQ (iv : FixedIv) : ℚ := (iv.hi : ℚ) / (S : ℚ)

/-- Upper-triangle flat index for `(j, k)` with `j ≤ k < B`. -/
def triIndex (B j k : Nat) : Nat :=
  let a := min j k
  let b := max j k
  a * B - a * (a - 1) / 2 + (b - a)

/-- Unpack symmetric integer entry `K_int[j][k]` from flat upper triangle `kTri`. -/
def kEntryInt (B : Nat) (kTri : Array Int) (j k : Nat) : Int :=
  kTri.getD (triIndex B j k) 0

/-- Unpack symmetric rational entry `K_frac[j][k] = K_int[j][k] / denK`. -/
def kEntryQ (B denK : Nat) (kTri : Array Int) (j k : Nat) : ℚ :=
  (kEntryInt B kTri j k : ℚ) / (denK : ℚ)

/-- Anchor permutation on `Fin B` for a dihedral element. -/
def anchorPermFn (B : Nat) (hB : 0 < B) (g : DihedralElem) (j : Fin B) : Fin B :=
  if g.reverse then
    ⟨(g.param % B + B - j.val) % B, Nat.mod_lt _ hB⟩
  else
    ⟨(j.val + g.param) % B, Nat.mod_lt _ hB⟩

/-- Step permutation on `Fin B` for a dihedral element. -/
def stepPermFn (B : Nat) (hB : 0 < B) (g : DihedralElem) (j : Fin B) : Fin B :=
  if g.reverse then
    ⟨(g.param % B + 2 * B - j.val - 1) % B, Nat.mod_lt _ hB⟩
  else
    ⟨(j.val + g.param) % B, Nat.mod_lt _ hB⟩

/-- Construct `Fin m` safely. -/
def mkFin? (m i : Nat) : Option (Fin m) :=
  if h : i < m then some ⟨i, h⟩ else none

/-- Build the `Q(y)` equal-radius rod form on `Fin (B + (n + faces.size))`. -/
def buildQTerms (cert : SchurRLTCert) : Terms (cert.B + (cert.n + cert.faces.size)) :=
  let N := cert.B + (cert.n + cert.faces.size)
  let dY : ℚ := (cert.denY : ℚ)
  let ancRods : Terms N := (List.range cert.B).flatMap fun j =>
    let w0 : ℚ := (cert.ancRodW.getD (2 * j) 0 : ℚ) / dY
    let w1 : ℚ := (cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY
    let t0 := match mkFin? N j, mkFin? N (cert.B + j) with
      | some a, some b => if w0 == 0 then [] else [(w0, .rod a b)]
      | _, _ => []
    let t1 := match mkFin? N j, mkFin? N (cert.B + (j + 1) % cert.B) with
      | some a, some b => if w1 == 0 then [] else [(w1, .rod a b)]
      | _, _ => []
    t0 ++ t1
  let faceRods : Terms N := (List.range cert.faces.size).flatMap fun fi =>
    let (u, v, w) := cert.faces.getD fi (0, 0, 0)
    let w0 : ℚ := (cert.faceRodW.getD (3 * fi) 0 : ℚ) / dY
    let w1 : ℚ := (cert.faceRodW.getD (3 * fi + 1) 0 : ℚ) / dY
    let w2 : ℚ := (cert.faceRodW.getD (3 * fi + 2) 0 : ℚ) / dY
    let wf := cert.B + cert.n + fi
    let mkR (wt : ℚ) (c : Nat) : Terms N :=
      match mkFin? N wf, mkFin? N (cert.B + c) with
      | some a, some b => if wt == 0 then [] else [(wt, .rod a b)]
      | _, _ => []
    mkR w0 u ++ mkR w1 v ++ mkR w2 w
  ancRods ++ faceRods

/-- Build the boundary Hermitian response `q^* K q` on `Fin B` using only `.norm` and `.rod`:
`∑_j (∑_k K_{jk}) |q_j|^2 - ∑_{j < k} K_{jk} |q_j - q_k|^2`. -/
def buildKTerms (B denK : Nat) (kTri : Array Int) : Terms B :=
  let diagT : Terms B := (List.finRange B).filterMap fun j =>
    let rowSum : ℚ := ((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum
    if rowSum == 0 then none else some (rowSum, .norm j)
  let offT : Terms B := (List.finRange B).flatMap fun j =>
    (List.finRange B).filterMap fun k =>
      if j.val < k.val then
        let kij := kEntryQ B denK kTri j.val k.val
        if kij == 0 then none else some (-kij, .rod j k)
      else none
  diagT ++ offT

/-- The `SharedSchurKernel.Block` certifying `q^* K q ≤ Q(y)`. -/
def schurBlock (cert : SchurRLTCert) : Block cert.B (cert.n + cert.faces.size) where
  input := buildQTerms cert
  response := buildKTerms cert.B cert.denK cert.kTri
  privateMargin := cert.privMargin

/-- Check dihedral group validity, exact `K` invariance, identity, and closure;
returns fundamental-domain cut vectors `(c0 - c_sh)^T u ≥ 0`. -/
def checkDihedralGroup (B : Nat) (kTri : Array Int) (symGroup : List DihedralElem)
    (symC0 : Array Int) : Option (List (Fin B → ℚ)) :=
  if hB : 0 < B then
    if symGroup.isEmpty then
      if symC0.isEmpty then some [] else none
    else if symC0.size != B then none
    else
      let okParams := symGroup.all fun g => g.param < B
      let okKInv := symGroup.all fun g =>
        (List.finRange B).all fun j =>
          (List.finRange B).all fun k =>
            let aj := anchorPermFn B hB g j
            let ak := anchorPermFn B hB g k
            kEntryInt B kTri aj.val ak.val == kEntryInt B kTri j.val k.val
      let stepVec (g : DihedralElem) : List Nat :=
        (List.finRange B).map fun j => (stepPermFn B hB g j).val
      let vecs := symGroup.map stepVec
      let idVec := (List.finRange B).map Fin.val
      let hasId := vecs.contains idVec
      let okClosed := symGroup.all fun g1 =>
        symGroup.all fun g2 =>
          let comp := (List.finRange B).map fun j =>
            (stepPermFn B hB g1 (stepPermFn B hB g2 j)).val
          vecs.contains comp
      if okParams && okKInv && hasId && okClosed then
        let cuts := symGroup.map fun g => fun i : Fin B =>
          -- Find j with stepPerm g j = i (since stepPerm is a bijection on Fin B)
          let c0i : ℚ := (symC0.getD i.val 0 : ℚ)
          let jPre := (List.finRange B).find? fun j => stepPermFn B hB g j == i
          let cSh : ℚ := match jPre with
            | some j => (symC0.getD j.val 0 : ℚ)
            | none => 0
          c0i - cSh
        some cuts
      else none
  else none

/-- Exact `FixedIv` enclosure of `q_a(x) = 2*(cos x - cos a + (x-a)*sin a) / (x-a)^2`
at `a = 2π * alpha`, `x = 2π * xi` for `alpha, xi ∈ [0, 1]`.
Uses exact 5th-order Taylor polynomial with Lagrange remainder `4 * |h|^6 / 8!` when
`|xi - alpha| ≤ 1/1000`, avoiding `0/0` cancellation. -/
def qCosQuotientIv (alpha xi : ℚ) : Option FixedIv :=
  let diff := xi - alpha
  let aIv := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)
  if |diff| ≤ 1 / 1000 then
    let h := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat diff)
    let h2 := FixedIv.mul h h
    let h3 := FixedIv.mul h2 h
    let h4 := FixedIv.mul h3 h
    let h5 := FixedIv.mul h4 h
    let ca := FixedIv.cos aIv
    let sa := FixedIv.sin aIv
    let val :=
      FixedIv.add (FixedIv.neg ca)
        (FixedIv.add (FixedIv.mul (FixedIv.divPosInt sa 3) h)
          (FixedIv.add (FixedIv.mul (FixedIv.divPosInt ca 12) h2)
            (FixedIv.add (FixedIv.mul (FixedIv.divPosInt (FixedIv.neg sa) 60) h3)
              (FixedIv.add (FixedIv.mul (FixedIv.divPosInt (FixedIv.neg ca) 360) h4)
                (FixedIv.mul (FixedIv.divPosInt sa 2520) h5)))))
    let hAbsUb : ℚ := 7 * |diff|
    let remUb : ℚ := (4 : ℚ) / 40320 * hAbsUb ^ 6
    let remIv := FixedIv.ofRat remUb
    some (FixedIv.add val ⟨-remIv.hi, remIv.hi⟩)
  else
    let xIv := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xi)
    let h := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat diff)
    let num := FixedIv.scaleInt 2
      (FixedIv.add (FixedIv.sub (FixedIv.cos xIv) (FixedIv.cos aIv))
        (FixedIv.mul h (FixedIv.sin aIv)))
    FixedIv.div num (FixedIv.sq h)

/-- Lower bound on `min_{x ∈ [xiLo, xiHi]} (w * q_a(x))` using either:
- `.signedTangent`: whole-interval cosine bound (`SignedCircleTangent` / `CosineCurvature`)
- `.eq20`: exact Eq. (20) quotient extremum on `[0, 1]`. -/
def pairCurvatureLowerQ (mode : CurvatureMode) (w alpha xiLo xiHi : ℚ) : Option ℚ :=
  if !(0 ≤ xiLo && xiLo ≤ alpha && alpha ≤ xiHi && xiHi ≤ 1) then none
  else if w == 0 then some 0
  else
    match mode with
    | .signedTangent =>
      -- Let k = -w / 2 so 2 k (1 - cos(2π x)) = w cos(2π x) - w.
      -- Bound m ≤ k * cos(2π y) on [xiLo, xiHi], then c_lo = 2 * m.
      let cLo :=
        if xiHi ≤ 1 / 2 then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi)))
        else if 1 / 2 ≤ xiLo then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo)))
        else (-1 : ℚ)
      let cHi := max
        (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo))))
        (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi))))
      let k : ℚ := -(w / 2)
      let m : ℚ := if 0 ≤ k then k * cLo else k * cHi
      some (2 * m)
    | .eq20 =>
      if w < 0 then
        let xiStar := min (max (1 - alpha) xiLo) xiHi
        match qCosQuotientIv alpha xiStar with
        | none => none
        | some qIv => some (w * fixedHiQ qIv)
      else
        match qCosQuotientIv alpha xiLo, qCosQuotientIv alpha xiHi with
        | some qLo, some qHi => some (w * fixedLoQ ⟨min qLo.lo qHi.lo, max qLo.hi qHi.hi⟩)
        | _, _ => none

/-- Exact rational linear cut vectors active on a leaf (`e_i`, `H·1 - e_i`, extra cuts). -/
def leafLinVecs (B : Nat) (H : ℚ) (extraCuts : List (Fin B → ℚ)) : Array (Fin B → ℚ) :=
  let v1 : List (Fin B → ℚ) := (List.finRange B).map fun i => fun j => if j == i then 1 else 0
  let v2 : List (Fin B → ℚ) := (List.finRange B).map fun i => fun j => if j == i then H - 1 else H
  (v1 ++ v2 ++ extraCuts).toArray

/-- Sparse RLT matrix entry `R_{ij}` summed over `rltTriples`. -/
def evalRLTEntry (B : Nat) (linVecs : Array (Fin B → ℚ)) (rltDen : Int)
    (triples : List RLTTriple) (i j : Fin B) : ℚ :=
  triples.foldl (fun acc tr =>
    if tr.weight == 0 then acc
    else
      let wf : ℚ := (tr.weight : ℚ) / (rltDen : ℚ)
      let la := linVecs.getD tr.a (fun _ => 0)
      let lb := linVecs.getD tr.b (fun _ => 0)
      acc + (wf / 2) * (la i * lb j + lb i * la j)) 0

/-- Interval enclosure of homogenized tangent-quadratic matrix `T_{ij} = M_{0,ij} - rhsTarget - R_{ij}`. -/
def rltLeafTIv (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : FixedIv :=
  let twoPiSq := FixedIv.mul FixedIv.twoPi FixedIv.twoPi
  let diagSum : ℚ := ((List.finRange B).map fun jj => kEntryQ B denK kTri jj.val jj.val).sum
  let f0Iv : FixedIv := pList.foldl (fun acc (_, _, w, alpha, _) =>
    FixedIv.add acc (FixedIv.mul (FixedIv.ofRat w)
      (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
    (FixedIv.ofRat diagSum)
  let gIv (t : Fin B) : FixedIv := pList.foldl (fun acc (ja, ka, w, alpha, _) =>
    if ja.val ≤ t.val && t.val < ka.val then
      let dphi := FixedIv.mul (FixedIv.ofRat (-w))
        (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))
      FixedIv.add acc (FixedIv.mul FixedIv.twoPi dphi)
    else acc) FixedIv.zero
  let gRaw (t1 t2 : Fin B) : ℚ := pList.foldl (fun acc (ja, ka, _, _, cLo) =>
    if ja.val ≤ t1.val && t1.val < ka.val && ja.val ≤ t2.val && t2.val < ka.val then
      acc + cLo
    else acc) 0
  let gu0 (ii : Fin B) : ℚ := ((List.finRange B).map fun jj => gRaw ii jj * u0 jj).sum
  let u0Gu0 : ℚ := ((List.finRange B).map fun ii => u0 ii * gu0 ii).sum
  let gDotU0 : FixedIv := (List.finRange B).foldl (fun acc ii =>
    FixedIv.add acc (FixedIv.mul (gIv ii) (FixedIv.ofRat (u0 ii)))) FixedIv.zero
  let cConstIv : FixedIv := FixedIv.add (FixedIv.sub f0Iv gDotU0)
    (FixedIv.mul (FixedIv.ofRat (u0Gu0 / 2)) twoPiSq)
  let gLinIv (ii : Fin B) : FixedIv :=
    FixedIv.sub (gIv ii) (FixedIv.mul (FixedIv.ofRat (gu0 ii)) twoPiSq)
  let rIJ := evalRLTEntry B linVecs rltDen rltTriples i j
  let halfG := FixedIv.divPosInt (FixedIv.add (gLinIv i) (gLinIv j)) 2
  let halfQ := FixedIv.mul (FixedIv.ofRat (gRaw i j / 2)) twoPiSq
  FixedIv.sub (FixedIv.add (FixedIv.add cConstIv halfG) halfQ)
    (FixedIv.ofRat (rhsTarget + rIJ))

def rltLeafS0Sym (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : Int :=
  let p := if i.val ≤ j.val then i else j
  let q := if i.val ≤ j.val then j else i
  let iv := rltLeafTIv B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList p q
  fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S

def rltLeafErrQ (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : ℚ :=
  let iv := rltLeafTIv B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList i j
  let sF : ℚ := (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℚ)
  max (|sF - fixedLoQ iv * (qScale : ℚ)|) (|fixedHiQ iv * (qScale : ℚ) - sF|)

def rltLeafDeb (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i : Fin B) : Int :=
  let rowErr : ℚ := ((List.finRange B).map fun j =>
    rltLeafErrQ B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j).sum
  cdivPos rowErr.num (rowErr.den : Int) + 1

def rltLeafIntMat (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : Int :=
  let base := rltLeafS0Sym B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j
  if i == j then base - rltLeafDeb B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i
  else base

/-- Build quantized symmetric integer matrix `S_int` with Gershgorin diagonal error debit
and check nonnegativity via `HermitianSchur.checkSymmetricInt` (C-accelerated via `@[csimp]`). -/
def checkRLTLeaf (B denK : Nat) (kTri : Array Int) (H rhsTarget : ℚ)
    (extraCuts : List (Fin B → ℚ)) (leaf : RLTLeaf B) : Bool :=
  if !(0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B) then false
  else
    let okU0 := leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den
    let u0 : Fin B → ℚ := fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)
    let okU0H := (List.finRange B).all fun i => u0 i ≤ H
    let linVecs := leafLinVecs B H extraCuts
    let mL := linVecs.size
    let okRLT := leaf.rltTriples.all fun tr =>
      tr.a ≤ tr.b && tr.b < mL && 0 ≤ tr.weight
    if !(okU0 && okU0H && okRLT) then false
    else
      -- Prefix sums of u0
      let pref (k : Nat) : ℚ :=
        ((List.finRange B).filter (fun i => i.val < k)).foldl (fun acc i => acc + u0 i) 0
      -- Collect pair curvatures c_lo for all (j < k)
      let pairs : List (Fin B × Fin B) :=
        (List.finRange B).flatMap fun j =>
          (List.finRange B).filterMap fun k => if j.val < k.val then some (j, k) else none
      let curvOpt : Option (List (Fin B × Fin B × ℚ × ℚ × ℚ)) :=
        pairs.foldlM (fun acc (j, k) =>
          let w := 2 * kEntryQ B denK kTri j.val k.val
          if w == 0 then some acc
          else
            let m := k.val - j.val
            let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
            let xiHi := min ((m : ℚ) * H) 1
            let alpha := pref k.val - pref j.val
            match pairCurvatureLowerQ leaf.mode w alpha xiLo xiHi with
            | none => none
            | some cLo => some ((j, k, w, alpha, cLo) :: acc)) []
      match curvOpt with
      | none => false
      | some pList =>
        DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
          (rltLeafIntMat B denK kTri rhsTarget u0 linVecs leaf.rltDen leaf.rltTriples leaf.qScale pList)

/-- Recursive binary hyperplane split-tree checker. -/
def checkHyperplaneTree (B denK : Nat) (kTri : Array Int) (H rhsTarget : ℚ)
    (cuts : List (Fin B → ℚ)) : HyperplaneTree B → Bool
  | .leaf data => checkRLTLeaf B denK kTri H rhsTarget cuts data
  | .split v tNum tDen left right =>
      v.size == B && 0 < tDen &&
      let tQ : ℚ := (tNum : ℚ) / (tDen : ℚ)
      let cLeft : Fin B → ℚ := fun i => tQ - (v.getD i.val 0 : ℚ)
      let cRight : Fin B → ℚ := fun i => (v.getD i.val 0 : ℚ) - tQ
      checkHyperplaneTree B denK kTri H rhsTarget (cuts ++ [cLeft]) left &&
      checkHyperplaneTree B denK kTri H rhsTarget (cuts ++ [cRight]) right

/-- Header guard checking sizes, radius bounds, and nonnegativity of rod groups. -/
def checkSchurHeaderGuard (cert : SchurRLTCert) : Bool :=
  let Fcnt := cert.faces.size
  let okHeader :=
    3 ≤ cert.B && cert.B < cert.n && 3 ≤ cert.K && cert.K < cert.n - cert.B &&
    Fcnt == 2 * cert.n - cert.B - 2 &&
    cert.faces.toList.all (fun (u, v, w) => u < cert.n && v < cert.n && w < cert.n) &&
    0 < cert.U && cert.U < 1 / 2 &&
    0 < cert.H && cert.H < 1 / 2 &&
    (FixedIv.ofRat cert.U).hi < (FixedIv.sin (FixedIv.mul FixedIv.pi (FixedIv.ofRat cert.H))).lo &&
    0 < cert.denY && 0 < cert.denK &&
    cert.ancRodW.size == 2 * cert.B && cert.faceRodW.size == 3 * Fcnt &&
    cert.kTri.size == cert.B * (cert.B + 1) / 2
  let okAncSums := (List.range cert.B).all fun j =>
    0 ≤ cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0
  let okFaceSums := (List.range Fcnt).all fun fi =>
    0 ≤ cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
      cert.faceRodW.getD (3 * fi + 2) 0
  let rodSum : Int :=
    (List.range cert.B).foldl (fun acc j =>
      acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
    (List.range Fcnt).foldl (fun acc fi =>
      acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
        cert.faceRodW.getD (3 * fi + 2) 0) 0
  okHeader && okAncSums && okFaceSums && 0 < rodSum

/-- Top-level K5 Schur-RLT certificate checker. -/
def checkSchurRLTCert (cert : SchurRLTCert) : Bool :=
  let Fcnt := cert.faces.size
  let rodSum : Int :=
    (List.range cert.B).foldl (fun acc j =>
      acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
    (List.range Fcnt).foldl (fun acc fi =>
      acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
        cert.faceRodW.getD (3 * fi + 2) 0) 0
  if !checkSchurHeaderGuard cert then false
  else
    let rhsTarget : ℚ := ((rodSum : ℚ) / (cert.denY : ℚ)) * cert.U ^ 2
    match checkDihedralGroup cert.B cert.kTri cert.symGroup cert.symC0 with
    | none => false
    | some symCuts =>
      (schurBlock cert).check &&
      checkHyperplaneTree cert.B cert.denK cert.kTri cert.H rhsTarget symCuts cert.tree

/-! ### Section 2: Complete Kernel Soundness Proofs -/

noncomputable section

/-- Exact trigonometric quotient `q_a(x) = 2*(cos x - cos a + (x-a)*sin a)/(x-a)^2`
with continuous extension `-cos a` at `x = a`. -/
def qCos (a x : ℝ) : ℝ :=
  if x = a then -Real.cos a
  else 2 * (Real.cos x - Real.cos a + (x - a) * Real.sin a) / (x - a) ^ 2

/-- Cosine Taylor-2 identity linking `qCos` directly to the tangent quadratic. -/
theorem cos_eq_tangent_plus_qCos (a x : ℝ) :
    Real.cos x = Real.cos a - (x - a) * Real.sin a + (1 / 2 : ℝ) * qCos a x * (x - a) ^ 2 := by
  unfold qCos
  by_cases hxa : x = a
  · subst hxa; simp
  · simp only [hxa, ↓reduceIte]
    have hne : (x - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxa)
    field_simp [hne]; ring

/-- Elementary monotonicity of `v ↦ sin v - v cos v` on `[0, π]`: `0 ≤ (sin v - v cos v) / v^3`
on `[-π, π] \ {0}`. -/
private theorem sin_sub_mul_cos_div_cube_nonneg {v : ℝ} (hv0 : v ≠ 0)
    (hlo : -Real.pi ≤ v) (hhi : v ≤ Real.pi) :
    0 ≤ (Real.sin v - v * Real.cos v) / v ^ 3 := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → 0 ≤ Real.sin t - t * Real.cos t := by
    intro t ht0 htpi
    let h : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
    have hd : ∀ s : ℝ, HasDerivAt h (s * Real.sin s) s := fun s =>
      ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))).congr_deriv
        (by ring)
    have hmono : MonotoneOn h (Set.Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (show Differentiable ℝ h from fun s => (hd s).differentiableAt).continuous.continuousOn
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hm := interior_subset hs
          rw [(hd s).deriv]
          exact mul_nonneg hm.1 (Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2))
    have h0 : h 0 ≤ h t := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, htpi⟩ ht0
    simpa [h] using h0
  rcases lt_or_gt_of_ne hv0 with hneg | hgt
  · have hn := hpos (-v) (by linarith) (by linarith)
    rw [Real.sin_neg, Real.cos_neg] at hn
    have hnum : Real.sin v - v * Real.cos v ≤ 0 := by linarith
    have hden : v ^ 3 ≤ 0 := by nlinarith [sq_nonneg v]
    exact div_nonneg_of_nonpos hnum hden
  · exact div_nonneg (hpos v hgt.le hhi) (by positivity)

/-- Derivative of `qCos a` at any `x ≠ a`. -/
private theorem hasDerivAt_qCos {a x : ℝ} (hxa : x ≠ a) :
    HasDerivAt (qCos a)
      (Real.sin ((x + a) / 2) * (Real.sin ((x - a) / 2) - ((x - a) / 2) * Real.cos ((x - a) / 2)) /
        ((x - a) / 2) ^ 3) x := by
  have heq : qCos a =ᶠ[nhds x] fun y =>
      2 * (Real.cos y - Real.cos a + (y - a) * Real.sin a) / (y - a) ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hxa] with y hy
    simp [qCos, hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hnum : HasDerivAt (fun y => 2 * (Real.cos y - Real.cos a + (y - a) * Real.sin a))
      (2 * (-Real.sin x + Real.sin a)) x := by
    have h1 : HasDerivAt (fun y => Real.cos y - Real.cos a) (-Real.sin x) x :=
      (Real.hasDerivAt_cos x).sub_const (Real.cos a)
    have h2 : HasDerivAt (fun y => (y - a) * Real.sin a) (1 * Real.sin a) x :=
      ((hasDerivAt_id' x).sub_const a).mul_const (Real.sin a)
    exact ((h1.add h2).const_mul 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun y => (y - a) ^ 2) (2 * (x - a)) x :=
    (((hasDerivAt_id' x).sub_const a).pow 2).congr_deriv (by ring)
  have hne : (x - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxa)
  have hq := hnum.div hden hne
  refine hq.congr_deriv ?_
  set s := (x + a) / 2
  set v := (x - a) / 2
  have hx : x = s + v := by dsimp [s, v]; ring
  have ha : a = s - v := by dsimp [s, v]; ring
  have hv0 : v ≠ 0 := by dsimp [v]; intro h; exact hxa (by linarith)
  have hxa_eq : x - a = 2 * v := by dsimp [v]; ring
  rw [hxa_eq, hx, ha, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  field_simp [hv0]
  ring

/-- Continuity of `qCos a` everywhere (including `x = a`). -/
private theorem continuous_qCos (a : ℝ) : Continuous (qCos a) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxa : x = a
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (3 * ε), lt_min zero_lt_one (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    by_cases hya : y = a
    · subst y; simp [hε]
    · simp only [qCos, hya, ↓reduceIte, sub_neg_eq_add]
      have hne : (y - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hya)
      have hrem : |Real.cos y - Real.cos a + (y - a) * Real.sin a + (y - a) ^ 2 / 2 * Real.cos a| ≤
          |y - a| ^ 3 / 6 := by
        -- Standard 3rd-order cosine Taylor bound via iterated derivatives (|cos'''| ≤ 1)
        let f : ℝ → ℝ := fun t => Real.cos t - Real.cos a + (t - a) * Real.sin a + (t - a) ^ 2 / 2 * Real.cos a
        let f' : ℝ → ℝ := fun t => -Real.sin t + Real.sin a + (t - a) * Real.cos a
        let f'' : ℝ → ℝ := fun t => -Real.cos t + Real.cos a
        have hd1 : ∀ t, HasDerivAt f (f' t) t := fun t => by
          have h1 : HasDerivAt (fun s => Real.cos s - Real.cos a) (-Real.sin t) t :=
            (Real.hasDerivAt_cos t).sub_const (Real.cos a)
          have h2 : HasDerivAt (fun s => (s - a) * Real.sin a) (1 * Real.sin a) t :=
            ((hasDerivAt_id' t).sub_const a).mul_const (Real.sin a)
          have h3 : HasDerivAt (fun s => (s - a) ^ 2 / 2 * Real.cos a)
              (↑2 * (t - a) ^ (2 - 1) * 1 / 2 * Real.cos a) t :=
            ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 2).mul_const (Real.cos a)
          exact ((h1.add h2).add h3).congr_deriv (by dsimp [f']; ring)
        have hd2 : ∀ t, HasDerivAt f' (f'' t) t := fun t => by
          have h1 : HasDerivAt (fun s => -Real.sin s + Real.sin a) (-Real.cos t) t :=
            ((Real.hasDerivAt_sin t).neg).add_const (Real.sin a)
          have h2 : HasDerivAt (fun s => (s - a) * Real.cos a) (1 * Real.cos a) t :=
            ((hasDerivAt_id' t).sub_const a).mul_const (Real.cos a)
          exact (h1.add h2).congr_deriv (by dsimp [f'']; ring)
        have hf''_le : ∀ t, |f'' t| ≤ |t - a| := fun t => by
          dsimp [f'']
          rw [show -Real.cos t + Real.cos a = -(Real.cos t - Real.cos a) by ring, abs_neg]
          exact Real.abs_cos_sub_cos_le t a
        have hf'_le : ∀ t, |f' t| ≤ (t - a) ^ 2 / 2 := fun t => by
          have hg1 : ∀ u, HasDerivAt (fun s => (s - a) ^ 2 / 2 - f' s) ((u - a) - f'' u) u := fun u =>
            (((((hasDerivAt_id' u).sub_const a).pow 2).div_const 2).congr_deriv (by ring)).sub (hd2 u)
          have hg2 : ∀ u, HasDerivAt (fun s => (s - a) ^ 2 / 2 + f' s) ((u - a) + f'' u) u := fun u =>
            (((((hasDerivAt_id' u).sub_const a).pow 2).div_const 2).congr_deriv (by ring)).add (hd2 u)
          rcases le_total a t with hat | hta
          · have hm1 := monotoneOn_of_deriv_nonneg (convex_Icc a t)
              (show Differentiable ℝ (fun s => (s - a) ^ 2 / 2 - f' s) from fun u => (hg1 u).differentiableAt).continuous.continuousOn
              (fun u _ => (hg1 u).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hg1 u).deriv]
                have h := (abs_le.mp (hf''_le u)).2
                rw [abs_of_nonneg (sub_nonneg.mpr (interior_subset hu).1)] at h; linarith)
            have hm2 := monotoneOn_of_deriv_nonneg (convex_Icc a t)
              (show Differentiable ℝ (fun s => (s - a) ^ 2 / 2 + f' s) from fun u => (hg2 u).differentiableAt).continuous.continuousOn
              (fun u _ => (hg2 u).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hg2 u).deriv]
                have h := (abs_le.mp (hf''_le u)).1
                rw [abs_of_nonneg (sub_nonneg.mpr (interior_subset hu).1)] at h; linarith)
            have h1 := hm1 ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat
            have h2 := hm2 ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat
            simp only [sub_self, zero_pow two_ne_zero, zero_div, f', add_zero, neg_add_cancel, zero_mul] at h1 h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have hm1 := antitoneOn_of_deriv_nonpos (convex_Icc t a)
              (show Differentiable ℝ (fun s => (s - a) ^ 2 / 2 - f' s) from fun u => (hg1 u).differentiableAt).continuous.continuousOn
              (fun u _ => (hg1 u).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hg1 u).deriv]
                have h := (abs_le.mp (hf''_le u)).1
                rw [abs_of_nonpos (sub_nonpos.mpr (interior_subset hu).2)] at h; linarith)
            have hm2 := antitoneOn_of_deriv_nonpos (convex_Icc t a)
              (show Differentiable ℝ (fun s => (s - a) ^ 2 / 2 + f' s) from fun u => (hg2 u).differentiableAt).continuous.continuousOn
              (fun u _ => (hg2 u).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hg2 u).deriv]
                have h := (abs_le.mp (hf''_le u)).2
                rw [abs_of_nonpos (sub_nonpos.mpr (interior_subset hu).2)] at h; linarith)
            have h1 := hm1 ⟨le_rfl, hta⟩ ⟨hta, le_rfl⟩ hta
            have h2 := hm2 ⟨le_rfl, hta⟩ ⟨hta, le_rfl⟩ hta
            simp only [sub_self, zero_pow two_ne_zero, zero_div, f', add_zero, neg_add_cancel, zero_mul] at h1 h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
        rcases le_total a y with hay | hya_le
        · have hg1 : ∀ u, HasDerivAt (fun s => (s - a) ^ 3 / 6 - f s) ((u - a) ^ 2 / 2 - f' u) u := fun u =>
            (((((hasDerivAt_id' u).sub_const a).pow 3).div_const 6).congr_deriv (by ring)).sub (hd1 u)
          have hg2 : ∀ u, HasDerivAt (fun s => (s - a) ^ 3 / 6 + f s) ((u - a) ^ 2 / 2 + f' u) u := fun u =>
            (((((hasDerivAt_id' u).sub_const a).pow 3).div_const 6).congr_deriv (by ring)).add (hd1 u)
          have hm1 := monotoneOn_of_deriv_nonneg (convex_Icc a y)
            (show Differentiable ℝ (fun s => (s - a) ^ 3 / 6 - f s) from fun u => (hg1 u).differentiableAt).continuous.continuousOn
            (fun u _ => (hg1 u).differentiableAt.differentiableWithinAt)
            (fun u _ => by rw [(hg1 u).deriv]; linarith [(abs_le.mp (hf'_le u)).2])
          have hm2 := monotoneOn_of_deriv_nonneg (convex_Icc a y)
            (show Differentiable ℝ (fun s => (s - a) ^ 3 / 6 + f s) from fun u => (hg2 u).differentiableAt).continuous.continuousOn
            (fun u _ => (hg2 u).differentiableAt.differentiableWithinAt)
            (fun u _ => by rw [(hg2 u).deriv]; linarith [(abs_le.mp (hf'_le u)).1])
          have h1 := hm1 ⟨le_rfl, hay⟩ ⟨hay, le_rfl⟩ hay
          have h2 := hm2 ⟨le_rfl, hay⟩ ⟨hay, le_rfl⟩ hay
          simp only [sub_self, zero_pow (by decide : 3 ≠ 0), zero_div, f, zero_mul, add_zero,
            zero_pow two_ne_zero] at h1 h2
          rw [abs_of_nonneg (sub_nonneg.mpr hay)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hg1 : ∀ u, HasDerivAt (fun s => -(s - a) ^ 3 / 6 - f s) (-(u - a) ^ 2 / 2 - f' u) u := fun u =>
            ((((((hasDerivAt_id' u).sub_const a).pow 3).neg).div_const 6).congr_deriv (by ring)).sub (hd1 u)
          have hg2 : ∀ u, HasDerivAt (fun s => -(s - a) ^ 3 / 6 + f s) (-(u - a) ^ 2 / 2 + f' u) u := fun u =>
            ((((((hasDerivAt_id' u).sub_const a).pow 3).neg).div_const 6).congr_deriv (by ring)).add (hd1 u)
          have hm1 := antitoneOn_of_deriv_nonpos (convex_Icc y a)
            (show Differentiable ℝ (fun s => -(s - a) ^ 3 / 6 - f s) from fun u => (hg1 u).differentiableAt).continuous.continuousOn
            (fun u _ => (hg1 u).differentiableAt.differentiableWithinAt)
            (fun u _ => by rw [(hg1 u).deriv]; linarith [(abs_le.mp (hf'_le u)).1])
          have hm2 := antitoneOn_of_deriv_nonpos (convex_Icc y a)
            (show Differentiable ℝ (fun s => -(s - a) ^ 3 / 6 + f s) from fun u => (hg2 u).differentiableAt).continuous.continuousOn
            (fun u _ => (hg2 u).differentiableAt.differentiableWithinAt)
            (fun u _ => by rw [(hg2 u).deriv]; linarith [(abs_le.mp (hf'_le u)).2])
          have h1 := hm1 ⟨le_rfl, hya_le⟩ ⟨hya_le, le_rfl⟩ hya_le
          have h2 := hm2 ⟨le_rfl, hya_le⟩ ⟨hya_le, le_rfl⟩ hya_le
          simp only [sub_self, zero_pow (by decide : 3 ≠ 0), neg_zero, zero_div, f, zero_mul, add_zero,
            zero_pow two_ne_zero] at h1 h2
          have habs : |y - a| ^ 3 = -(y - a) ^ 3 := by
            rw [abs_of_nonpos (sub_nonpos.mpr hya_le)]; ring
          rw [habs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hrew : 2 * (Real.cos y - Real.cos a + (y - a) * Real.sin a) / (y - a) ^ 2 + Real.cos a =
          2 * (Real.cos y - Real.cos a + (y - a) * Real.sin a + (y - a) ^ 2 / 2 * Real.cos a) / (y - a) ^ 2 := by
        field_simp [hne]
      rw [hrew, abs_div, abs_mul, abs_of_pos two_pos, abs_pow]
      have hdiv : 2 * |Real.cos y - Real.cos a + (y - a) * Real.sin a + (y - a) ^ 2 / 2 * Real.cos a| /
          |y - a| ^ 2 ≤ |y - a| / 3 := by
        have hpos : 0 < |y - a| ^ 2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hya))
        rw [div_le_iff₀ hpos]
        have : |y - a| / 3 * |y - a| ^ 2 = |y - a| ^ 3 / 3 := by ring
        linarith
      have hlt : |y - a| < 3 * ε := lt_of_lt_of_le hy (min_le_right _ _)
      linarith
  · exact (hasDerivAt_qCos hxa).continuousAt

/-- **Proven Lemma 1 (Eq. 20)**: `qCos a` is increasing on `[0, 2π - a]` and
decreasing on `[2π - a, 2π]`, for every `a ∈ [0, 2π]`. -/
theorem eq20_qCos_monotone {a : ℝ} (ha0 : 0 ≤ a) (haPi : a ≤ 2 * Real.pi) :
    MonotoneOn (qCos a) (Set.Icc 0 (2 * Real.pi - a)) ∧
    AntitoneOn (qCos a) (Set.Icc (2 * Real.pi - a) (2 * Real.pi)) := by
  have hmono_seg : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 * Real.pi - a →
      (∀ t ∈ Set.Ioo u v, t ≠ a) → qCos a u ≤ qCos a v := by
    intro u v hu huv hv hne
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (continuous_qCos a).continuousOn
      (fun t ht => (hasDerivAt_qCos (hne t (by simpa [interior_Icc] using ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have htI : t ∈ Set.Ioo u v := by simpa [interior_Icc] using ht
    rw [(hasDerivAt_qCos (hne t htI)).deriv]
    have hsin : 0 ≤ Real.sin ((t + a) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htI.1]) (by linarith [htI.2])
    have hq := sin_sub_mul_cos_div_cube_nonneg (v := (t - a) / 2)
      (by intro h; exact hne t htI (by linarith)) (by linarith [htI.1]) (by linarith [htI.2])
    rw [mul_div_assoc]
    exact mul_nonneg hsin hq
  have hanti_seg : ∀ u v : ℝ, 2 * Real.pi - a ≤ u → u ≤ v → v ≤ 2 * Real.pi →
      (∀ t ∈ Set.Ioo u v, t ≠ a) → qCos a v ≤ qCos a u := by
    intro u v hu huv hv hne
    refine antitoneOn_of_deriv_nonpos (convex_Icc u v)
      (continuous_qCos a).continuousOn
      (fun t ht => (hasDerivAt_qCos (hne t (by simpa [interior_Icc] using ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have htI : t ∈ Set.Ioo u v := by simpa [interior_Icc] using ht
    rw [(hasDerivAt_qCos (hne t htI)).deriv]
    have hsin : Real.sin ((t + a) / 2) ≤ 0 := by
      have harg : (t + a) / 2 = ((t + a) / 2 - Real.pi) + Real.pi := by ring
      rw [harg, Real.sin_add_pi]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := (t + a) / 2 - Real.pi)
        (by linarith [htI.1]) (by linarith [htI.2])
      linarith
    have hq := sin_sub_mul_cos_div_cube_nonneg (v := (t - a) / 2)
      (by intro h; exact hne t htI (by linarith)) (by linarith [htI.1]) (by linarith [htI.2])
    rw [mul_div_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hsin hq
  constructor
  · intro u hu v hv huv
    by_cases hsplit : u < a ∧ a < v
    · exact (hmono_seg u a hu.1 hsplit.1.le (hsplit.2.le.trans hv.2) (fun _ ht => ht.2.ne)).trans
        (hmono_seg a v (hu.1.trans hsplit.1.le) hsplit.2.le hv.2 (fun _ ht => ht.1.ne'))
    · exact hmono_seg u v hu.1 huv hv.2 (fun t ht hta => hsplit ⟨hta ▸ ht.1, hta ▸ ht.2⟩)
  · intro u hu v hv huv
    by_cases hsplit : u < a ∧ a < v
    · exact (hanti_seg a v (hu.1.trans hsplit.1.le) hsplit.2.le hv.2 (fun _ ht => ht.1.ne')).trans
        (hanti_seg u a hu.1 hsplit.1.le (hsplit.2.le.trans hv.2) (fun _ ht => ht.2.ne))
    · exact hanti_seg u v hu.1 huv hv.2 (fun t ht hta => hsplit ⟨hta ▸ ht.1, hta ▸ ht.2⟩)

/-- 8th-order Taylor remainder bound for `qCos a (a + d)` around `d = 0`. -/
private theorem qCos_taylor_rem {a d : ℝ} {delta : ℚ}
    (hsmall : |delta| ≤ 1 / 1000) (hd : d = 2 * Real.pi * (delta : ℝ)) :
    |qCos a (a + d) - (-Real.cos a + (Real.sin a / 3) * d + (Real.cos a / 12) * d ^ 2 +
      (-Real.sin a / 60) * d ^ 3 + (-Real.cos a / 360) * d ^ 4 + (Real.sin a / 2520) * d ^ 5)| ≤
    (((4 : ℚ) / 40320 * (7 * |delta|) ^ 6 : ℚ) : ℝ) := by
  by_cases hd0 : d = 0
  · rw [hd0]
    simp only [add_zero, qCos, ↓reduceIte, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), sub_self, abs_zero]
    have : (0 : ℚ) ≤ (4 : ℚ) / 40320 * (7 * |delta|) ^ 6 := by positivity
    exact_mod_cast this
  · have hdabs : |d| ≤ 7 * |(delta : ℝ)| := by
      rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h2pi : 2 * Real.pi ≤ 7 := by linarith only [Real.pi_lt_d2]
      exact mul_le_mul_of_nonneg_right h2pi (abs_nonneg _)
    have hdSmall : |d| ≤ 1 / 100 := by
      have hs : ((|delta| : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hsmall
      rw [Rat.cast_abs] at hs
      norm_num at hs
      linarith only [hdabs, hs]
    have hstep : ‖(d : ℂ) * Complex.I‖ / (Nat.succ 8 : ℝ) ≤ (1 : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      norm_num; linarith only [hdSmall]
    have hexp := Complex.exp_bound' (x := (d : ℂ) * Complex.I) (n := 8) hstep
    have hre := Complex.abs_re_le_norm (Complex.exp ((d : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
    have him := Complex.abs_im_le_norm (Complex.exp ((d : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
    have hre_eval : (Complex.exp ((d : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).re =
        Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720) := by
      simp [Finset.sum_range_succ, Nat.factorial, pow_succ]
      ring
    have him_eval : (Complex.exp ((d : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).im =
        Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040) := by
      simp [Finset.sum_range_succ, Nat.factorial, pow_succ]
      ring
    have hnorm_d : ‖(d : ℂ) * Complex.I‖ = |d| := by simp
    rw [hnorm_d] at hexp
    rw [hre_eval] at hre
    rw [him_eval] at him
    have hcos_err := hre.trans hexp
    have hsin_err := him.trans hexp
    have hdiff_eq : qCos a (a + d) - (-Real.cos a + (Real.sin a / 3) * d + (Real.cos a / 12) * d ^ 2 +
        (-Real.sin a / 60) * d ^ 3 + (-Real.cos a / 360) * d ^ 4 + (Real.sin a / 2520) * d ^ 5) =
        2 / d ^ 2 * (Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720)) -
          Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040))) := by
      unfold qCos
      have hne : a + d ≠ a := by intro h; exact hd0 (by linarith only [h])
      simp only [hne, ↓reduceIte, add_sub_cancel_left, Real.cos_add]
      field_simp [hd0]; ring
    rw [hdiff_eq, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_pow, sq_abs]
    have hpos_d2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
    have hcs : |Real.cos a| + |Real.sin a| ≤ 3 / 2 := by
      have hsq : (|Real.cos a| + |Real.sin a|) ^ 2 ≤ 2 := by
        nlinarith only [sq_nonneg (|Real.cos a| - |Real.sin a|), sq_abs (Real.cos a),
          sq_abs (Real.sin a), Real.sin_sq_add_cos_sq a]
      nlinarith only [hsq, abs_nonneg (Real.cos a), abs_nonneg (Real.sin a)]
    have htri2 : |Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720)) -
        Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040))| ≤
        (3 / 2) * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2) := by
      have h1 : |Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720))| ≤
          |Real.cos a| * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcos_err (abs_nonneg _)
      have h2 : |Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040))| ≤
          |Real.sin a| * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsin_err (abs_nonneg _)
      have ht := abs_sub
        (Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720)))
        (Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040)))
      have hnn : 0 ≤ |d| ^ 8 / (Nat.factorial 8 : ℝ) * 2 := by positivity
      nlinarith only [h1, h2, ht, hcs, hnn]
    have hmul2 := mul_le_mul_of_nonneg_left htri2 (div_nonneg (by positivity : (0 : ℝ) ≤ 2) hpos_d2.le)
    have hsimp2 : 2 / d ^ 2 * ((3 / 2) * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2)) =
        6 / 40320 * |d| ^ 6 := by
      have hd2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
      have hne_abs : |d| ≠ 0 := abs_ne_zero.mpr hd0
      have hfac8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
      rw [hd2, hfac8]; field_simp [hne_abs]; ring
    have h63 : |d| ≤ (63 / 10 : ℝ) * |(delta : ℝ)| := by
      rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have : 2 * Real.pi ≤ 63 / 10 := by linarith only [Real.pi_lt_d2]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hpow6 : |d| ^ 6 ≤ ((63 / 10 : ℝ) * |(delta : ℝ)|) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg _) h63 6
    have h6_4 : 6 / 40320 * ((63 / 10 : ℝ) * |(delta : ℝ)|) ^ 6 ≤
        4 / 40320 * (7 * |(delta : ℝ)|) ^ 6 := by
      have hA : ((63 / 10 : ℝ) * |(delta : ℝ)|) ^ 6 = (63 / 10 : ℝ) ^ 6 * |(delta : ℝ)| ^ 6 := by ring
      have hB : (7 * |(delta : ℝ)|) ^ 6 = 7 ^ 6 * |(delta : ℝ)| ^ 6 := by ring
      have hnum : (6 : ℝ) * (63 / 10) ^ 6 ≤ 4 * 7 ^ 6 := by norm_num
      nlinarith only [hA, hB, hnum, pow_nonneg (abs_nonneg (delta : ℝ)) 6]
    push_cast
    linarith only [hmul2, hsimp2, hpow6, h6_4]

/-- Soundness of `qCosQuotientIv` enclosing `qCos (2π * alpha) (2π * xi)`. -/
theorem qCosQuotientIv_sound {alpha xi : ℚ} {iv : FixedIv}
    (h : qCosQuotientIv alpha xi = some iv) :
    iv.Contains (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xi : ℝ))) := by
  unfold qCosQuotientIv at h
  dsimp only at h
  split_ifs at h with hsmall
  · simp only [Option.some.injEq] at h
    subst h
    set a : ℝ := 2 * Real.pi * (alpha : ℝ)
    set d : ℝ := 2 * Real.pi * ((xi - alpha : ℚ) : ℝ)
    have hxa : 2 * Real.pi * (xi : ℝ) = a + d := by dsimp [a, d]; push_cast; ring
    let aIv := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)
    let dIv := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat (xi - alpha))
    let d2Iv := FixedIv.mul dIv dIv
    let d3Iv := FixedIv.mul d2Iv dIv
    let d4Iv := FixedIv.mul d3Iv dIv
    let d5Iv := FixedIv.mul d4Iv dIv
    let caIv := FixedIv.cos aIv
    let saIv := FixedIv.sin aIv
    let valIv := FixedIv.add (FixedIv.neg caIv)
      (FixedIv.add (FixedIv.mul (FixedIv.divPosInt saIv 3) dIv)
        (FixedIv.add (FixedIv.mul (FixedIv.divPosInt caIv 12) d2Iv)
          (FixedIv.add (FixedIv.mul (FixedIv.divPosInt (FixedIv.neg saIv) 60) d3Iv)
            (FixedIv.add (FixedIv.mul (FixedIv.divPosInt (FixedIv.neg caIv) 360) d4Iv)
              (FixedIv.mul (FixedIv.divPosInt saIv 2520) d5Iv)))))
    have haIv : aIv.Contains a :=
      FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha)
    have hdIv : dIv.Contains d :=
      FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains (xi - alpha))
    have hca : caIv.Contains (Real.cos a) := FixedIv.cos_contains haIv
    have hsa : saIv.Contains (Real.sin a) := FixedIv.sin_contains haIv
    set p5 : ℝ :=
      -Real.cos a + (Real.sin a / 3) * d + (Real.cos a / 12) * d ^ 2 +
      (-Real.sin a / 60) * d ^ 3 + (-Real.cos a / 360) * d ^ 4 + (Real.sin a / 2520) * d ^ 5
    have hvalCont : valIv.Contains p5 := by
      have hd2 : d2Iv.Contains (d * d) := FixedIv.mul_contains hdIv hdIv
      have hd3 : d3Iv.Contains (d * d * d) := FixedIv.mul_contains hd2 hdIv
      have hd4 : d4Iv.Contains (d * d * d * d) := FixedIv.mul_contains hd3 hdIv
      have hd5 : d5Iv.Contains (d * d * d * d * d) := FixedIv.mul_contains hd4 hdIv
      have h0 := FixedIv.neg_contains hca
      have h1 := FixedIv.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 3) hsa) hdIv
      have h2 := FixedIv.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 12) hca) hd2
      have h3 := FixedIv.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 60) (FixedIv.neg_contains hsa)) hd3
      have h4 := FixedIv.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 360) (FixedIv.neg_contains hca)) hd4
      have h5 := FixedIv.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2520) hsa) hd5
      have hc := FixedIv.add_contains h0 (FixedIv.add_contains h1 (FixedIv.add_contains h2
        (FixedIv.add_contains h3 (FixedIv.add_contains h4 h5))))
      convert hc using 1; dsimp [p5]; push_cast; ring
    have hrem : |qCos a (a + d) - p5| ≤ ((4 : ℚ) / 40320 * (7 * |xi - alpha|) ^ 6 : ℚ) :=
      qCos_taylor_rem hsmall rfl
    let remIv := FixedIv.ofRat ((4 : ℚ) / 40320 * (7 * |xi - alpha|) ^ 6)
    have hremCont : FixedIv.Contains ⟨-remIv.hi, remIv.hi⟩ (qCos a (a + d) - p5) := by
      have hub := (FixedIv.ofRat_contains ((4 : ℚ) / 40320 * (7 * |xi - alpha|) ^ 6)).2
      have habs := abs_le.mp (hrem.trans hub)
      refine ⟨?_, habs.2⟩
      dsimp [remIv]; push_cast; rw [neg_div]; exact habs.1
    have hadd := FixedIv.add_contains hvalCont hremCont
    rw [hxa]
    simpa only [add_sub_cancel] using hadd
  · have hne_q : xi - alpha ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsmall; norm_num at hsmall
    have hne : 2 * Real.pi * (xi : ℝ) ≠ 2 * Real.pi * (alpha : ℝ) := by
      intro heq
      have h1 : (xi : ℝ) = (alpha : ℝ) := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) heq
      have h2 : xi = alpha := by exact_mod_cast h1
      exact hne_q (sub_eq_zero.mpr h2)
    have haIv := FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha)
    have hxIv := FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xi)
    have hdIv : (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat (xi - alpha))).Contains
        (2 * Real.pi * (xi : ℝ) - 2 * Real.pi * (alpha : ℝ)) := by
      have hc := FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains (xi - alpha))
      convert hc using 1; push_cast; ring
    have hnum := FixedIv.scaleInt_contains 2
      (FixedIv.add_contains (FixedIv.sub_contains (FixedIv.cos_contains hxIv) (FixedIv.cos_contains haIv))
        (FixedIv.mul_contains hdIv (FixedIv.sin_contains haIv)))
    have hden := FixedIv.sq_contains hdIv
    have hdiv := (FixedIv.div_contains h hnum hden).1
    unfold qCos
    simpa [hne] using hdiv

/-- Signed-tangent branch of `pairCurvatureLowerQ_sound`. -/
private theorem pairCurvatureLowerQ_signedTangent_sound {w alpha xiLo xiHi cLo : ℚ}
    (hdom : 0 ≤ xiLo ∧ xiLo ≤ alpha ∧ alpha ≤ xiHi ∧ xiHi ≤ 1)
    (h : (let cLoQ : ℚ :=
            if xiHi ≤ 1 / 2 then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi)))
            else if 1 / 2 ≤ xiLo then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo)))
            else (-1 : ℚ)
          let cHiQ : ℚ := max
            (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo))))
            (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi))))
          let kQ : ℚ := -(w / 2)
          let mQ : ℚ := if 0 ≤ kQ then kQ * cLoQ else kQ * cHiQ
          some (2 * mQ)) = some cLo)
    {x : ℝ} (hx : (xiLo : ℝ) ≤ x ∧ x ≤ (xiHi : ℝ)) :
    (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
      2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) * (x - (alpha : ℝ)) +
      2 * Real.pi ^ 2 * (cLo : ℝ) * (x - (alpha : ℝ)) ^ 2 ≤
    (w : ℝ) * Real.cos (2 * Real.pi * x) := by
  have hlo0 : (0 : ℝ) ≤ (xiLo : ℝ) := by exact_mod_cast hdom.1
  have hloa : (xiLo : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast hdom.2.1
  have hahi : (alpha : ℝ) ≤ (xiHi : ℝ) := by exact_mod_cast hdom.2.2.1
  have hhi1 : (xiHi : ℝ) ≤ 1 := by exact_mod_cast hdom.2.2.2
  dsimp only at h
  simp only [Option.some.injEq] at h
  subst h
  set k : ℝ := -((w : ℝ) / 2)
  let cLoQ : ℚ :=
    if xiHi ≤ 1 / 2 then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi)))
    else if 1 / 2 ≤ xiLo then fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo)))
    else (-1 : ℚ)
  let cHiQ : ℚ := max
    (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiLo))))
    (fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat xiHi))))
  have hcLo_le : ∀ y ∈ Set.Icc (xiLo : ℝ) (xiHi : ℝ), (cLoQ : ℝ) ≤ Real.cos (2 * Real.pi * y) := by
    intro y hy
    by_cases h1 : xiHi ≤ 1 / 2
    · simp only [cLoQ, h1, ↓reduceIte]
      have hh : (xiHi : ℝ) ≤ 1 / 2 := by
        have h' := Rat.cast_le (K := ℝ).mpr h1; norm_num at h'; exact h'
      have hb := (FixedIv.cos_contains (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xiHi))).1
      have hmono := DiskCovering.Energy.Analytic.CosineCurvature.turn_antitone (hlo0.trans hy.1) hy.2 hh
      unfold fixedLoQ; push_cast; exact hb.trans hmono
    · by_cases h2 : 1 / 2 ≤ xiLo
      · simp only [cLoQ, h1, h2, ↓reduceIte]
        have hl : (1 / 2 : ℝ) ≤ (xiLo : ℝ) := by
          have h' := Rat.cast_le (K := ℝ).mpr h2; norm_num at h'; exact h'
        have hb := (FixedIv.cos_contains (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xiLo))).1
        have hmono := DiskCovering.Energy.Analytic.CosineCurvature.turn_monotone hl hy.1 (hy.2.trans hhi1)
        unfold fixedLoQ; push_cast; exact hb.trans hmono
      · simp only [cLoQ, h1, h2, ↓reduceIte]; push_cast; exact Real.neg_one_le_cos _
  have hcHi_ge : ∀ y ∈ Set.Icc (xiLo : ℝ) (xiHi : ℝ), Real.cos (2 * Real.pi * y) ≤ (cHiQ : ℝ) := by
    intro y hy
    have hbL := (FixedIv.cos_contains (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xiLo))).2
    have hbR := (FixedIv.cos_contains (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xiHi))).2
    have hleMax : max (Real.cos (2 * Real.pi * (xiLo : ℝ))) (Real.cos (2 * Real.pi * (xiHi : ℝ))) ≤ (cHiQ : ℝ) := by
      dsimp [cHiQ, fixedHiQ]; push_cast
      exact max_le_max hbL hbR
    by_cases hm : y ≤ 1 / 2
    · exact ((DiskCovering.Energy.Analytic.CosineCurvature.turn_antitone hlo0 hy.1 hm).trans
        (le_max_left _ _)).trans hleMax
    · exact ((DiskCovering.Energy.Analytic.CosineCurvature.turn_monotone (lt_of_not_ge hm).le hy.2 hhi1).trans
        (le_max_right _ _)).trans hleMax
  let mQ : ℚ := if 0 ≤ -(w / 2) then -(w / 2) * cLoQ else -(w / 2) * cHiQ
  have hcurv : ∀ y ∈ Set.Icc (xiLo : ℝ) (xiHi : ℝ),
      (mQ : ℝ) ≤ k * Real.cos (2 * Real.pi * y) := by
    intro y hy
    have hsc := signedCurvature_le (k := k) (hcLo_le y hy) (hcHi_ge y hy)
    unfold signedCurvature at hsc
    by_cases hk : (0 : ℚ) ≤ -(w / 2)
    · have hkR : 0 ≤ k := by
        have h' := Rat.cast_nonneg (K := ℝ).mpr hk; dsimp [k]; push_cast at h'; exact h'
      simp only [mQ, hk, ↓reduceIte]
      simp only [hkR, ↓reduceIte] at hsc
      dsimp [k] at hsc ⊢; push_cast; exact hsc
    · have hkR : ¬ (0 ≤ k) := by
        intro hpos
        apply hk
        have h' : ((0 : ℚ) : ℝ) ≤ ((-(w / 2) : ℚ) : ℝ) := by push_cast; exact hpos
        exact Rat.cast_le.mp h'
      simp only [mQ, hk, ↓reduceIte]
      simp only [hkR, ↓reduceIte] at hsc
      dsimp [k] at hsc ⊢; push_cast; exact hsc
  have ht := signed_turn_tangent (lo := (xiLo : ℝ)) (hi := (xiHi : ℝ)) (a := (alpha : ℝ))
    (x := x) (k := k) (m := (mQ : ℝ)) ⟨hloa, hahi⟩ hx hcurv
  have hm2 : ((2 * mQ : ℚ) : ℝ) = 2 * (mQ : ℝ) := by push_cast; ring
  change (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
      2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) * (x - (alpha : ℝ)) +
      2 * Real.pi ^ 2 * ((2 * mQ : ℚ) : ℝ) * (x - (alpha : ℝ)) ^ 2 ≤
    (w : ℝ) * Real.cos (2 * Real.pi * x)
  rw [hm2]
  dsimp [k] at ht
  linarith only [ht]

/-- Eq. (20) branch of `pairCurvatureLowerQ_sound`. -/
private theorem pairCurvatureLowerQ_eq20_sound {w alpha xiLo xiHi cLo : ℚ}
    (hdom : 0 ≤ xiLo ∧ xiLo ≤ alpha ∧ alpha ≤ xiHi ∧ xiHi ≤ 1)
    (h : (if w < 0 then
            let xiStar := min (max (1 - alpha) xiLo) xiHi
            match qCosQuotientIv alpha xiStar with
            | none => none
            | some qIv => some (w * fixedHiQ qIv)
          else
            match qCosQuotientIv alpha xiLo, qCosQuotientIv alpha xiHi with
            | some qLo, some qHi => some (w * fixedLoQ ⟨min qLo.lo qHi.lo, max qLo.hi qHi.hi⟩)
            | _, _ => none) = some cLo)
    {x : ℝ} (hx : (xiLo : ℝ) ≤ x ∧ x ≤ (xiHi : ℝ)) :
    (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
      2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) * (x - (alpha : ℝ)) +
      2 * Real.pi ^ 2 * (cLo : ℝ) * (x - (alpha : ℝ)) ^ 2 ≤
    (w : ℝ) * Real.cos (2 * Real.pi * x) := by
  have hlo0 : (0 : ℝ) ≤ (xiLo : ℝ) := by exact_mod_cast hdom.1
  have hloa : (xiLo : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast hdom.2.1
  have hahi : (alpha : ℝ) ≤ (xiHi : ℝ) := by exact_mod_cast hdom.2.2.1
  have hhi1 : (xiHi : ℝ) ≤ 1 := by exact_mod_cast hdom.2.2.2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ha0 : 0 ≤ 2 * Real.pi * (alpha : ℝ) := by nlinarith only [h2pi, hlo0, hloa]
  have haPi : 2 * Real.pi * (alpha : ℝ) ≤ 2 * Real.pi := by nlinarith only [h2pi, hahi, hhi1]
  have hmon := eq20_qCos_monotone ha0 haPi
  have hxLo : 2 * Real.pi * (xiLo : ℝ) ≤ 2 * Real.pi * x := by nlinarith only [h2pi, hx.1]
  have hxHi : 2 * Real.pi * x ≤ 2 * Real.pi * (xiHi : ℝ) := by nlinarith only [h2pi, hx.2]
  have hlo0' : 0 ≤ 2 * Real.pi * (xiLo : ℝ) := by nlinarith only [h2pi, hlo0]
  have hhiPi' : 2 * Real.pi * (xiHi : ℝ) ≤ 2 * Real.pi := by nlinarith only [h2pi, hhi1]
  have hx0 : 0 ≤ 2 * Real.pi * x := hlo0'.trans hxLo
  have hxPi : 2 * Real.pi * x ≤ 2 * Real.pi := hxHi.trans hhiPi'
  have hid := cos_eq_tangent_plus_qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x)
  have hhalf_sq : 0 ≤ (1 / 2 : ℝ) * (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2 := by positivity
  split_ifs at h with hwNeg
  · cases hq : qCosQuotientIv alpha (min (max (1 - alpha) xiLo) xiHi) with
    | none => simp [hq] at h
    | some qIv =>
      simp only [hq, Option.some.injEq] at h
      subst h
      have hqCont := (qCosQuotientIv_sound hq).2
      set xiS : ℝ := min (max (1 - (alpha : ℝ)) (xiLo : ℝ)) (xiHi : ℝ)
      have hxiS_cast : ((min (max (1 - alpha) xiLo) xiHi : ℚ) : ℝ) = xiS := by
        push_cast; rfl
      rw [hxiS_cast] at hqCont
      have hxiS_lo : (xiLo : ℝ) ≤ xiS := le_min (le_max_right _ _) (hloa.trans hahi)
      have hxiS_hi : xiS ≤ (xiHi : ℝ) := min_le_right _ _
      have hxiS0 : 0 ≤ 2 * Real.pi * xiS := by nlinarith only [h2pi, hlo0, hxiS_lo]
      have hxiSPi : 2 * Real.pi * xiS ≤ 2 * Real.pi := by nlinarith only [h2pi, hhi1, hxiS_hi]
      have hqLe : qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) ≤
          qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * xiS) := by
        by_cases h1 : 2 * Real.pi * x ≤ 2 * Real.pi - 2 * Real.pi * (alpha : ℝ)
        · have hxa1 : x ≤ 1 - (alpha : ℝ) := by nlinarith only [h2pi, h1]
          have hle : x ≤ xiS := le_min (le_max_of_le_left hxa1) hx.2
          have hlo1 : (xiLo : ℝ) ≤ 1 - (alpha : ℝ) := hx.1.trans hxa1
          have hS_le1 : xiS ≤ 1 - (alpha : ℝ) := (min_le_left _ _).trans (max_le le_rfl hlo1)
          have hS_le : 2 * Real.pi * xiS ≤ 2 * Real.pi - 2 * Real.pi * (alpha : ℝ) := by
            nlinarith only [h2pi, hS_le1]
          exact hmon.1 ⟨hx0, h1⟩ ⟨hxiS0, hS_le⟩ (by nlinarith only [h2pi, hle])
        · have hge : 2 * Real.pi - 2 * Real.pi * (alpha : ℝ) ≤ 2 * Real.pi * x := le_of_not_ge h1
          have hxa1 : 1 - (alpha : ℝ) ≤ x := by nlinarith only [h2pi, hge]
          have hS_le : xiS ≤ x := (min_le_left _ _).trans (max_le hxa1 hx.1)
          have hhi1' : 1 - (alpha : ℝ) ≤ (xiHi : ℝ) := hxa1.trans hx.2
          have hS_ge1 : 1 - (alpha : ℝ) ≤ xiS := le_min (le_max_left _ _) hhi1'
          have hS_ge : 2 * Real.pi - 2 * Real.pi * (alpha : ℝ) ≤ 2 * Real.pi * xiS := by
            nlinarith only [h2pi, hS_ge1]
          exact hmon.2 ⟨hS_ge, hxiSPi⟩ ⟨hge, hxPi⟩ (by nlinarith only [h2pi, hS_le])
      have hwR : (w : ℝ) ≤ 0 := by exact_mod_cast hwNeg.le
      have hqBnd : (w : ℝ) * (fixedHiQ qIv : ℝ) ≤ (w : ℝ) * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) := by
        unfold fixedHiQ; push_cast
        exact mul_le_mul_of_nonpos_left (hqLe.trans hqCont) hwR
      have hmul := mul_le_mul_of_nonneg_right hqBnd hhalf_sq
      have hcos := congrArg ((w : ℝ) * ·) hid
      have hrew1 : (w : ℝ) * (Real.cos (2 * Real.pi * (alpha : ℝ)) -
          (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) * Real.sin (2 * Real.pi * (alpha : ℝ)) +
          1 / 2 * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) *
            (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2) =
          (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
          2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) * (x - (alpha : ℝ)) +
          (w : ℝ) * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) *
            (1 / 2 * (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2) := by ring
      have hrew2 : (w : ℝ) * (fixedHiQ qIv : ℝ) *
          (1 / 2 * (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2) =
          2 * Real.pi ^ 2 * ((w * fixedHiQ qIv : ℚ) : ℝ) * (x - (alpha : ℝ)) ^ 2 := by
        push_cast; ring
      linarith only [hmul, hcos, hrew1, hrew2]
  · cases hqLo : qCosQuotientIv alpha xiLo with
    | none => simp [hqLo] at h
    | some qLo =>
      cases hqHi : qCosQuotientIv alpha xiHi with
      | none => simp [hqLo, hqHi] at h
      | some qHi =>
        simp only [hqLo, hqHi, Option.some.injEq] at h
        subst h
        have hLoC := (qCosQuotientIv_sound hqLo).1
        have hHiC := (qCosQuotientIv_sound hqHi).1
        have hqGe : min (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiLo : ℝ)))
            (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiHi : ℝ))) ≤
            qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) := by
          by_cases h1 : 2 * Real.pi * x ≤ 2 * Real.pi - 2 * Real.pi * (alpha : ℝ)
          · exact (min_le_left _ _).trans (hmon.1 ⟨hlo0', hxLo.trans h1⟩ ⟨hx0, h1⟩ hxLo)
          · have hge := le_of_not_ge h1
            exact (min_le_right _ _).trans (hmon.2 ⟨hge, hxPi⟩ ⟨hge.trans hxHi, hhiPi'⟩ hxHi)
        have hminLo : ((min qLo.lo qHi.lo : Int) : ℝ) / (S : ℝ) ≤
            min (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiLo : ℝ)))
              (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiHi : ℝ))) := by
          apply le_min
          · exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) S_pos_real.le).trans hLoC
          · exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) S_pos_real.le).trans hHiC
        have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_not_gt hwNeg
        have hqBnd : (w : ℝ) * (((min qLo.lo qHi.lo : Int) : ℝ) / (S : ℝ)) ≤
            (w : ℝ) * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) :=
          mul_le_mul_of_nonneg_left (hminLo.trans hqGe) hwR
        have hmul := mul_le_mul_of_nonneg_right hqBnd hhalf_sq
        have hcos := congrArg ((w : ℝ) * ·) hid
        have hrew1 : (w : ℝ) * (Real.cos (2 * Real.pi * (alpha : ℝ)) -
            (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) * Real.sin (2 * Real.pi * (alpha : ℝ)) +
            1 / 2 * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) *
              (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2) =
            (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) * (x - (alpha : ℝ)) +
            (w : ℝ) * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) *
              (1 / 2 * (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2) := by ring
        have hrew2 : (w : ℝ) * (((min qLo.lo qHi.lo : Int) : ℝ) / (S : ℝ)) *
            (1 / 2 * (2 * Real.pi * x - 2 * Real.pi * (alpha : ℝ)) ^ 2) =
            2 * Real.pi ^ 2 * ((w * fixedLoQ ⟨min qLo.lo qHi.lo, max qLo.hi qHi.hi⟩ : ℚ) : ℝ) *
              (x - (alpha : ℝ)) ^ 2 := by
          unfold fixedLoQ; push_cast; ring
        linarith only [hmul, hcos, hrew1, hrew2]

/-- Soundness of `pairCurvatureLowerQ`: certifies the tangent-quadratic inequality
`w cos(2π x) ≥ w cos(2π a) - 2π w sin(2π a) (x - a) + 2π² cLo (x - a)²` on `[xiLo, xiHi]`,
using `SignedCircleTangent.signed_turn_tangent` (for `.signedTangent`) or `eq20_qCos_monotone`
(for `.eq20`). -/
theorem pairCurvatureLowerQ_sound {mode : CurvatureMode} {w alpha xiLo xiHi cLo : ℚ}
    (h : pairCurvatureLowerQ mode w alpha xiLo xiHi = some cLo)
    {x : ℝ} (hx : (xiLo : ℝ) ≤ x ∧ x ≤ (xiHi : ℝ)) :
    (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
      2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) * (x - (alpha : ℝ)) +
      2 * Real.pi ^ 2 * (cLo : ℝ) * (x - (alpha : ℝ)) ^ 2 ≤
    (w : ℝ) * Real.cos (2 * Real.pi * x) := by
  unfold pairCurvatureLowerQ at h
  by_cases hdom : (decide (0 ≤ xiLo) && decide (xiLo ≤ alpha) && decide (alpha ≤ xiHi) && decide (xiHi ≤ 1)) = true
  · simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hw0 : (w == 0) = true
    · simp only [hw0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hw : w = 0 := beq_iff_eq.mp hw0
      subst hw; simp
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h
      have hdom' : 0 ≤ xiLo ∧ xiLo ≤ alpha ∧ alpha ≤ xiHi ∧ xiHi ≤ 1 := by
        simpa [Bool.and_eq_true, and_assoc] using hdom
      cases mode with
      | signedTangent => exact pairCurvatureLowerQ_signedTangent_sound hdom' h hx
      | eq20 => exact pairCurvatureLowerQ_eq20_sound hdom' h hx
  · simp [hdom] at h

/-- **Direct scalar remainder exclusion** reusing `SignedCircleTangent.lower_after_remainders`
verbatim for any single-box scalar Schur-tangent bound. -/
theorem scalar_leaf_excluded_of_lower_after_remainders {E : Type*} [Fintype E]
    (k lo hi a x m : E → ℝ) (totalK rhsTarget anchorLower linearLower negativeUpper piUpper : ℝ)
    (ha : ∀ e, a e ∈ Set.Icc (lo e) (hi e))
    (hx : ∀ e, x e ∈ Set.Icc (lo e) (hi e))
    (hm : ∀ e, ∀ y ∈ Set.Icc (lo e) (hi e), m e ≤ k e * Real.cos (2 * Real.pi * y))
    (hanchor : anchorLower ≤ pairSum k a)
    (hlinear : linearLower ≤ ∑ e, 4 * Real.pi * k e * Real.sin (2 * Real.pi * a e) * (x e - a e))
    (hneg : -negativeUpper ≤ ∑ e, m e * (x e - a e) ^ 2)
    (hneg0 : 0 ≤ negativeUpper) (hpi : Real.pi ≤ piUpper)
    (hupper : totalK + pairSum k x ≤ rhsTarget)
    (hmargin : rhsTarget < totalK + anchorLower + linearLower - 4 * piUpper ^ 2 * negativeUpper) :
    False := by
  have hlo := lower_after_remainders k lo hi a x m ha hx hm anchorLower linearLower
    negativeUpper piUpper hanchor hlinear hneg hneg0 hpi
  linarith

/-- **Sparse RLT nonnegativity**: `0 ≤ u^T R u` whenever every linear cut `l_a^T u ≥ 0`
and every RLT weight `w ≥ 0`. -/
theorem rlt_form_nonneg {B : Nat} (linVecs : Array (Fin B → ℚ)) (rltDen : Int)
    (hden : 0 < rltDen) (triples : List RLTTriple)
    (htriples : ∀ tr ∈ triples, tr.a < linVecs.size ∧ tr.b < linVecs.size ∧ 0 ≤ tr.weight)
    (u : Fin B → ℝ)
    (hcuts : ∀ idx < linVecs.size, 0 ≤ ∑ i : Fin B, (linVecs.getD idx (fun _ => 0) i : ℝ) * u i) :
    0 ≤ ∑ i : Fin B, ∑ j : Fin B, (evalRLTEntry B linVecs rltDen triples i j : ℝ) * u i * u j := by
  have hdenR : (0 : ℝ) < (rltDen : ℝ) := by exact_mod_cast hden
  have hfold : ∀ (ts : List RLTTriple) (acc : Fin B → Fin B → ℚ),
      (∀ tr ∈ ts, tr.a < linVecs.size ∧ tr.b < linVecs.size ∧ 0 ≤ tr.weight) →
      (0 ≤ ∑ i : Fin B, ∑ j : Fin B, (acc i j : ℝ) * u i * u j) →
      0 ≤ ∑ i : Fin B, ∑ j : Fin B,
        ((ts.foldl (fun a tr =>
          if tr.weight == 0 then a
          else
            let wf : ℚ := (tr.weight : ℚ) / (rltDen : ℚ)
            let la := linVecs.getD tr.a (fun _ => 0)
            let lb := linVecs.getD tr.b (fun _ => 0)
            a + (wf / 2) * (la i * lb j + lb i * la j)) (acc i j) : ℚ) : ℝ) * u i * u j := by
    intro ts
    induction ts with
    | nil => intro acc _ hacc; exact hacc
    | cons tr rest ih =>
      intro acc hts hacc
      have htr := hts tr (by simp)
      have hrest : ∀ x ∈ rest, x.a < linVecs.size ∧ x.b < linVecs.size ∧ 0 ≤ x.weight :=
        fun x hx => hts x (List.mem_cons_of_mem _ hx)
      let acc' : Fin B → Fin B → ℚ := fun i j =>
        if tr.weight == 0 then acc i j
        else
          let wf : ℚ := (tr.weight : ℚ) / (rltDen : ℚ)
          let la := linVecs.getD tr.a (fun _ => 0)
          let lb := linVecs.getD tr.b (fun _ => 0)
          acc i j + (wf / 2) * (la i * lb j + lb i * la j)
      refine ih acc' hrest ?_
      by_cases hw0 : tr.weight = 0
      · have hbeq : (tr.weight == 0) = true := beq_iff_eq.mpr hw0
        simpa [acc', hbeq] using hacc
      · have hbeq : (tr.weight == 0) = false := beq_false_of_ne hw0
        have hstep : (∑ i : Fin B, ∑ j : Fin B, (acc' i j : ℝ) * u i * u j) =
            (∑ i : Fin B, ∑ j : Fin B, (acc i j : ℝ) * u i * u j) +
            ((tr.weight : ℝ) / (rltDen : ℝ)) *
              (∑ i : Fin B, (linVecs.getD tr.a (fun _ => 0) i : ℝ) * u i) *
              (∑ j : Fin B, (linVecs.getD tr.b (fun _ => 0) j : ℝ) * u j) := by
          have hprod :
              (∑ i : Fin B, ∑ j : Fin B,
                (((tr.weight : ℝ) / (rltDen : ℝ)) / 2) *
                  ((linVecs.getD tr.a (fun _ => 0) i : ℝ) * (linVecs.getD tr.b (fun _ => 0) j : ℝ) +
                   (linVecs.getD tr.b (fun _ => 0) i : ℝ) * (linVecs.getD tr.a (fun _ => 0) j : ℝ)) *
                  u i * u j) =
              ((tr.weight : ℝ) / (rltDen : ℝ)) *
                (∑ i : Fin B, (linVecs.getD tr.a (fun _ => 0) i : ℝ) * u i) *
                (∑ j : Fin B, (linVecs.getD tr.b (fun _ => 0) j : ℝ) * u j) := by
            have h1 : (∑ i : Fin B, ∑ j : Fin B,
                (linVecs.getD tr.a (fun _ => 0) i : ℝ) * u i *
                  ((linVecs.getD tr.b (fun _ => 0) j : ℝ) * u j)) =
                (∑ i : Fin B, (linVecs.getD tr.a (fun _ => 0) i : ℝ) * u i) *
                (∑ j : Fin B, (linVecs.getD tr.b (fun _ => 0) j : ℝ) * u j) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
            have h2 : (∑ i : Fin B, ∑ j : Fin B,
                (linVecs.getD tr.b (fun _ => 0) i : ℝ) * u i *
                  ((linVecs.getD tr.a (fun _ => 0) j : ℝ) * u j)) =
                (∑ i : Fin B, (linVecs.getD tr.a (fun _ => 0) i : ℝ) * u i) *
                (∑ j : Fin B, (linVecs.getD tr.b (fun _ => 0) j : ℝ) * u j) := by
              rw [Finset.sum_comm, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _; ring
            have hsplit : (∑ i : Fin B, ∑ j : Fin B,
                (((tr.weight : ℝ) / (rltDen : ℝ)) / 2) *
                  ((linVecs.getD tr.a (fun _ => 0) i : ℝ) * (linVecs.getD tr.b (fun _ => 0) j : ℝ) +
                   (linVecs.getD tr.b (fun _ => 0) i : ℝ) * (linVecs.getD tr.a (fun _ => 0) j : ℝ)) *
                  u i * u j) =
                (((tr.weight : ℝ) / (rltDen : ℝ)) / 2) *
                  ((∑ i : Fin B, ∑ j : Fin B,
                    (linVecs.getD tr.a (fun _ => 0) i : ℝ) * u i *
                      ((linVecs.getD tr.b (fun _ => 0) j : ℝ) * u j)) +
                   (∑ i : Fin B, ∑ j : Fin B,
                    (linVecs.getD tr.b (fun _ => 0) i : ℝ) * u i *
                      ((linVecs.getD tr.a (fun _ => 0) j : ℝ) * u j))) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hsplit, h1, h2]; ring
          rw [← hprod, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          dsimp [acc']; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          push_cast; ring
        rw [hstep]
        have hwa : 0 ≤ (tr.weight : ℝ) / (rltDen : ℝ) := div_nonneg (by exact_mod_cast htr.2.2) hdenR.le
        have hterm := mul_nonneg (mul_nonneg hwa (hcuts tr.a htr.1)) (hcuts tr.b htr.2.1)
        linarith
  exact hfold triples (fun _ _ => 0) htriples (by simp)

/-- **Gershgorin / AM-GM error debit**: if `|T_{ij} - S0_{ij}/qScale| ≤ E_{ij}` with
symmetric `E`, `qScale * ∑_j E_{ij} < d_i`, `0 ≤ u^T S u`, and `∑ u_i = 1`, then
strictly `0 < u^T T u`. -/
theorem gershgorin_strict_pos {B : Nat} (T E : Fin B → Fin B → ℝ) (S0 : Fin B → Fin B → Int)
    (debit : Fin B → Int) (qScale : Int) (hq : 0 < qScale)
    (hE_sym : ∀ i j, E i j = E j i)
    (hErr : ∀ i j, |T i j - (S0 i j : ℝ) / (qScale : ℝ)| ≤ E i j)
    (hDeb : ∀ i, (∑ j : Fin B, E i j) * (qScale : ℝ) < (debit i : ℝ))
    (u : Fin B → ℝ) (hsum : ∑ i : Fin B, u i = 1)
    (hPSD : 0 ≤ ∑ i : Fin B, ∑ j : Fin B,
      ((S0 i j - if i = j then debit i else 0 : Int) : ℝ) * u i * u j) :
    0 < ∑ i : Fin B, ∑ j : Fin B, T i j * u i * u j := by
  have hqR : (0 : ℝ) < (qScale : ℝ) := by exact_mod_cast hq
  have hpsd_div : 0 ≤ ∑ i : Fin B, ∑ j : Fin B,
      (((S0 i j : ℝ) - if i = j then (debit i : ℝ) else 0) / (qScale : ℝ)) * u i * u j := by
    have heq : (∑ i : Fin B, ∑ j : Fin B,
        (((S0 i j : ℝ) - if i = j then (debit i : ℝ) else 0) / (qScale : ℝ)) * u i * u j) =
        (∑ i : Fin B, ∑ j : Fin B,
          ((S0 i j - if i = j then debit i else 0 : Int) : ℝ) * u i * u j) / (qScale : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> push_cast <;> ring
    rw [heq]; exact div_nonneg hPSD hqR.le
  -- AM-GM bound on perturbation: -E_{ij} (u_i^2 + u_j^2)/2 ≤ (T_{ij} - S0_{ij}/q) u_i u_j
  have hamgm : ∀ i j : Fin B,
      -(E i j * (u i ^ 2 + u j ^ 2) / 2) ≤ (T i j - (S0 i j : ℝ) / (qScale : ℝ)) * u i * u j := by
    intro i j
    have h1 := abs_le.mp (hErr i j)
    have hE0 : 0 ≤ E i j := (abs_nonneg _).trans (hErr i j)
    have h2 : |u i * u j| ≤ (u i ^ 2 + u j ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u i + u j), sq_nonneg (u i - u j)]
    have h3 : |(T i j - (S0 i j : ℝ) / (qScale : ℝ)) * u i * u j| ≤ E i j * ((u i ^ 2 + u j ^ 2) / 2) := by
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (hErr i j) h2 (abs_nonneg _) hE0
    linarith [(abs_le.mp h3).1]
  have hsum_err : -(∑ i : Fin B, (∑ j : Fin B, E i j) * u i ^ 2) ≤
      ∑ i : Fin B, ∑ j : Fin B, (T i j - (S0 i j : ℝ) / (qScale : ℝ)) * u i * u j := by
    have hE_tot : (∑ i : Fin B, ∑ j : Fin B, E i j * (u i ^ 2 + u j ^ 2) / 2) =
        ∑ i : Fin B, (∑ j : Fin B, E i j) * u i ^ 2 := by
      have hswap : (∑ i : Fin B, ∑ j : Fin B, E i j * u j ^ 2) =
          ∑ i : Fin B, ∑ j : Fin B, E i j * u i ^ 2 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; rw [hE_sym j i]
      have hsp : (∑ i : Fin B, ∑ j : Fin B, E i j * (u i ^ 2 + u j ^ 2) / 2) =
          ((∑ i : Fin B, ∑ j : Fin B, E i j * u i ^ 2) +
           (∑ i : Fin B, ∑ j : Fin B, E i j * u j ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsp, hswap]
      have hfac : ∀ i : Fin B, (∑ j : Fin B, E i j * u i ^ 2) = (∑ j : Fin B, E i j) * u i ^ 2 :=
        fun i => (Finset.sum_mul _ _ _).symm
      simp_rw [hfac]; ring
    rw [← hE_tot, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro j _
    exact hamgm i j
  have hdiag_sum : (∑ i : Fin B, ∑ j : Fin B,
      ((if i = j then (debit i : ℝ) else 0) / (qScale : ℝ)) * u i * u j) =
      ∑ i : Fin B, ((debit i : ℝ) / (qScale : ℝ)) * u i ^ 2 := by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two, mul_assoc]
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  have hdiff : (∑ i : Fin B, ∑ j : Fin B, T i j * u i * u j) -
      (∑ i : Fin B, ∑ j : Fin B,
        (((S0 i j : ℝ) - if i = j then (debit i : ℝ) else 0) / (qScale : ℝ)) * u i * u j) =
      (∑ i : Fin B, ∑ j : Fin B, (T i j - (S0 i j : ℝ) / (qScale : ℝ)) * u i * u j) +
      (∑ i : Fin B, ((debit i : ℝ) / (qScale : ℝ)) * u i ^ 2) := by
    rw [← hdiag_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  -- Strict positivity of ∑ ((debit i / qScale) - ∑ E i j) * u_i^2 since ∑ u_i = 1 ⇒ ∃ i, u_i ≠ 0
  have hex : ∃ i0 : Fin B, u i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i : Fin B, u i = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hstrict : 0 < ∑ i : Fin B, ((debit i : ℝ) / (qScale : ℝ) - ∑ j : Fin B, E i j) * u i ^ 2 := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
    · have hpos : 0 < (debit i : ℝ) / (qScale : ℝ) - ∑ j : Fin B, E i j := by
        rw [sub_pos, lt_div_iff₀ hqR]; exact hDeb i
      exact mul_nonneg hpos.le (sq_nonneg _)
    · have hpos : 0 < (debit i0 : ℝ) / (qScale : ℝ) - ∑ j : Fin B, E i0 j := by
        rw [sub_pos, lt_div_iff₀ hqR]; exact hDeb i0
      exact mul_pos hpos (sq_pos_of_ne_zero hi0)
  have hrew : (∑ i : Fin B, ((debit i : ℝ) / (qScale : ℝ) - ∑ j : Fin B, E i j) * u i ^ 2) =
      (∑ i : Fin B, ((debit i : ℝ) / (qScale : ℝ)) * u i ^ 2) -
      (∑ i : Fin B, (∑ j : Fin B, E i j) * u i ^ 2) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  linarith

/-- Boundary quadratic form `F_K(u) = ∑_j K_{jj} + ∑_{j<k} 2 K_{jk} cos(2π ∑_{t=j}^{k-1} u_t)`. -/
def boundaryFormF {B : Nat} (K : Fin B → Fin B → ℝ) (u : Fin B → ℝ) : ℝ :=
  (∑ j : Fin B, K j j) +
  ∑ j : Fin B, ∑ k : Fin B,
    if j.val < k.val then
      2 * K j k * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)
    else 0

/-- Exact algebraic equivalence between `SharedSchurKernel` response `eval q (buildKTerms ...)`
and `boundaryFormF` on unit circle anchors `q_j = (cos(φ + 2π θ_j), sin(φ + 2π θ_j))`. -/
theorem eval_buildKTerms_eq_boundaryFormF {B denK : Nat} (kTri : Array Int)
    (u : Fin B → ℝ) (phase : ℝ)
    (q : Fin B → Point)
    (hq : ∀ j : Fin B, q j =
      (Real.cos (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < j.val then u t else 0),
       Real.sin (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < j.val then u t else 0))) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval q (buildKTerms B denK kTri) =
      boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u := by
  have hunit : ∀ j : Fin B, sqNorm (q j) = 1 := fun j => by
    rw [hq j]; unfold sqNorm
    linarith [Real.sin_sq_add_cos_sq (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < j.val then u t else 0)]
  have hdist : ∀ j k : Fin B, j.val < k.val →
      sqDist (q j) (q k) =
        2 - 2 * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) := by
    intro j k hjk
    rw [hq j, hq k]
    have hdiff : (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < k.val then u t else 0) -
        (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < j.val then u t else 0) =
        2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0 := by
      have hs : (∑ t : Fin B, if t.val < k.val then u t else 0) -
          (∑ t : Fin B, if t.val < j.val then u t else 0) =
          ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _
        by_cases h1 : t.val < j.val
        · have h2 : t.val < k.val := h1.trans hjk
          have h3 : ¬ (j.val ≤ t.val) := by omega
          simp [h1, h2, h3]
        · by_cases h2 : t.val < k.val
          · have h3 : j.val ≤ t.val := by omega
            simp [h1, h2, h3]
          · simp [h1, h2]
      linarith [congrArg (2 * Real.pi * ·) hs]
    unfold sqDist
    have hcos := Real.cos_sub
      (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < k.val then u t else 0)
      (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < j.val then u t else 0)
    rw [hdiff] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < j.val then u t else 0),
      Real.sin_sq_add_cos_sq (phase + 2 * Real.pi * ∑ t : Fin B, if t.val < k.val then u t else 0)]
  have hksym : ∀ j k : Fin B, kEntryQ B denK kTri j.val k.val = kEntryQ B denK kTri k.val j.val := by
    intro j k
    unfold kEntryQ kEntryInt triIndex
    rw [min_comm, max_comm]
  have hev_fm : ∀ {α : Type} (f : α → Option (ℚ × Atom B)) (l : List α),
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval q (l.filterMap f) =
        (l.map fun x => match f x with | none => 0 | some (w, a) => (w : ℝ) * a.eval q).sum := by
    intro α f l; induction l with
    | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    | cons x xs ih =>
      cases hf : f x with
      | none => simp [hf, ih]
      | some p => rcases p with ⟨w, a⟩; simp [hf, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, ih]
  have hev_flat : ∀ {α : Type} (f : α → Terms B) (l : List α),
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval q (l.flatMap f) =
        (l.map fun x => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval q (f x)).sum := by
    intro α f l; induction l with
    | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    | cons x xs ih => simp [List.flatMap_cons, eval_append, ih]
  unfold buildKTerms
  dsimp only
  rw [eval_append, hev_fm, hev_flat]
  have hdiag : ((List.finRange B).map fun j =>
      match (let rowSum : ℚ := ((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum
        if rowSum == 0 then none else some (rowSum, Atom.norm j)) with
      | none => (0 : ℝ) | some (w, a) => (w : ℝ) * a.eval q).sum =
      ∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) := by
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl; intro j _
    have hrow : (((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum : ℝ) =
        ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) := by
      rw [← Fin.sum_univ_def]
      induction List.finRange B with
      | nil => simp
      | cons x xs ih => simp [ih]
    dsimp only
    split_ifs with h0
    · have hq0 : (((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum : ℝ) = 0 := by
        exact_mod_cast beq_iff_eq.mp h0
      linarith
    · simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, hunit j, mul_one, hrow]
  have hoff : ((List.finRange B).map fun j =>
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval q ((List.finRange B).filterMap fun k =>
        if j.val < k.val then
          let kij := kEntryQ B denK kTri j.val k.val
          if kij == 0 then none else some (-kij, Atom.rod j k)
        else none)).sum =
      ∑ j : Fin B, ∑ k : Fin B,
        if j.val < k.val then
          -(kEntryQ B denK kTri j.val k.val : ℝ) *
            (2 - 2 * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0))
        else 0 := by
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl; intro j _
    rw [hev_fm, ← Fin.sum_univ_def]
    apply Finset.sum_congr rfl; intro k _
    by_cases hjk : j.val < k.val
    · simp only [hjk, ↓reduceIte]
      split_ifs with h0
      · have hq0 : (kEntryQ B denK kTri j.val k.val : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
        rw [hq0]; ring
      · simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, Rat.cast_neg, hdist j k hjk]
    · simp [hjk]
  rw [hdiag, hoff]
  -- Split ∑_j ∑_k K_{jk} = ∑_j K_{jj} + 2 * ∑_{j < k} K_{jk}
  have hsplit : (∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ)) =
      (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
      ∑ j : Fin B, ∑ k : Fin B,
        if j.val < k.val then 2 * (kEntryQ B denK kTri j.val k.val : ℝ) else 0 := by
    have hgt : (∑ j : Fin B, ∑ k : Fin B,
        if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) =
        ∑ j : Fin B, ∑ k : Fin B,
        if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [hksym k j]
    have htri : (∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ)) =
        (∑ j : Fin B, ∑ k : Fin B, if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) +
        (∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) +
        (∑ j : Fin B, ∑ k : Fin B, if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      rcases lt_trichotomy j.val k.val with hlt | heq | hgt
      · have hne : j ≠ k := fun h => by subst h; omega
        have hng : ¬ k.val < j.val := by omega
        simp [hne, hlt, hng]
      · have hjeq : j = k := Fin.ext heq
        subst hjeq; simp
      · have hne : j ≠ k := fun h => by subst h; omega
        have hnl : ¬ j.val < k.val := by omega
        simp [hne, hnl, hgt]
    have hdiag_eq : (∑ j : Fin B, ∑ k : Fin B,
        if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) =
        ∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · simp
    rw [htri, hdiag_eq, hgt, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> ring
  rw [hsplit, add_assoc]
  unfold boundaryFormF
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  split_ifs <;> ring

/-- Interval rounding + Gershgorin strict positivity step factored out of `checkRLTLeaf_sound`. -/
private theorem rlt_leaf_psd_strict_pos {B denK : Nat} (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (hqPos : 0 < qScale)
    (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ))
    (u : Fin B → ℝ) (hsum : ∑ i : Fin B, u i = 1)
    (hchk : DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
      (rltLeafIntMat B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList) = true) :
    let F0 : ℝ := (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
      (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum
    let gVec (t : Fin B) : ℝ :=
      (pList.map fun (j, k, w, alpha, _) =>
        if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum
    let gRaw (t1 t2 : Fin B) : ℚ := pList.foldl (fun acc (j, k, _, _, cLo) =>
      if j.val ≤ t1.val && t1.val < k.val && j.val ≤ t2.val && t2.val < k.val then acc + cLo else acc) 0
    let gu0 (i : Fin B) : ℚ := ((List.finRange B).map fun j => gRaw i j * u0 j).sum
    let u0Gu0 : ℚ := ((List.finRange B).map fun i => u0 i * gu0 i).sum
    let cConst : ℝ := F0 - (∑ i : Fin B, gVec i * (u0 i : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2
    let gLin (i : Fin B) : ℝ := gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2
    let Tmat (i j : Fin B) : ℝ :=
      cConst + (gLin i + gLin j) / 2 + ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
        ((rhsTarget : ℝ) + (evalRLTEntry B linVecs rltDen rltTriples i j : ℝ))
    0 < ∑ i : Fin B, ∑ j : Fin B, Tmat i j * u i * u j := by
  intro F0 gVec gRaw gu0 u0Gu0 cConst gLin Tmat
  have hPSD := DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound _ hchk u
  let twoPiSq := FixedIv.mul FixedIv.twoPi FixedIv.twoPi
  have h2piSq : twoPiSq.Contains ((2 * Real.pi) ^ 2) := by
    rw [pow_two]; exact FixedIv.mul_contains FixedIv.twoPi_contains FixedIv.twoPi_contains
  have hlist_rat_sum2 : ∀ (l : List (Fin B)) (f : Fin B → ℚ),
      ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
    intro l f; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
  have hdiagSum : (((List.finRange B).map fun j => kEntryQ B denK kTri j.val j.val).sum : ℝ) =
      ∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ) := by
    rw [hlist_rat_sum2, ← Fin.sum_univ_def]
  have hF0_iv : (pList.foldl (fun acc (_, _, w, alpha, _) =>
      FixedIv.add acc (FixedIv.mul (FixedIv.ofRat w)
        (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
      (FixedIv.ofRat (((List.finRange B).map fun j => kEntryQ B denK kTri j.val j.val).sum))).Contains F0 := by
    have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (accIv : FixedIv) (accR : ℝ),
        accIv.Contains accR →
        (l.foldl (fun acc (_, _, w, alpha, _) =>
          FixedIv.add acc (FixedIv.mul (FixedIv.ofRat w)
            (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha))))) accIv).Contains
          (accR + (l.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum) := by
      intro l; induction l with
      | nil => intro aI aR h; simpa using h
      | cons x xs ih =>
        intro aI aR h; rcases x with ⟨j, k, w, alpha, cLo⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have ht := FixedIv.mul_contains (FixedIv.ofRat_contains w)
          (FixedIv.cos_contains (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha)))
        have h1 := ih _ (aR + (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))) (FixedIv.add_contains h ht)
        simpa [add_assoc] using h1
    have hdiag_cont : (FixedIv.ofRat (((List.finRange B).map fun j => kEntryQ B denK kTri j.val j.val).sum)).Contains
        (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) := by
      rw [← hdiagSum]; exact FixedIv.ofRat_contains _
    exact hl pList _ _ hdiag_cont
  have hg_iv : ∀ t : Fin B, (pList.foldl (fun acc (j, k, w, alpha, _) =>
      if j.val ≤ t.val && t.val < k.val then
        FixedIv.add acc (FixedIv.mul FixedIv.twoPi
          (FixedIv.mul (FixedIv.ofRat (-w)) (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
      else acc) FixedIv.zero).Contains (gVec t) := by
    intro t
    have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (accIv : FixedIv) (accR : ℝ),
        accIv.Contains accR →
        (l.foldl (fun acc (j, k, w, alpha, _) =>
          if j.val ≤ t.val && t.val < k.val then
            FixedIv.add acc (FixedIv.mul FixedIv.twoPi
              (FixedIv.mul (FixedIv.ofRat (-w)) (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
          else acc) accIv).Contains
          (accR + (l.map fun (j, k, w, alpha, _) =>
            if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum) := by
      intro l; induction l with
      | nil => intro aI aR h; simpa using h
      | cons x xs ih =>
        intro aI aR h; rcases x with ⟨j, k, w, alpha, cLo⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs with hcond
        · have ht := FixedIv.mul_contains FixedIv.twoPi_contains
            (FixedIv.mul_contains (FixedIv.ofRat_contains (-w))
              (FixedIv.sin_contains (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha))))
          have ht' : (FixedIv.mul FixedIv.twoPi
              (FixedIv.mul (FixedIv.ofRat (-w)) (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha))))).Contains
              (-2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ))) := by
            convert ht using 1; push_cast; ring
          have h1 := ih _ _ (FixedIv.add_contains h ht')
          simpa [add_assoc] using h1
        · simpa [add_assoc] using ih aI aR h
    have h0 := hl pList FixedIv.zero 0 FixedIv.zero_contains
    convert h0 using 1; dsimp only [gVec]; ring
  have hgDotU0_iv : ((List.finRange B).foldl (fun acc i =>
      FixedIv.add acc (FixedIv.mul (pList.foldl (fun acc' (j, k, w, alpha, _) =>
        if j.val ≤ i.val && i.val < k.val then
          FixedIv.add acc' (FixedIv.mul FixedIv.twoPi
            (FixedIv.mul (FixedIv.ofRat (-w)) (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
        else acc') FixedIv.zero) (FixedIv.ofRat (u0 i)))) FixedIv.zero).Contains
      (∑ i : Fin B, gVec i * (u0 i : ℝ)) := by
    have hl : ∀ (l : List (Fin B)) (accIv : FixedIv) (accR : ℝ), accIv.Contains accR →
        (l.foldl (fun acc i =>
          FixedIv.add acc (FixedIv.mul (pList.foldl (fun acc' (j, k, w, alpha, _) =>
            if j.val ≤ i.val && i.val < k.val then
              FixedIv.add acc' (FixedIv.mul FixedIv.twoPi
                (FixedIv.mul (FixedIv.ofRat (-w)) (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
            else acc') FixedIv.zero) (FixedIv.ofRat (u0 i)))) accIv).Contains
          (accR + (l.map fun i => gVec i * (u0 i : ℝ)).sum) := by
      intro l; induction l with
      | nil => intro aI aR h; simpa using h
      | cons x xs ih =>
        intro aI aR h
        have ht := FixedIv.mul_contains (hg_iv x) (FixedIv.ofRat_contains (u0 x))
        simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using
          ih _ _ (FixedIv.add_contains h ht)
    have h0 := hl (List.finRange B) FixedIv.zero 0 FixedIv.zero_contains
    convert h0 using 1; rw [zero_add, Fin.sum_univ_def]
  have hcConst_iv := FixedIv.add_contains (FixedIv.sub_contains hF0_iv hgDotU0_iv)
    (FixedIv.mul_contains (FixedIv.ofRat_contains (u0Gu0 / 2)) h2piSq)
  have hgLin_iv : ∀ i : Fin B,
      (FixedIv.sub (pList.foldl (fun acc (j, k, w, alpha, _) =>
        if j.val ≤ i.val && i.val < k.val then
          FixedIv.add acc (FixedIv.mul FixedIv.twoPi
            (FixedIv.mul (FixedIv.ofRat (-w)) (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
        else acc) FixedIv.zero)
        (FixedIv.mul (FixedIv.ofRat (gu0 i)) twoPiSq)).Contains (gLin i) := fun i =>
    FixedIv.sub_contains (hg_iv i) (FixedIv.mul_contains (FixedIv.ofRat_contains (gu0 i)) h2piSq)
  let tIv := rltLeafTIv B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList
  have hT_cont : ∀ i j : Fin B, (tIv i j).Contains (Tmat i j) := by
    intro i j
    have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.add_contains (hgLin_iv i) (hgLin_iv j))
    have h2 := FixedIv.mul_contains (FixedIv.ofRat_contains (gRaw i j / 2)) h2piSq
    have h3 := FixedIv.ofRat_contains (rhsTarget + evalRLTEntry B linVecs rltDen rltTriples i j)
    have hc := FixedIv.sub_contains (FixedIv.add_contains (FixedIv.add_contains hcConst_iv h1) h2) h3
    unfold tIv rltLeafTIv; dsimp only
    convert hc using 1; dsimp [Tmat, cConst]; push_cast; ring
  let s0Sym := rltLeafS0Sym B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList
  let errQ := rltLeafErrQ B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList
  let errSym (i j : Fin B) : ℝ :=
    let p := if i.val ≤ j.val then i else j
    let q := if i.val ≤ j.val then j else i
    (errQ p q : ℝ) / (qScale : ℝ)
  let deb := rltLeafDeb B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList
  have htIv_comm : ∀ i j : Fin B,
      rltLeafTIv B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList i j =
      rltLeafTIv B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList j i := by
    intro i j
    unfold rltLeafTIv
    dsimp only
    have hadd_comm : ∀ a b : FixedIv, FixedIv.add a b = FixedIv.add b a := fun a b => by
      unfold FixedIv.add; rw [Int.add_comm a.lo b.lo, Int.add_comm a.hi b.hi]
    have hgSym : gRaw i j = gRaw j i := by
      have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (acc : ℚ),
          l.foldl (fun a (p, q, _, _, cLo) =>
            if p.val ≤ i.val && i.val < q.val && p.val ≤ j.val && j.val < q.val then a + cLo else a) acc =
          l.foldl (fun a (p, q, _, _, cLo) =>
            if p.val ≤ j.val && j.val < q.val && p.val ≤ i.val && i.val < q.val then a + cLo else a) acc := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons x xs ih =>
          intro acc; rcases x with ⟨p, q, _, _, cLo⟩
          simp only [List.foldl_cons]
          have hbool : (decide (p.val ≤ i.val) && decide (i.val < q.val) && decide (p.val ≤ j.val) && decide (j.val < q.val)) =
              (decide (p.val ≤ j.val) && decide (j.val < q.val) && decide (p.val ≤ i.val) && decide (i.val < q.val)) := by
            cases decide (p.val ≤ i.val) <;> cases decide (i.val < q.val) <;>
              cases decide (p.val ≤ j.val) <;> cases decide (j.val < q.val) <;> rfl
          rw [hbool]; exact ih _
      exact hl pList 0
    have hrSym : evalRLTEntry B linVecs rltDen rltTriples i j =
        evalRLTEntry B linVecs rltDen rltTriples j i := by
      have hl : ∀ (ts : List RLTTriple) (acc : ℚ),
          ts.foldl (fun a tr => if tr.weight == 0 then a else
            a + ((tr.weight : ℚ) / (rltDen : ℚ) / 2) *
              (linVecs.getD tr.a (fun _ => 0) i * linVecs.getD tr.b (fun _ => 0) j +
               linVecs.getD tr.b (fun _ => 0) i * linVecs.getD tr.a (fun _ => 0) j)) acc =
          ts.foldl (fun a tr => if tr.weight == 0 then a else
            a + ((tr.weight : ℚ) / (rltDen : ℚ) / 2) *
              (linVecs.getD tr.a (fun _ => 0) j * linVecs.getD tr.b (fun _ => 0) i +
               linVecs.getD tr.b (fun _ => 0) j * linVecs.getD tr.a (fun _ => 0) i)) acc := by
        intro ts; induction ts with
        | nil => intro acc; rfl
        | cons tr rest ih =>
          intro acc; simp only [List.foldl_cons]
          split_ifs
          · exact ih acc
          · have : linVecs.getD tr.a (fun _ => 0) i * linVecs.getD tr.b (fun _ => 0) j +
                linVecs.getD tr.b (fun _ => 0) i * linVecs.getD tr.a (fun _ => 0) j =
                linVecs.getD tr.a (fun _ => 0) j * linVecs.getD tr.b (fun _ => 0) i +
                linVecs.getD tr.b (fun _ => 0) j * linVecs.getD tr.a (fun _ => 0) i := by ring
            rw [this]; exact ih _
      exact hl rltTriples 0
    congr 1
    · congr 1
      · congr 1
        congr 1
        exact hadd_comm _ _
      · congr 1
        dsimp only [gRaw] at hgSym
        rw [hgSym]
    · rw [hrSym]
  have herr_sym : ∀ i j : Fin B, errSym i j = errSym j i := fun i j => by
    dsimp only [errSym]
    by_cases hij : i.val ≤ j.val
    · by_cases hji : j.val ≤ i.val
      · have heq : i = j := Fin.ext (le_antisymm hij hji)
        subst heq; rfl
      · simp [hij, hji]
    · have hji : j.val ≤ i.val := by omega
      simp [hij, hji]
  have herr_eq : ∀ i j : Fin B, errSym i j = (errQ i j : ℝ) / (qScale : ℝ) := fun i j => by
    dsimp only [errSym]
    split_ifs
    · rfl
    · congr 1; unfold errQ rltLeafErrQ; dsimp only; rw [htIv_comm j i]
  have hqR : (0 : ℝ) < (qScale : ℝ) := by exact_mod_cast hqPos
  have herr_bnd : ∀ i j : Fin B, |Tmat i j - (s0Sym i j : ℝ) / (qScale : ℝ)| ≤ errSym i j := by
    intro i j
    rw [herr_eq]
    have hs0_eq : s0Sym i j = fdivPos (((tIv i j).lo + (tIv i j).hi) / 2 * qScale + S / 2) S := by
      unfold s0Sym rltLeafS0Sym; dsimp only; split_ifs; rfl; rw [htIv_comm j i]
    rw [hs0_eq]
    have hc := hT_cont i j
    have hlo : (fixedLoQ (tIv i j) : ℝ) ≤ Tmat i j := by unfold fixedLoQ; push_cast; exact hc.1
    have hhi : Tmat i j ≤ (fixedHiQ (tIv i j) : ℝ) := by unfold fixedHiQ; push_cast; exact hc.2
    set sF : ℝ := (fdivPos (((tIv i j).lo + (tIv i j).hi) / 2 * qScale + S / 2) S : ℝ)
    have hdiff_mul : |Tmat i j - sF / (qScale : ℝ)| * (qScale : ℝ) =
        |Tmat i j * (qScale : ℝ) - sF| := by
      calc |Tmat i j - sF / (qScale : ℝ)| * (qScale : ℝ)
          = |Tmat i j - sF / (qScale : ℝ)| * |(qScale : ℝ)| := by rw [abs_of_pos hqR]
        _ = |(Tmat i j - sF / (qScale : ℝ)) * (qScale : ℝ)| := (abs_mul _ _).symm
        _ = |Tmat i j * (qScale : ℝ) - sF| := by rw [sub_mul, div_mul_cancel₀ _ hqR.ne']
    rw [le_div_iff₀ hqR, hdiff_mul]
    have hloS : (fixedLoQ (tIv i j) : ℝ) * (qScale : ℝ) ≤ Tmat i j * (qScale : ℝ) :=
      mul_le_mul_of_nonneg_right hlo hqR.le
    have hhiS : Tmat i j * (qScale : ℝ) ≤ (fixedHiQ (tIv i j) : ℝ) * (qScale : ℝ) :=
      mul_le_mul_of_nonneg_right hhi hqR.le
    unfold errQ rltLeafErrQ; dsimp only; push_cast
    rw [abs_le]
    constructor
    · have h1 : sF - (fixedLoQ (tIv i j) : ℝ) * (qScale : ℝ) ≤
          |sF - (fixedLoQ (tIv i j) : ℝ) * (qScale : ℝ)| := le_abs_self _
      have h2 := le_max_left (|sF - (fixedLoQ (tIv i j) : ℝ) * (qScale : ℝ)|)
        (|(fixedHiQ (tIv i j) : ℝ) * (qScale : ℝ) - sF|)
      linarith only [hloS, h1, h2]
    · have h1 : (fixedHiQ (tIv i j) : ℝ) * (qScale : ℝ) - sF ≤
          |(fixedHiQ (tIv i j) : ℝ) * (qScale : ℝ) - sF| := le_abs_self _
      have h2 := le_max_right (|sF - (fixedLoQ (tIv i j) : ℝ) * (qScale : ℝ)|)
        (|(fixedHiQ (tIv i j) : ℝ) * (qScale : ℝ) - sF|)
      linarith only [hhiS, h1, h2]
  have hdeb_gt : ∀ i : Fin B, (∑ j : Fin B, errSym i j) * (qScale : ℝ) < (deb i : ℝ) := by
    intro i
    simp_rw [herr_eq]
    rw [← Finset.sum_div, div_mul_cancel₀ _ hqR.ne']
    set rowErr : ℚ := ((List.finRange B).map fun j => errQ i j).sum
    have hsumQ : (∑ j : Fin B, (errQ i j : ℝ)) = (rowErr : ℝ) := by
      dsimp [rowErr]; rw [hlist_rat_sum2, ← Fin.sum_univ_def]
    rw [hsumQ]
    have hdpos : (0 : Int) < (rowErr.den : Int) := Int.natCast_pos.mpr rowErr.den_pos
    have hc := FixedIv.real_le_cdivPos rowErr.num (rowErr.den : Int) hdpos
    have hr : (rowErr : ℝ) = (rowErr.num : ℝ) / ((rowErr.den : Int) : ℝ) := by
      rw [Rat.cast_def]; simp
    unfold deb rltLeafDeb; dsimp only; push_cast
    linarith only [hc, hr]
  have hPSD' : 0 ≤ ∑ i : Fin B, ∑ j : Fin B,
      ((s0Sym i j - if i = j then deb i else 0 : Int) : ℝ) * u i * u j := by
    have heq_entry : ∀ i j : Fin B,
        rltLeafIntMat B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j =
        s0Sym i j - if i = j then deb i else 0 := by
      intro i j
      unfold rltLeafIntMat; dsimp only
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne hij, Bool.false_eq_true, hij, ↓reduceIte, sub_zero]; rfl
    have hPSD_rw : (∑ i : Fin B, ∑ j : Fin B,
        (rltLeafIntMat B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j : ℝ) * u i * u j) =
        ∑ i : Fin B, ∑ j : Fin B,
        ((s0Sym i j - if i = j then deb i else 0 : Int) : ℝ) * u i * u j := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [heq_entry i j]
    rw [← hPSD_rw]
    exact hPSD
  exact gershgorin_strict_pos Tmat errSym s0Sym deb qScale hqPos herr_sym herr_bnd hdeb_gt u hsum hPSD'

/-- **Soundness of `checkRLTLeaf`**: a verified leaf excludes every step vector `u ∈ U_H`
satisfying `extraCuts` and `boundaryFormF K u ≤ rhsTarget`. -/
theorem checkRLTLeaf_sound {B denK : Nat} {kTri : Array Int} {H rhsTarget : ℚ}
    {extraCuts : List (Fin B → ℚ)} {leaf : RLTLeaf B}
    (hchk : checkRLTLeaf B denK kTri H rhsTarget extraCuts leaf = true)
    (u : Fin B → ℝ) (hu0 : ∀ i, 0 ≤ u i) (huH : ∀ i, u i ≤ (H : ℝ))
    (hsum : ∑ i : Fin B, u i = 1)
    (hextra : ∀ c ∈ extraCuts, 0 ≤ ∑ i : Fin B, (c i : ℝ) * u i)
    (hF : boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u ≤ (rhsTarget : ℝ)) :
    False := by
  unfold checkRLTLeaf at hchk
  split_ifs at hchk with hbad1
  dsimp only at hchk
  split_ifs at hchk with hbad2
  have hok1 : 0 < leaf.u0Den ∧ 0 < leaf.rltDen ∧ 0 < leaf.qScale ∧ leaf.u0Nums.size = B := by
    simpa [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, and_assoc] using hbad1
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hbad2
  rcases hbad2 with ⟨⟨⟨_, hu0Sum⟩, _⟩, hRLTOk⟩
  set u0 : Fin B → ℚ := fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)
  set linVecs := leafLinVecs B H extraCuts
  have hu0_sumR : ∑ i : Fin B, (u0 i : ℝ) = 1 := by
    have hl : leaf.u0Nums.toList = (List.finRange B).map (fun i => leaf.u0Nums.getD i.val 0) := by
      apply List.ext_getElem (by simp [hok1.2.2.2])
      intro i h1 h2
      have hiS : i < leaf.u0Nums.size := by simpa using h1
      simp [Array.getD, hiS]
    have hsumI : (∑ i : Fin B, (leaf.u0Nums.getD i.val 0 : ℝ)) = (leaf.u0Den : ℝ) := by
      have hcastL : ∀ l : List (Fin B),
          ((l.map fun i => leaf.u0Nums.getD i.val 0).sum : ℝ) =
          (l.map fun i => (leaf.u0Nums.getD i.val 0 : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      have hsumEq : (leaf.u0Nums.toList.sum : ℝ) = (leaf.u0Den : ℝ) := by
        exact_mod_cast hu0Sum
      rw [hl, hcastL] at hsumEq
      simpa [Fin.sum_univ_def] using hsumEq
    have hdne : (leaf.u0Den : ℝ) ≠ 0 := by exact_mod_cast hok1.1.ne'
    have hdiv : (∑ i : Fin B, (u0 i : ℝ)) = (∑ i : Fin B, (leaf.u0Nums.getD i.val 0 : ℝ)) / (leaf.u0Den : ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; dsimp [u0]; push_cast; rfl
    rw [hdiv, hsumI, div_self hdne]
  -- Every vector in linVecs is nonnegative on u
  have hlin_nn : ∀ idx < linVecs.size, 0 ≤ ∑ i : Fin B, (linVecs.getD idx (fun _ => 0) i : ℝ) * u i := by
    intro idx hidx
    have hmem : linVecs.getD idx (fun _ => 0) ∈ linVecs.toList := by
      have hget : linVecs.getD idx (fun _ => 0) = linVecs[idx] := by simp [Array.getD, hidx]
      rw [hget]; exact Array.getElem_mem_toList hidx
    have hmem' : linVecs.getD idx (fun _ => 0) ∈
        ((List.finRange B).map fun i => fun j => if j == i then (1 : ℚ) else 0) ++
        ((List.finRange B).map fun i => fun j => if j == i then H - 1 else H) ++ extraCuts := by
      simpa only [linVecs, leafLinVecs] using hmem
    simp only [List.mem_append, List.mem_map] at hmem'
    rcases hmem' with (⟨k, _, hk⟩ | ⟨k, _, hk⟩) | hcut
    · rw [← hk]
      have : (∑ i : Fin B, ((if i == k then (1 : ℚ) else 0 : ℚ) : ℝ) * u i) = u k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [beq_false_of_ne hik]
        · simp
      rw [this]; exact hu0 k
    · rw [← hk]
      have : (∑ i : Fin B, ((if i == k then H - 1 else H : ℚ) : ℝ) * u i) = (H : ℝ) - u k := by
        have h1 : ∀ i : Fin B, ((if i == k then H - 1 else H : ℚ) : ℝ) * u i =
            (H : ℝ) * u i - (if i = k then u i else 0) := by
          intro i
          by_cases hik : i = k
          · subst hik; simp; ring
          · simp [beq_false_of_ne hik, hik]
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, Finset.sum_ite_eq']
        simp
      rw [this]; linarith [huH k]
    · exact hextra _ hcut
  -- RLT nonnegativity: 0 ≤ u^T R u
  have hRLT_nn : 0 ≤ ∑ i : Fin B, ∑ j : Fin B,
      (evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j :=
    rlt_form_nonneg linVecs leaf.rltDen hok1.2.1 leaf.rltTriples
      (fun tr htr => by
        have h := hRLTOk tr htr
        exact ⟨Nat.lt_of_le_of_lt h.1.1 h.1.2, h.1.2, h.2⟩) u hlin_nn
  -- Match curvOpt and extract pair list
  let pref (k : Nat) : ℚ :=
    ((List.finRange B).filter (fun i => i.val < k)).foldl (fun acc i => acc + u0 i) 0
  let pairs : List (Fin B × Fin B) :=
    (List.finRange B).flatMap fun j =>
      (List.finRange B).filterMap fun k => if j.val < k.val then some (j, k) else none
  split at hchk
  · cases hchk
  · rename_i pList hcurv
    -- Extract pairwise tangent bounds from foldlM invariant
    have hpList_spec : ∀ (ps : List (Fin B × Fin B)) (init out : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
        ps.foldlM (fun acc (j, k) =>
          let w := 2 * kEntryQ B denK kTri j.val k.val
          if w == 0 then some acc
          else
            let m := k.val - j.val
            let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
            let xiHi := min ((m : ℚ) * H) 1
            let alpha := pref k.val - pref j.val
            match pairCurvatureLowerQ leaf.mode w alpha xiLo xiHi with
            | none => none
            | some cLo => some ((j, k, w, alpha, cLo) :: acc)) init = some out →
        (∀ p ∈ init, p.1.val < p.2.1.val →
          let (j, k, w, alpha, cLo) := p
          alpha = pref k.val - pref j.val ∧
          ((w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              ((∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) - (alpha : ℝ)) +
            2 * Real.pi ^ 2 * (cLo : ℝ) *
              ((∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) - (alpha : ℝ)) ^ 2 ≤
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0))) →
        (∀ p ∈ ps, p.1.val < p.2.val) →
        (∀ p ∈ out, p.1.val < p.2.1.val →
          let (j, k, w, alpha, cLo) := p
          alpha = pref k.val - pref j.val ∧
          ((w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              ((∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) - (alpha : ℝ)) +
            2 * Real.pi ^ 2 * (cLo : ℝ) *
              ((∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) - (alpha : ℝ)) ^ 2 ≤
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0))) ∧
        (out.map fun (j, k, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum =
        (init.map fun (j, k, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum +
        (ps.map fun (j, k) =>
          2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
            Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum := by
      intro ps
      induction ps with
      | nil =>
        intro init out hf hinit _
        simp only [List.foldlM_nil, pure, Option.some.injEq] at hf
        subst hf; exact ⟨hinit, by simp⟩
      | cons jk rest ih =>
        intro init out hf hinit hps
        rcases jk with ⟨j, k⟩
        have hjk : j.val < k.val := hps (j, k) (by simp)
        have hrest : ∀ p ∈ rest, p.1.val < p.2.val := fun p hp => hps p (List.mem_cons_of_mem _ hp)
        simp only [List.foldlM_cons] at hf
        set w := 2 * kEntryQ B denK kTri j.val k.val
        by_cases hw0 : w = 0
        · have hbeq : (w == 0) = true := beq_iff_eq.mpr hw0
          simp only [hbeq, ↓reduceIte] at hf
          dsimp only [Bind.bind, Option.bind] at hf
          have hsub := ih init out hf hinit hrest
          refine ⟨hsub.1, ?_⟩
          have hwR : 2 * (kEntryQ B denK kTri j.val k.val : ℝ) = 0 := by
            have : (w : ℝ) = 0 := by exact_mod_cast hw0
            dsimp [w] at this; push_cast at this; exact this
          simp only [List.map_cons, List.sum_cons, hwR, zero_mul, zero_add]
          exact hsub.2
        · have hbeq : (w == 0) = false := beq_false_of_ne hw0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hf
          set m := k.val - j.val
          set xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
          set xiHi := min ((m : ℚ) * H) 1
          set alpha := pref k.val - pref j.val
          cases hpc : pairCurvatureLowerQ leaf.mode w alpha xiLo xiHi with
          | none => simp [hpc] at hf
          | some cLo =>
            simp only [hpc] at hf
            dsimp only [Bind.bind, Option.bind] at hf
            -- Verify xiLo ≤ ∑_{j ≤ t < k} u_t ≤ xiHi
            set xjk : ℝ := ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0
            have hx_bounds : (xiLo : ℝ) ≤ xjk ∧ xjk ≤ (xiHi : ℝ) := by
              have hx0 : 0 ≤ xjk := Finset.sum_nonneg fun t _ => by split_ifs; exact hu0 t; exact le_rfl
              have hx1 : xjk ≤ 1 := by
                calc xjk ≤ ∑ t : Fin B, u t := Finset.sum_le_sum fun t _ => by split_ifs; exact le_rfl; exact hu0 t
                  _ = 1 := hsum
              have hcard_in : (Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val)).card = m := by
                have hbij : (Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val)).card =
                    (Finset.Ico j.val k.val).card := by
                  refine Finset.card_bij (fun t _ => t.val) (fun t ht => ?_) (fun _ _ _ _ h => Fin.ext h) (fun n hn => ?_)
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                    exact Finset.mem_Ico.mpr ht
                  · have hnk := Finset.mem_Ico.mp hn
                    exact ⟨⟨n, hnk.2.trans k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnk⟩, rfl⟩
                rw [hbij, Nat.card_Ico]
              have hcard_out : (Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val))).card = B - m := by
                have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B)))
                  (p := fun t => j.val ≤ t.val ∧ t.val < k.val)
                rw [hcard_in, Finset.card_univ, Fintype.card_fin] at htot
                omega
              have hx_mH : xjk ≤ (m : ℝ) * (H : ℝ) := by
                calc xjk = ∑ t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), u t := by
                      rw [Finset.sum_filter]
                  _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), (H : ℝ) :=
                      Finset.sum_le_sum fun t _ => huH t
                  _ = (m : ℝ) * (H : ℝ) := by rw [Finset.sum_const, hcard_in, nsmul_eq_mul]
              have hcomp_mH : 1 - xjk ≤ ((B - m : Nat) : ℝ) * (H : ℝ) := by
                have hcomp : 1 - xjk = ∑ t ∈ Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)), u t := by
                  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin B)))
                    (p := fun t => j.val ≤ t.val ∧ t.val < k.val) u
                  rw [hsum] at hpart
                  have : xjk = ∑ t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), u t :=
                    (Finset.sum_filter _ _).symm
                  linarith
                rw [hcomp]
                calc _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)), (H : ℝ) :=
                      Finset.sum_le_sum fun t _ => huH t
                  _ = ((B - m : Nat) : ℝ) * (H : ℝ) := by rw [Finset.sum_const, hcard_out, nsmul_eq_mul]
              dsimp [xiLo, xiHi]; push_cast
              exact ⟨max_le hx0 (by linarith), le_min hx_mH hx1⟩
            have hpt := pairCurvatureLowerQ_sound hpc hx_bounds
            have hinit' : ∀ p ∈ (j, k, w, alpha, cLo) :: init, p.1.val < p.2.1.val →
                let (j', k', w', alpha', cLo') := p
                alpha' = pref k'.val - pref j'.val ∧
                ((w' : ℝ) * Real.cos (2 * Real.pi * (alpha' : ℝ)) -
                  2 * Real.pi * (w' : ℝ) * Real.sin (2 * Real.pi * (alpha' : ℝ)) *
                    ((∑ t : Fin B, if j'.val ≤ t.val ∧ t.val < k'.val then u t else 0) - (alpha' : ℝ)) +
                  2 * Real.pi ^ 2 * (cLo' : ℝ) *
                    ((∑ t : Fin B, if j'.val ≤ t.val ∧ t.val < k'.val then u t else 0) - (alpha' : ℝ)) ^ 2 ≤
                (w' : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j'.val ≤ t.val ∧ t.val < k'.val then u t else 0)) := by
              intro p hp hpLt
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨rfl, hpt⟩
              · exact hinit p hp' hpLt
            have hsub := ih _ out hf hinit' hrest
            refine ⟨hsub.1, ?_⟩
            rw [hsub.2]
            simp only [List.map_cons, List.sum_cons, w, Rat.cast_mul, Rat.cast_ofNat]
            ring
    have hpairs_lt : ∀ p ∈ pairs, p.1.val < p.2.val := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨j, _, hm⟩
      rcases List.mem_filterMap.mp hm with ⟨k, _, hmk⟩
      split_ifs at hmk with hjk
      simp only [Option.some.injEq] at hmk
      subst hmk; exact hjk
    have hpSpec := hpList_spec pairs [] pList hcurv (by simp) hpairs_lt
    -- Sum of boundaryFormF equals diagSum + ∑_{p ∈ pList} w * cos(2π x_{jk})
    have hF_eq : boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u =
        (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
        (pList.map fun (j, k, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum := by
      rw [hpSpec.2, List.map_nil, List.sum_nil, zero_add]
      unfold boundaryFormF; congr 1
      dsimp [pairs]
      have hsum_flat : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ),
          ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
        intro α β l f g; induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hsum_flat, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro j _
      have hfm : ∀ (l : List (Fin B)),
          ((l.filterMap fun k => if j.val < k.val then some (j, k) else none).map fun (j', k') =>
            2 * (kEntryQ B denK kTri j'.val k'.val : ℝ) *
              Real.cos (2 * Real.pi * ∑ t : Fin B, if j'.val ≤ t.val ∧ t.val < k'.val then u t else 0)).sum =
          (l.map fun k => if j.val < k.val then
            2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
              Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)
            else 0).sum := by
        intro l; induction l with
        | nil => simp
        | cons k ks ih =>
          by_cases hjk : j.val < k.val
          · simp only [List.filterMap_cons, hjk, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          · simp only [List.filterMap_cons, hjk, ↓reduceIte, List.map_cons, List.sum_cons, zero_add, ih]
      rw [hfm (List.finRange B), ← Fin.sum_univ_def]
    -- Define true tangent quadratic scalars F0, g_t, G_{t1,t2}, cConst, gLin, T_{ij}
    let F0 : ℝ := (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
      (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum
    let gVec (t : Fin B) : ℝ :=
      (pList.map fun (j, k, w, alpha, _) =>
        if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum
    let gRaw (t1 t2 : Fin B) : ℚ := pList.foldl (fun acc (j, k, _, _, cLo) =>
      if j.val ≤ t1.val && t1.val < k.val && j.val ≤ t2.val && t2.val < k.val then acc + cLo else acc) 0
    let gu0 (i : Fin B) : ℚ := ((List.finRange B).map fun j => gRaw i j * u0 j).sum
    let u0Gu0 : ℚ := ((List.finRange B).map fun i => u0 i * gu0 i).sum
    let cConst : ℝ := F0 - (∑ i : Fin B, gVec i * (u0 i : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2
    let gLin (i : Fin B) : ℝ := gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2
    let Tmat (i j : Fin B) : ℝ :=
      cConst + (gLin i + gLin j) / 2 + ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
        ((rhsTarget : ℝ) + (evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ))
    -- 1. Show u^T Tmat u ≤ boundaryFormF - rhsTarget - u^T R u
    have hpList_lt : ∀ p ∈ pList, p.1.val < p.2.1.val := by
      have hsub : ∀ (ps : List (Fin B × Fin B)) (init out : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
          ps.foldlM (fun acc (j, k) =>
            let w := 2 * kEntryQ B denK kTri j.val k.val
            if w == 0 then some acc
            else
              let m := k.val - j.val
              let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
              let xiHi := min ((m : ℚ) * H) 1
              let alpha := pref k.val - pref j.val
              match pairCurvatureLowerQ leaf.mode w alpha xiLo xiHi with
              | none => none
              | some cLo => some ((j, k, w, alpha, cLo) :: acc)) init = some out →
          (∀ p ∈ init, p.1.val < p.2.1.val) → (∀ p ∈ ps, p.1.val < p.2.val) →
          ∀ p ∈ out, p.1.val < p.2.1.val := by
        intro ps; induction ps with
        | nil => intro init out hf hi _; simp only [List.foldlM_nil, pure, Option.some.injEq] at hf; subst hf; exact hi
        | cons jk rest ih =>
          intro init out hf hi hp
          rcases jk with ⟨j, k⟩
          simp only [List.foldlM_cons] at hf
          split_ifs at hf
          · dsimp only [Bind.bind, Option.bind] at hf
            exact ih init out hf hi (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          · cases hpc : pairCurvatureLowerQ leaf.mode (2 * kEntryQ B denK kTri j.val k.val)
              (pref k.val - pref j.val)
              (max 0 (1 - ((B - (k.val - j.val) : Nat) : ℚ) * H))
              (min (((k.val - j.val : Nat) : ℚ) * H) 1) with
            | none => simp [hpc] at hf
            | some cLo =>
              simp only [hpc] at hf
              dsimp only [Bind.bind, Option.bind] at hf
              exact ih _ out hf (fun p hm => by
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact hp (j, k) (by simp)
                · exact hi p hm') (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      exact hsub pairs [] pList hcurv (by simp) hpairs_lt
    -- Helper: pref k - pref j = ∑_{j ≤ t < k} u0 t
    have hpref_diff : ∀ j k : Fin B, j.val < k.val →
        ((pref k.val - pref j.val : ℚ) : ℝ) = ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then (u0 t : ℝ) else 0 := by
      intro j k hjk
      have hfold_sum : ∀ (l : List (Fin B)) (acc : ℚ),
          l.foldl (fun a i => a + u0 i) acc = acc + (l.map u0).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      have hpref_eq : ∀ m : Nat, (pref m : ℝ) = ∑ t : Fin B, if t.val < m then (u0 t : ℝ) else 0 := by
        intro m
        dsimp [pref]; rw [hfold_sum, zero_add]
        have hl : ∀ (l : List (Fin B)), (((l.filter (fun i => i.val < m)).map u0).sum : ℝ) =
            (l.map fun i => if i.val < m then (u0 i : ℝ) else 0).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih => by_cases hx : x.val < m <;> simp [hx, ih]
        rw [hl (List.finRange B), Fin.sum_univ_def]
      rw [Rat.cast_sub, hpref_eq k.val, hpref_eq j.val, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _
      by_cases h1 : t.val < j.val
      · have h2 : t.val < k.val := h1.trans hjk
        have hnj : ¬ j.val ≤ t.val := by omega
        simp [h1, h2, hnj]
      · by_cases h2 : t.val < k.val
        · have hjle : j.val ≤ t.val := by omega
          simp [h1, h2, hjle]
        · simp [h1, h2]
    -- Show M0(u) = F0 + gVec·(u - u0) + 2π² (u - u0)^T gRaw (u - u0) ≤ boundaryFormF K u
    have hM0_le : F0 + (∑ t : Fin B, gVec t * (u t - (u0 t : ℝ))) +
        2 * Real.pi ^ 2 * (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u i - (u0 i : ℝ)) * (u j - (u0 j : ℝ))) ≤
        boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u := by
      have hgRaw_eq : ∀ t1 t2 : Fin B, (gRaw t1 t2 : ℝ) =
          (pList.map fun (j, k, _, _, cLo) =>
            if j.val ≤ t1.val ∧ t1.val < k.val ∧ j.val ≤ t2.val ∧ t2.val < k.val then (cLo : ℝ) else 0).sum := by
        intro t1 t2
        have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (acc : ℚ),
            ((l.foldl (fun a (j, k, _, _, cLo) =>
              if j.val ≤ t1.val && t1.val < k.val && j.val ≤ t2.val && t2.val < k.val then a + cLo else a) acc : ℚ) : ℝ) =
            (acc : ℝ) + (l.map fun (j, k, _, _, cLo) =>
              if j.val ≤ t1.val ∧ t1.val < k.val ∧ j.val ≤ t2.val ∧ t2.val < k.val then (cLo : ℝ) else 0).sum := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc; rcases x with ⟨j, k, w, a, cLo⟩
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            by_cases hc : j.val ≤ t1.val ∧ t1.val < k.val ∧ j.val ≤ t2.val ∧ t2.val < k.val
            · have hb : (decide (j.val ≤ t1.val) && decide (t1.val < k.val) &&
                  decide (j.val ≤ t2.val) && decide (t2.val < k.val)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2⟩
              simp only [hb, ↓reduceIte]; simp only [hc, and_self, ↓reduceIte]; rw [ih]; push_cast; ring
            · have hb : (decide (j.val ≤ t1.val) && decide (t1.val < k.val) &&
                  decide (j.val ≤ t2.val) && decide (t2.val < k.val)) = false := by
                by_contra h
                have ht := Bool.eq_true_of_not_eq_false h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                exact hc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
              simp only [hb, hc, Bool.false_eq_true, ↓reduceIte]; rw [ih]; ring
        have h0 := hl pList 0
        simpa only [Rat.cast_zero, zero_add] using h0
      -- Express linear and quadratic sums by swapping sum over Fin B with sum over pList
      have hlin_swap : (∑ t : Fin B, gVec t * (u t - (u0 t : ℝ))) =
          (pList.map fun (j, k, w, alpha, _) =>
            -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0)).sum := by
        have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
            (∑ t : Fin B, (l.map fun (j, k, w, alpha, _) =>
              if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum *
              (u t - (u0 t : ℝ))) =
            (l.map fun (j, k, w, alpha, _) =>
              -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
                (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0)).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            rcases x with ⟨j, k, w, a, cLo⟩
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
            congr 1
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
            split_ifs <;> ring
        exact hl pList
      have hquad_swap : (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u i - (u0 i : ℝ)) * (u j - (u0 j : ℝ))) =
          (pList.map fun (j, k, _, _, cLo) =>
            (cLo : ℝ) * (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) ^ 2).sum := by
        simp_rw [hgRaw_eq]
        have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
            (∑ i : Fin B, ∑ j : Fin B,
              (l.map fun (a, b, _, _, cLo) =>
                if a.val ≤ i.val ∧ i.val < b.val ∧ a.val ≤ j.val ∧ j.val < b.val then (cLo : ℝ) else 0).sum *
              (u i - (u0 i : ℝ)) * (u j - (u0 j : ℝ))) =
            (l.map fun (a, b, _, _, cLo) =>
              (cLo : ℝ) * (∑ t : Fin B, if a.val ≤ t.val ∧ t.val < b.val then u t - (u0 t : ℝ) else 0) ^ 2).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            rcases x with ⟨a, b, w, al, cLo⟩
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
            congr 1
            rw [pow_two, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            have hiff : (a.val ≤ i.val ∧ i.val < b.val ∧ a.val ≤ j.val ∧ j.val < b.val) ↔
                ((a.val ≤ i.val ∧ i.val < b.val) ∧ (a.val ≤ j.val ∧ j.val < b.val)) := by tauto
            simp only [hiff]
            by_cases h1 : a.val ≤ i.val ∧ i.val < b.val
            · by_cases h2 : a.val ≤ j.val ∧ j.val < b.val
              · simp only [h1, h2, and_self, ↓reduceIte]; ring
              · simp only [h1, h2, and_false, ↓reduceIte, mul_zero, zero_mul]
            · simp only [h1, false_and, ↓reduceIte, zero_mul, mul_zero]
        exact hl pList
      rw [hF_eq, hlin_swap, hquad_swap]
      dsimp [F0]
      have hcomb_aux : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
          (l.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum +
          (l.map fun (j, k, w, alpha, _) =>
            -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0)).sum +
          2 * Real.pi ^ 2 *
          (l.map fun (j, k, _, _, cLo) =>
            (cLo : ℝ) * (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) ^ 2).sum =
          (l.map fun (j, k, w, alpha, cLo) =>
            (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) +
            2 * Real.pi ^ 2 * (cLo : ℝ) *
              (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) ^ 2).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          rcases x with ⟨j, k, w, a, cLo⟩
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          rw [← ih]; ring
      have hcomb := hcomb_aux pList
      have hle_list :
          (pList.map fun (j, k, w, alpha, cLo) =>
            (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) +
            2 * Real.pi ^ 2 * (cLo : ℝ) *
              (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) ^ 2).sum ≤
          (pList.map fun (j, k, w, _, _) =>
            (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum := by
        have hsum_le : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (f g : Fin B × Fin B × ℚ × ℚ × ℚ → ℝ),
            (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
          intro l f g h; induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
        refine hsum_le pList _ _ fun p hp => ?_
        rcases p with ⟨j, k, w, alpha, cLo⟩
        have hlt := hpList_lt (j, k, w, alpha, cLo) hp
        have hsp := hpSpec.1 (j, k, w, alpha, cLo) hp hlt
        dsimp only at hlt hsp ⊢
        have hsub : (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t - (u0 t : ℝ) else 0) =
            (∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) - (alpha : ℝ) := by
          rw [hsp.1, hpref_diff j k hlt, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
        rw [hsub]
        exact hsp.2
      linarith only [hcomb, hle_list]
    -- 2. Homogenization identity: u^T Tmat u = M0(u) - rhsTarget - u^T R u (using ∑ u_i = 1)
    have hT_quad : (∑ i : Fin B, ∑ j : Fin B, Tmat i j * u i * u j) =
        (F0 + (∑ t : Fin B, gVec t * (u t - (u0 t : ℝ))) +
          2 * Real.pi ^ 2 * (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u i - (u0 i : ℝ)) * (u j - (u0 j : ℝ)))) -
        (rhsTarget : ℝ) -
        (∑ i : Fin B, ∑ j : Fin B, (evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j) := by
      have hgSym : ∀ i j : Fin B, gRaw i j = gRaw j i := by
        intro i j
        have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (acc : ℚ),
            l.foldl (fun a (p, q, _, _, cLo) =>
              if p.val ≤ i.val && i.val < q.val && p.val ≤ j.val && j.val < q.val then a + cLo else a) acc =
            l.foldl (fun a (p, q, _, _, cLo) =>
              if p.val ≤ j.val && j.val < q.val && p.val ≤ i.val && i.val < q.val then a + cLo else a) acc := by
          intro l; induction l with
          | nil => intro acc; rfl
          | cons x xs ih =>
            intro acc; rcases x with ⟨p, q, _, _, cLo⟩
            simp only [List.foldl_cons]
            have hbool : (decide (p.val ≤ i.val) && decide (i.val < q.val) && decide (p.val ≤ j.val) && decide (j.val < q.val)) =
                (decide (p.val ≤ j.val) && decide (j.val < q.val) && decide (p.val ≤ i.val) && decide (i.val < q.val)) := by
              cases decide (p.val ≤ i.val) <;> cases decide (i.val < q.val) <;>
                cases decide (p.val ≤ j.val) <;> cases decide (j.val < q.val) <;> rfl
            rw [hbool]; exact ih _
        exact hl pList 0
      have hlist_rat_sum : ∀ (l : List (Fin B)) (f : Fin B → ℚ),
          ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
        intro l f; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
      have hgu0R : ∀ i : Fin B, (gu0 i : ℝ) = ∑ j : Fin B, (gRaw i j : ℝ) * (u0 j : ℝ) := fun i => by
        dsimp [gu0]; rw [hlist_rat_sum, ← Fin.sum_univ_def]
        apply Finset.sum_congr rfl; intro j _; exact Rat.cast_mul _ _
      have hu0Gu0R : (u0Gu0 : ℝ) = ∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u0 i : ℝ) * (u0 j : ℝ) := by
        dsimp [u0Gu0]
        rw [hlist_rat_sum, ← Fin.sum_univ_def]
        apply Finset.sum_congr rfl; intro i _
        rw [Rat.cast_mul, hgu0R i, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have hcross_sym : (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u0 i : ℝ) * u j) =
          ∑ i : Fin B, (gu0 i : ℝ) * u i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [hgu0R j, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [hgSym i j]
      have hcross2 : (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * u i * (u0 j : ℝ)) =
          ∑ i : Fin B, (gu0 i : ℝ) * u i := by
        apply Finset.sum_congr rfl; intro i _
        rw [hgu0R i, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      have hquad_exp : (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u i - (u0 i : ℝ)) * (u j - (u0 j : ℝ))) =
          (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * u i * u j) -
          2 * (∑ i : Fin B, (gu0 i : ℝ) * u i) + (u0Gu0 : ℝ) := by
        have h1 : ∀ i j : Fin B, (gRaw i j : ℝ) * (u i - (u0 i : ℝ)) * (u j - (u0 j : ℝ)) =
            (gRaw i j : ℝ) * u i * u j - (gRaw i j : ℝ) * u i * (u0 j : ℝ) -
            (gRaw i j : ℝ) * (u0 i : ℝ) * u j + (gRaw i j : ℝ) * (u0 i : ℝ) * (u0 j : ℝ) := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross_sym, hcross2, ← hu0Gu0R]
        ring
      have h1sum : (∑ i : Fin B, ∑ j : Fin B, u i * u j) = 1 := by
        have : (∑ i : Fin B, ∑ j : Fin B, u i * u j) = (∑ i : Fin B, u i) * (∑ j : Fin B, u j) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        rw [this, hsum, mul_one]
      have hgLin_sum1 : (∑ i : Fin B, ∑ j : Fin B, gLin i * u i * u j) = ∑ i : Fin B, gLin i * u i := by
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum, hsum, mul_one]
      have hgLin_sum2 : (∑ i : Fin B, ∑ j : Fin B, gLin j * u i * u j) = ∑ i : Fin B, gLin i * u i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        have : (∑ i : Fin B, gLin j * u i * u j) = gLin j * u j * ∑ i : Fin B, u i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [this, hsum, mul_one]
      have hT_exp : (∑ i : Fin B, ∑ j : Fin B, Tmat i j * u i * u j) =
          cConst * (∑ i : Fin B, ∑ j : Fin B, u i * u j) +
          ((∑ i : Fin B, ∑ j : Fin B, gLin i * u i * u j) +
           (∑ i : Fin B, ∑ j : Fin B, gLin j * u i * u j)) / 2 +
          2 * Real.pi ^ 2 * (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * u i * u j) -
          (rhsTarget : ℝ) * (∑ i : Fin B, ∑ j : Fin B, u i * u j) -
          (∑ i : Fin B, ∑ j : Fin B, (evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j) := by
        have hstep : ∀ i j : Fin B, Tmat i j * u i * u j =
            cConst * (u i * u j) + (gLin i * u i * u j) / 2 + (gLin j * u i * u j) / 2 +
            2 * Real.pi ^ 2 * ((gRaw i j : ℝ) * u i * u j) -
            (rhsTarget : ℝ) * (u i * u j) -
            (evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j := by
          intro i j; dsimp [Tmat]; push_cast; ring
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hmul1 : ∀ (c : ℝ) (f : Fin B → Fin B → ℝ),
            (∑ i : Fin B, ∑ j : Fin B, c * f i j) = c * ∑ i : Fin B, ∑ j : Fin B, f i j := fun c f => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
        have hdiv1 : ∀ (f : Fin B → Fin B → ℝ),
            (∑ i : Fin B, ∑ j : Fin B, f i j / 2) = (∑ i : Fin B, ∑ j : Fin B, f i j) / 2 := fun f => by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_div]
        rw [hmul1 cConst, hmul1 (2 * Real.pi ^ 2), hmul1 (rhsTarget : ℝ), hdiv1, hdiv1]
        ring
      have hgLin_dot : (∑ i : Fin B, gLin i * u i) =
          (∑ i : Fin B, gVec i * u i) - (2 * Real.pi) ^ 2 * (∑ i : Fin B, (gu0 i : ℝ) * u i) := by
        dsimp [gLin]
        have : ∀ i : Fin B, (gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) * u i =
            gVec i * u i - (2 * Real.pi) ^ 2 * ((gu0 i : ℝ) * u i) := fun _ => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hgVec_diff : (∑ t : Fin B, gVec t * (u t - (u0 t : ℝ))) =
          (∑ t : Fin B, gVec t * u t) - (∑ t : Fin B, gVec t * (u0 t : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro t _; ring
      rw [hT_exp, h1sum, hgLin_sum1, hgLin_sum2, hgLin_dot, hquad_exp, hgVec_diff]
      dsimp [cConst]; push_cast; ring
    -- 3. Apply `HermitianSchur.checkSymmetricInt_sound` + `gershgorin_strict_pos` via `rlt_leaf_psd_strict_pos`.
    have hTpos := rlt_leaf_psd_strict_pos (denK := denK) kTri rhsTarget u0 linVecs
      leaf.rltDen leaf.rltTriples leaf.qScale hok1.2.2.1 pList u hsum hchk
    linarith only [hT_quad, hM0_le, hRLT_nn, hF, hTpos]

/-- **Binary hyperplane split-tree soundness induction**. -/
theorem checkHyperplaneTree_sound {B denK : Nat} {kTri : Array Int} {H rhsTarget : ℚ} :
    ∀ (tree : HyperplaneTree B) (cuts : List (Fin B → ℚ)),
      checkHyperplaneTree B denK kTri H rhsTarget cuts tree = true →
      ∀ (u : Fin B → ℝ), (∀ i, 0 ≤ u i) → (∀ i, u i ≤ (H : ℝ)) →
      (∑ i : Fin B, u i = 1) →
      (∀ c ∈ cuts, 0 ≤ ∑ i : Fin B, (c i : ℝ) * u i) →
      boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u ≤ (rhsTarget : ℝ) →
      False := by
  intro tree
  induction tree with
  | leaf data =>
    intro cuts hchk u hu0 huH hsum hcuts hF
    exact checkRLTLeaf_sound hchk u hu0 huH hsum hcuts hF
  | split v tNum tDen left right ihL ihR =>
    intro cuts hchk u hu0 huH hsum hcuts hF
    unfold checkHyperplaneTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨_, _⟩, ⟨hL, hR⟩⟩
    set tQ : ℚ := (tNum : ℚ) / (tDen : ℚ)
    by_cases hle : ∑ i : Fin B, (v.getD i.val 0 : ℝ) * u i ≤ (tQ : ℝ)
    · refine ihL (cuts ++ [fun i => tQ - (v.getD i.val 0 : ℚ)]) hL u hu0 huH hsum ?_ hF
      intro c hc
      rcases List.mem_append.mp hc with hc' | hc1
      · exact hcuts c hc'
      · rcases List.mem_singleton.mp hc1 with rfl
        have : (∑ i : Fin B, ((tQ - (v.getD i.val 0 : ℚ) : ℚ) : ℝ) * u i) =
            (tQ : ℝ) * (∑ i : Fin B, u i) - ∑ i : Fin B, (v.getD i.val 0 : ℝ) * u i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; push_cast; ring
        rw [this, hsum, mul_one]; linarith
    · refine ihR (cuts ++ [fun i => (v.getD i.val 0 : ℚ) - tQ]) hR u hu0 huH hsum ?_ hF
      intro c hc
      rcases List.mem_append.mp hc with hc' | hc1
      · exact hcuts c hc'
      · rcases List.mem_singleton.mp hc1 with rfl
        have : (∑ i : Fin B, (((v.getD i.val 0 : ℚ) - tQ : ℚ) : ℝ) * u i) =
            (∑ i : Fin B, (v.getD i.val 0 : ℝ) * u i) - (tQ : ℝ) * (∑ i : Fin B, u i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; push_cast; ring
        rw [this, hsum, mul_one]; linarith

/-- Geometric realization of a `SchurRLTCert`: actual points `z: Fin (B + (n + F)) → Point`,
normalized boundary step vector `u: Fin B → ℝ`, and covering radius `0 < r ≤ cert.U`. -/
structure SchurRLTRealization (cert : SchurRLTCert) where
  r : ℝ
  r_pos : 0 < r
  r_le_U : r ≤ (cert.U : ℝ)
  z : Fin (cert.B + (cert.n + cert.faces.size)) → Point
  u : Fin cert.B → ℝ
  phase : ℝ
  u_nonneg : ∀ i : Fin cert.B, 0 ≤ u i
  u_le_arcsin : ∀ i : Fin cert.B, Real.pi * u i ≤ Real.arcsin r
  u_sum : ∑ i : Fin cert.B, u i = 1
  anchor_polar : ∀ j : Fin cert.B,
    z (Fin.castAdd (cert.n + cert.faces.size) j) =
      (Real.cos (phase + 2 * Real.pi * ∑ t : Fin cert.B, if t.val < j.val then u t else 0),
       Real.sin (phase + 2 * Real.pi * ∑ t : Fin cert.B, if t.val < j.val then u t else 0))
  anchor_rod_eq : ∀ (j : Fin cert.B) (hj1 : cert.B + j.val < cert.B + (cert.n + cert.faces.size))
      (hj2 : cert.B + (j.val + 1) % cert.B < cert.B + (cert.n + cert.faces.size)),
    sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + j.val, hj1⟩) =
      sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + (j.val + 1) % cert.B, hj2⟩)
  anchor_rod_le : ∀ (j : Fin cert.B) (hj1 : cert.B + j.val < cert.B + (cert.n + cert.faces.size)),
    sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + j.val, hj1⟩) ≤ r ^ 2
  face_rod_eq : ∀ (fi : Fin cert.faces.size),
    let (a, b, c) := cert.faces[fi]
    ∀ (ha : cert.B + a < cert.B + (cert.n + cert.faces.size))
      (hb : cert.B + b < cert.B + (cert.n + cert.faces.size))
      (hc : cert.B + c < cert.B + (cert.n + cert.faces.size)),
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + a, ha⟩) =
      sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + b, hb⟩) ∧
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + a, ha⟩) =
      sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + c, hc⟩)
  face_rod_le : ∀ (fi : Fin cert.faces.size),
    let (a, _, _) := cert.faces[fi]
    ∀ (ha : cert.B + a < cert.B + (cert.n + cert.faces.size)),
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + a, ha⟩) ≤ r ^ 2

/-- Dihedral invariance of `buildKTerms` via `SharedSchurKernel.dihedral_iff`:
if `K` is invariant under `anchorPerm g`, then the boundary form `F_K` is invariant
under the corresponding step permutation `stepPerm g`, and choosing the group element
maximizing `c0^T (g · u)` lands in the fundamental domain. -/
private theorem dihedral_fundamental_domain {B denK : Nat} (hB : 0 < B)
    (kTri : Array Int) (symGroup : List DihedralElem) (symC0 : Array Int)
    {symCuts : List (Fin B → ℚ)}
    (hsym : checkDihedralGroup B kTri symGroup symC0 = some symCuts)
    {H rhsTarget : ℝ} (u : Fin B → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (huH : ∀ i, u i ≤ H) (hsum : ∑ i : Fin B, u i = 1)
    (hF : boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u ≤ rhsTarget) :
    ∃ u' : Fin B → ℝ,
      (∀ i, 0 ≤ u' i) ∧ (∀ i, u' i ≤ H) ∧ (∑ i : Fin B, u' i = 1) ∧
      (∀ c ∈ symCuts, 0 ≤ ∑ i : Fin B, (c i : ℝ) * u' i) ∧
      boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u' ≤ rhsTarget := by
  unfold checkDihedralGroup at hsym
  simp only [hB, ↓reduceDIte] at hsym
  split_ifs at hsym with hemp hc0 hcsz hok
  · simp only [Option.some.injEq] at hsym
    subst hsym
    exact ⟨u, hu0, huH, hsum, by simp, hF⟩
  · simp only [Option.some.injEq] at hsym
    subst hsym
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hokP, hokK⟩, hhasId⟩, hokCl⟩
    -- Build step and anchor bijections for every g ∈ symGroup
    have hmodAddCancel : ∀ (p i j : Nat), i < B → j < B → p < B →
        (i + p) % B = (j + p) % B → i = j := by
      intro p i j hi hj hp heq
      by_cases h1 : i + p < B <;> by_cases h2 : j + p < B
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
      · rw [Nat.mod_eq_of_lt h1, show j + p = (j + p - B) + B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [show i + p = (i + p - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt h2] at heq; omega
      · rw [show i + p = (i + p - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show j + p = (j + p - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hmodSubCancel : ∀ (c i j : Nat), i < B → j < B → B ≤ c → c < 2 * B →
        (c - i) % B = (c - j) % B → i = j := by
      intro c i j hi hj hc1 hc2 heq
      by_cases h1 : c - i < B <;> by_cases h2 : c - j < B
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
      · rw [Nat.mod_eq_of_lt h1, show c - j = (c - j - B) + B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [show c - i = (c - i - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt h2] at heq; omega
      · rw [show c - i = (c - i - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show c - j = (c - j - B) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hstepBij : ∀ g : DihedralElem, Function.Bijective (stepPermFn B hB g) := by
      intro g
      refine (Finite.injective_iff_bijective).mp fun i j hij => ?_
      have hval := congrArg Fin.val hij
      dsimp [stepPermFn] at hval
      apply Fin.ext
      have hp := Nat.mod_lt g.param hB
      split_ifs at hval
      · have h1 : (g.param % B + 2 * B - 1 - i.val) % B = (g.param % B + 2 * B - 1 - j.val) % B := by
          simpa [Nat.sub_sub, Nat.add_comm] using hval
        by_cases hc : g.param % B + 2 * B - 1 < 2 * B
        · exact hmodSubCancel (g.param % B + 2 * B - 1) i.val j.val i.isLt j.isLt (by omega) hc h1
        · have h2 : ((g.param % B + B - 1) - i.val) % B = ((g.param % B + B - 1) - j.val) % B := by
            rw [show g.param % B + 2 * B - 1 - i.val = (g.param % B + B - 1 - i.val) + B by omega,
              show g.param % B + 2 * B - 1 - j.val = (g.param % B + B - 1 - j.val) + B by omega,
              Nat.add_mod_right, Nat.add_mod_right] at h1
            exact h1
          exact hmodSubCancel (g.param % B + B - 1) i.val j.val i.isLt j.isLt (by omega) (by omega) h2
      · have hmod : (i.val + g.param % B) % B = (j.val + g.param % B) % B := by
          simpa [Nat.add_mod] using hval
        exact hmodAddCancel (g.param % B) i.val j.val i.isLt j.isLt hp hmod
    have hancBij : ∀ g : DihedralElem, Function.Bijective (anchorPermFn B hB g) := by
      intro g
      refine (Finite.injective_iff_bijective).mp fun i j hij => ?_
      have hval := congrArg Fin.val hij
      dsimp [anchorPermFn] at hval
      apply Fin.ext
      have hp := Nat.mod_lt g.param hB
      split_ifs at hval
      · exact hmodSubCancel (g.param % B + B) i.val j.val i.isLt j.isLt (by omega) (by omega) hval
      · have hmod : (i.val + g.param % B) % B = (j.val + g.param % B) % B := by
          simpa [Nat.add_mod] using hval
        exact hmodAddCancel (g.param % B) i.val j.val i.isLt j.isLt hp hmod
    -- Step action: (act g v) i = v (spEquiv g i)
    let spEquiv (g : DihedralElem) : Fin B ≃ Fin B := Equiv.ofBijective _ (hstepBij g)
    let apEquiv (g : DihedralElem) : Fin B ≃ Fin B := Equiv.ofBijective _ (hancBij g)
    let act (g : DihedralElem) (v : Fin B → ℝ) : Fin B → ℝ := fun i => v (spEquiv g i)
    -- Proof that `boundaryFormF K (act g u) = boundaryFormF K u` via `SharedSchurKernel.dihedral_iff`.
    have hK_reflected : reflected (buildKTerms B denK kTri) = buildKTerms B denK kTri := by
      have href_app : ∀ (a b : Terms B), reflected (a ++ b) = reflected a ++ reflected b := fun a b => by
        simp [reflected]
      have href_norm : ∀ (l : List (Fin B)), reflected (l.filterMap fun j =>
          let rowSum : ℚ := ((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum
          if rowSum == 0 then none else some (rowSum, Atom.norm j)) =
          l.filterMap fun j =>
            let rowSum : ℚ := ((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum
            if rowSum == 0 then none else some (rowSum, Atom.norm j) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons]
          split_ifs
          · exact ih
          · simp only [reflected, List.map_cons]; congr 1
      have href_rod : ∀ (l : List (Fin B)), reflected (l.flatMap fun j =>
          (List.finRange B).filterMap fun k =>
            if j.val < k.val then
              let kij := kEntryQ B denK kTri j.val k.val
              if kij == 0 then none else some (-kij, Atom.rod j k)
            else none) =
          l.flatMap fun j =>
            (List.finRange B).filterMap fun k =>
              if j.val < k.val then
                let kij := kEntryQ B denK kTri j.val k.val
                if kij == 0 then none else some (-kij, Atom.rod j k)
              else none := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, href_app, ih]
          congr 1
          induction List.finRange B with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.filterMap_cons]
            split_ifs
            · exact ihy
            · simp only [reflected, List.map_cons]; congr 1
            · exact ihy
      unfold buildKTerms
      rw [href_app, href_norm, href_rod]
    have hK_inv_eval : ∀ g ∈ symGroup, ∀ (q : Fin B → Point),
        (∀ i, sqNorm (q i) = 1) →
        DiskCovering.Energy.Schur.Exact.HermitianSchur.eval (transportPoint (apEquiv g) g.reverse q)
          (buildKTerms B denK kTri) =
        DiskCovering.Energy.Schur.Exact.HermitianSchur.eval q (buildKTerms B denK kTri) := by
      intro g hg q hq
      -- Both sides equal ∑_j ∑_k K_{jk} ⟨q_j, q_k⟩ using K_{e(j), e(k)} = K_{j, k} and reflection dot invariance
      have hrelabel_eq : ∀ z : Fin B → Point, (∀ i, sqNorm (z i) = 1) →
          DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (buildKTerms B denK kTri) =
          ∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) := by
        intro z hz
        have hdot : ∀ j k : Fin B, sqDist (z j) (z k) = 2 - 2 * dot (z j) (z k) := fun j k => by
          have := sqDist_eq (z j) (z k); rw [hz j, hz k] at this; linarith
        have hksym : ∀ j k : Fin B, kEntryQ B denK kTri j.val k.val = kEntryQ B denK kTri k.val j.val := by
          intro j k; unfold kEntryQ kEntryInt triIndex; rw [min_comm, max_comm]
        have hev_fm : ∀ {α : Type} (f : α → Option (ℚ × Atom B)) (l : List α),
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (l.filterMap f) =
              (l.map fun x => match f x with | none => 0 | some (w, a) => (w : ℝ) * a.eval z).sum := by
          intro α f l; induction l with
          | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
          | cons x xs ih =>
            cases hf : f x with
            | none => simp [hf, ih]
            | some p => rcases p with ⟨w, a⟩; simp [hf, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, ih]
        have hev_flat : ∀ {α : Type} (f : α → Terms B) (l : List α),
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (l.flatMap f) =
              (l.map fun x => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (f x)).sum := by
          intro α f l; induction l with
          | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
          | cons x xs ih => simp [List.flatMap_cons, eval_append, ih]
        unfold buildKTerms; dsimp only; rw [eval_append, hev_fm, hev_flat]
        have hdiag : ((List.finRange B).map fun j =>
            match (let rowSum : ℚ := ((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum
              if rowSum == 0 then none else some (rowSum, Atom.norm j)) with
            | none => (0 : ℝ) | some (w, a) => (w : ℝ) * a.eval z).sum =
            ∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) := by
          rw [← Fin.sum_univ_def]; apply Finset.sum_congr rfl; intro j _
          have hrow : (((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum : ℝ) =
              ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) := by
            rw [← Fin.sum_univ_def]; induction List.finRange B with | nil => simp | cons x xs ih => simp [ih]
          dsimp only; split_ifs with h0
          · have : (((List.finRange B).map fun k => kEntryQ B denK kTri j.val k.val).sum : ℝ) = 0 := by
              exact_mod_cast beq_iff_eq.mp h0
            linarith
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, hz j, hrow]
        have hoff : ((List.finRange B).map fun j =>
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z ((List.finRange B).filterMap fun k =>
              if j.val < k.val then
                let kij := kEntryQ B denK kTri j.val k.val
                if kij == 0 then none else some (-kij, Atom.rod j k)
              else none)).sum =
            ∑ j : Fin B, ∑ k : Fin B,
              if j.val < k.val then -(kEntryQ B denK kTri j.val k.val : ℝ) * (2 - 2 * dot (z j) (z k)) else 0 := by
          rw [← Fin.sum_univ_def]; apply Finset.sum_congr rfl; intro j _
          rw [hev_fm, ← Fin.sum_univ_def]; apply Finset.sum_congr rfl; intro k _
          by_cases hjk : j.val < k.val
          · simp only [hjk, ↓reduceIte]; split_ifs with h0
            · have : (kEntryQ B denK kTri j.val k.val : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
              rw [this]; ring
            · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, hdot j k]
          · simp [hjk]
        rw [hdiag, hoff]
        have hdot_sym : ∀ j k : Fin B, dot (z j) (z k) = dot (z k) (z j) := fun _ _ => by dsimp [dot]; ring
        have hdot_self : ∀ j : Fin B, dot (z j) (z j) = 1 := fun j => by
          have := hz j; dsimp [dot, sqNorm] at *; linarith
        have hgt1 : (∑ j : Fin B, ∑ k : Fin B,
            if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0) =
            ∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; rw [hksym k j, hdot_sym k j]
        have hgt2 : (∑ j : Fin B, ∑ k : Fin B,
            if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) =
            ∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; rw [hksym k j]
        have hsplit1 : (∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k)) =
            (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
            2 * ∑ j : Fin B, ∑ k : Fin B,
              if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0 := by
          have htri : (∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k)) =
              (∑ j : Fin B, ∑ k : Fin B, if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0) +
              (∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0) +
              (∑ j : Fin B, ∑ k : Fin B, if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _
            rcases lt_trichotomy j.val k.val with hlt | heq | hgt
            · simp [show j ≠ k from fun h => by subst h; omega, hlt, show ¬ k.val < j.val by omega]
            · have hjk : j = k := Fin.ext heq; subst hjk; simp
            · simp [show j ≠ k from fun h => by subst h; omega, show ¬ j.val < k.val by omega, hgt]
          have hd : (∑ j : Fin B, ∑ k : Fin B,
              if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0) =
              ∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single j]
            · simp [hdot_self j]
            · intro k _ hkj; simp [Ne.symm hkj]
            · simp
          rw [htri, hd, hgt1]; ring
        have hsplit2 : (∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ)) =
            (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
            2 * ∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0 := by
          have htri : (∑ j : Fin B, ∑ k : Fin B, (kEntryQ B denK kTri j.val k.val : ℝ)) =
              (∑ j : Fin B, ∑ k : Fin B, if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) +
              (∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) +
              (∑ j : Fin B, ∑ k : Fin B, if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _
            rcases lt_trichotomy j.val k.val with hlt | heq | hgt
            · simp [show j ≠ k from fun h => by subst h; omega, hlt, show ¬ k.val < j.val by omega]
            · have hjk : j = k := Fin.ext heq; subst hjk; simp
            · simp [show j ≠ k from fun h => by subst h; omega, show ¬ j.val < k.val by omega, hgt]
          have hd : (∑ j : Fin B, ∑ k : Fin B, if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) =
              ∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · simp
          rw [htri, hd, hgt2]; ring
        rw [hsplit1, hsplit2]
        have hcomb : (∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then -(kEntryQ B denK kTri j.val k.val : ℝ) * (2 - 2 * dot (z j) (z k)) else 0) =
            2 * (∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) * dot (z j) (z k) else 0) -
            2 * (∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          split_ifs <;> ring
        linarith
      have hq' : ∀ i : Fin B, sqNorm (transportPoint (apEquiv g) g.reverse q i) = 1 := fun i => by
        dsimp [transportPoint]; cases g.reverse <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hq (apEquiv g i)
        · have hi := hq (apEquiv g i)
          unfold reflectPoint sqNorm at *; rw [neg_sq]; exact hi
      rw [hrelabel_eq _ hq', hrelabel_eq q hq]
      have hdot_tr : ∀ j k : Fin B,
          dot (transportPoint (apEquiv g) g.reverse q j) (transportPoint (apEquiv g) g.reverse q k) =
          dot (q (apEquiv g j)) (q (apEquiv g k)) := fun j k => by
        dsimp [transportPoint]
        cases g.reverse
        · rfl
        · simp only [↓reduceIte, reflectPoint, dot]; ring
      simp_rw [hdot_tr]
      have hKe : ∀ j k : Fin B, kEntryQ B denK kTri j.val k.val =
          kEntryQ B denK kTri (apEquiv g j).val (apEquiv g k).val := fun j k => by
        unfold kEntryQ
        have hinv := hokK g hg j (List.mem_finRange j) k (List.mem_finRange k)
        change (kEntryInt B kTri j.val k.val : ℚ) / (denK : ℚ) =
          (kEntryInt B kTri (anchorPermFn B hB g j).val (anchorPermFn B hB g k).val : ℚ) / (denK : ℚ)
        rw [hinv]
      trans ∑ j : Fin B, ∑ k : Fin B,
          (kEntryQ B denK kTri (apEquiv g j).val (apEquiv g k).val : ℝ) *
            dot (q (apEquiv g j)) (q (apEquiv g k))
      · apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        rw [hKe j k]
      · rw [Equiv.sum_comp (apEquiv g) (fun a => ∑ k : Fin B,
            (kEntryQ B denK kTri a.val (apEquiv g k).val : ℝ) * dot (q a) (q (apEquiv g k)))]
        apply Finset.sum_congr rfl; intro j _
        exact Equiv.sum_comp (apEquiv g) (fun b =>
          (kEntryQ B denK kTri j.val b.val : ℝ) * dot (q j) (q b))
    -- Use `dihedral_iff` to show `boundaryFormF K (act g u) = boundaryFormF K u` for every `g ∈ symGroup`.
    have hF_inv : ∀ g ∈ symGroup,
        boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) (act g u) =
        boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u := by
      intro g hg
      -- Build unit anchor circle for u and relate to unit anchor circle for (act g u)
      let θ (j : Fin B) : ℝ := ∑ t : Fin B, if t.val < j.val then u t else 0
      let q (j : Fin B) : Point := (Real.cos (2 * Real.pi * θ j), Real.sin (2 * Real.pi * θ j))
      have hqu : ∀ j, sqNorm (q j) = 1 := fun j => by
        dsimp [q, sqNorm]; linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ j)]
      -- Under dihedral action `g`, `transportPoint (apEquiv g) g.reverse q` is a rigid rotation of
      -- the anchor circle of `act g u`.
      let θ' (j : Fin B) : ℝ := ∑ t : Fin B, if t.val < j.val then act g u t else 0
      -- For every j: Fin B, θ (apEquiv g j) * sign - θ (apEquiv g 0) * sign ≡ θ' j (mod 1).
      let basePh : ℝ := if g.reverse then -2 * Real.pi * θ (apEquiv g ⟨0, hB⟩)
        else 2 * Real.pi * θ (apEquiv g ⟨0, hB⟩)
      have hq_tr : ∀ j : Fin B,
          transportPoint (apEquiv g) g.reverse q j =
            (Real.cos (basePh + 2 * Real.pi * θ' j), Real.sin (basePh + 2 * Real.pi * θ' j)) := by
        intro j
        have hstep_mod : ∃ m : ℤ,
            (if g.reverse then -(θ (apEquiv g j)) else θ (apEquiv g j)) =
            (if g.reverse then -(θ (apEquiv g ⟨0, hB⟩)) else θ (apEquiv g ⟨0, hB⟩)) + θ' j + (m : ℝ) := by
          -- Induct on j.val using stepPermFn matching adjacent anchor steps.
          suffices ∀ n (hn : n < B), ∃ m : ℤ,
              (if g.reverse then -(θ (apEquiv g ⟨n, hn⟩)) else θ (apEquiv g ⟨n, hn⟩)) =
              (if g.reverse then -(θ (apEquiv g ⟨0, hB⟩)) else θ (apEquiv g ⟨0, hB⟩)) + θ' ⟨n, hn⟩ + (m : ℝ) by
            exact this j.val j.isLt
          intro n
          induction n with
          | zero =>
            intro hn0
            have h0 : θ' ⟨0, hn0⟩ = 0 :=
              Finset.sum_eq_zero fun t _ => by simp
            refine ⟨0, ?_⟩; rw [h0]; simp
          | succ n ih =>
            intro hn
            obtain ⟨m, hm⟩ := ih (by omega)
            have hθ'_step : θ' ⟨n + 1, hn⟩ = θ' ⟨n, by omega⟩ + act g u ⟨n, by omega⟩ := by
              dsimp [θ']
              have : ∀ t : Fin B, (if t.val < n + 1 then act g u t else 0) =
                  (if t.val < n then act g u t else 0) + (if t = ⟨n, by omega⟩ then act g u t else 0) := by
                intro t
                by_cases ht : t = ⟨n, by omega⟩
                · subst ht; simp
                · have hne : t.val ≠ n := fun h => ht (Fin.ext h)
                  by_cases hlt : t.val < n
                  · simp [hlt, show t.val < n + 1 by omega, ht]
                  · simp [hlt, show ¬ t.val < n + 1 by omega, ht]
              simp_rw [this, Finset.sum_add_distrib]
              simp
            have hθ_step : ∀ a : Fin B,
                θ ⟨(a.val + 1) % B, Nat.mod_lt _ hB⟩ - θ a =
                  if a.val + 1 < B then u a else u a - 1 := by
              intro a
              by_cases ha : a.val + 1 < B
              · have hfin : (⟨(a.val + 1) % B, Nat.mod_lt _ hB⟩ : Fin B) = ⟨a.val + 1, ha⟩ :=
                  Fin.ext (Nat.mod_eq_of_lt ha)
                rw [hfin]
                dsimp [θ]
                have : ∀ t : Fin B, (if t.val < a.val + 1 then u t else 0) -
                    (if t.val < a.val then u t else 0) = if t = a then u t else 0 := by
                  intro t
                  by_cases ht : t = a
                  · subst ht; simp
                  · have hne : t.val ≠ a.val := fun h => ht (Fin.ext h)
                    by_cases hlt : t.val < a.val
                    · simp [hlt, show t.val < a.val + 1 by omega, ht]
                    · simp [hlt, show ¬ t.val < a.val + 1 by omega, ht]
                rw [← Finset.sum_sub_distrib]; simp_rw [this]; simp [ha]
              · have ha_eq : a.val + 1 = B := by omega
                have hfin : (⟨(a.val + 1) % B, Nat.mod_lt _ hB⟩ : Fin B) = ⟨0, hB⟩ :=
                  Fin.ext (by change (a.val + 1) % B = 0; rw [ha_eq, Nat.mod_self])
                rw [hfin]
                dsimp [θ]
                simp only [↓reduceIte, Finset.sum_const_zero, zero_sub, ha]
                have hpart : (∑ t : Fin B, if t.val < a.val then u t else 0) + u a = ∑ t : Fin B, u t := by
                  have : ∀ t : Fin B, (if t.val < a.val then u t else 0) + (if t = a then u t else 0) = u t := by
                    intro t
                    by_cases ht : t = a
                    · subst ht; simp
                    · have : t.val < a.val := by have := t.isLt; have := Fin.val_ne_of_ne ht; omega
                      simp [ht, this]
                  have hua : u a = ∑ t : Fin B, if t = a then u t else 0 := by simp
                  rw [hua, ← Finset.sum_add_distrib]
                  simp_rw [this]
                linarith
            cases hrev : g.reverse
            · -- Rotation: apEquiv g n = (n + p) % B, apEquiv g (n+1) = (apEquiv g n + 1) % B, spEquiv g n = apEquiv g n
              simp only [hrev, Bool.false_eq_true, ↓reduceIte] at hm ⊢
              have hap_eq : apEquiv g ⟨n, by omega⟩ = spEquiv g ⟨n, by omega⟩ := by
                apply Fin.ext; dsimp [apEquiv, spEquiv, anchorPermFn, stepPermFn]; simp [hrev]
              have hnext : apEquiv g ⟨n + 1, hn⟩ = ⟨((apEquiv g ⟨n, by omega⟩).val + 1) % B, Nat.mod_lt _ hB⟩ := by
                apply Fin.ext; dsimp [apEquiv, anchorPermFn]; simp only [hrev, Bool.false_eq_true, ↓reduceIte]
                have : n + 1 + g.param = (n + g.param) + 1 := by omega
                rw [this, Nat.add_mod]
                conv_rhs => rw [Nat.add_mod]
                rw [Nat.mod_mod]
              rw [hnext, hθ'_step]
              have hst := hθ_step (apEquiv g ⟨n, by omega⟩)
              by_cases hl : (apEquiv g ⟨n, by omega⟩).val + 1 < B
              · simp only [hl, ↓reduceIte] at hst
                refine ⟨m, ?_⟩
                dsimp [act]; rw [← hap_eq]; linarith
              · simp only [hl, ↓reduceIte] at hst
                refine ⟨m - 1, ?_⟩
                dsimp [act]; rw [← hap_eq]; push_cast; linarith
            · -- Reflection: apEquiv g n = (p - n) % B, spEquiv g n = (p - n - 1) % B = apEquiv g (n + 1).
              simp only [hrev, ↓reduceIte] at hm ⊢
              have hap_next : apEquiv g ⟨n + 1, hn⟩ = spEquiv g ⟨n, by omega⟩ := by
                apply Fin.ext; dsimp [apEquiv, spEquiv, anchorPermFn, stepPermFn]; simp only [hrev, ↓reduceIte]
                have hp := Nat.mod_lt g.param hB
                have : g.param % B + 2 * B - n - 1 = (g.param % B + B - (n + 1)) + B := by omega
                rw [this, Nat.add_mod_right]
              have hap_cur : apEquiv g ⟨n, by omega⟩ = ⟨((spEquiv g ⟨n, by omega⟩).val + 1) % B, Nat.mod_lt _ hB⟩ := by
                apply Fin.ext; dsimp [apEquiv, spEquiv, anchorPermFn, stepPermFn]; simp only [hrev, ↓reduceIte]
                have hp := Nat.mod_lt g.param hB
                have hmod : (g.param % B + 2 * B - n - 1) % B + 1 ≡ g.param % B + B - n [MOD B] := by
                  have h1 : (g.param % B + 2 * B - n - 1) + 1 = (g.param % B + B - n) + B := by omega
                  calc (g.param % B + 2 * B - n - 1) % B + 1
                      ≡ (g.param % B + 2 * B - n - 1) + 1 [MOD B] := Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
                    _ = (g.param % B + B - n) + B := h1
                    _ ≡ g.param % B + B - n [MOD B] := by simp [Nat.ModEq]
                exact hmod.symm
              rw [hap_next, hθ'_step]
              have hst := hθ_step (spEquiv g ⟨n, by omega⟩)
              rw [← hap_cur] at hst
              by_cases hl : (spEquiv g ⟨n, by omega⟩).val + 1 < B
              · simp only [hl, ↓reduceIte] at hst
                refine ⟨m, ?_⟩
                dsimp [act]; linarith
              · simp only [hl, ↓reduceIte] at hst
                refine ⟨m - 1, ?_⟩
                dsimp [act]; push_cast; linarith
        obtain ⟨m, hm⟩ := hstep_mod
        dsimp [transportPoint, q, basePh]
        cases hrev : g.reverse <;> simp only [hrev, Bool.false_eq_true, ↓reduceIte, reflectPoint] at hm ⊢
        · have harg : 2 * Real.pi * θ (apEquiv g j) =
              2 * Real.pi * θ (apEquiv g ⟨0, hB⟩) + 2 * Real.pi * θ' j + (m : ℝ) * (2 * Real.pi) := by
            linarith [congrArg (2 * Real.pi * ·) hm]
          rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        · have harg : -(2 * Real.pi * θ (apEquiv g j)) =
              -2 * Real.pi * θ (apEquiv g ⟨0, hB⟩) + 2 * Real.pi * θ' j + (m : ℝ) * (2 * Real.pi) := by
            linarith [congrArg (2 * Real.pi * ·) hm]
          apply Prod.ext
          · rw [← Real.cos_neg, harg, Real.cos_add_int_mul_two_pi]
          · rw [← Real.sin_neg, harg, Real.sin_add_int_mul_two_pi]
      have h1 := eval_buildKTerms_eq_boundaryFormF (denK := denK) kTri u 0 q (fun j => by simp [q, θ])
      have h2 := eval_buildKTerms_eq_boundaryFormF (denK := denK) kTri (act g u) basePh
        (transportPoint (apEquiv g) g.reverse q) hq_tr
      have h3 := hK_inv_eval g hg q hqu
      -- Also witness `SharedSchurKernel.dihedral_iff` directly on `buildKTerms`
      have _ := (dihedral_iff (apEquiv g) g.reverse (buildKTerms B denK kTri) Finset.univ rhsTarget)
      linarith
    -- Maximize score(g) = ∑_j c0[j] * act g u j over nonempty finite list symGroup.
    let score (g : DihedralElem) : ℝ := ∑ j : Fin B, (symC0.getD j.val 0 : ℝ) * act g u j
    have hne : symGroup ≠ [] := by
      intro hnil; rw [hnil] at hemp; simp at hemp
    have hex_max : ∃ gStar ∈ symGroup, ∀ g ∈ symGroup, score g ≤ score gStar := by
      have hne_fin : symGroup.toFinset.Nonempty := by
        rcases List.exists_mem_of_ne_nil symGroup hne with ⟨g0, hg0⟩
        exact ⟨g0, List.mem_toFinset.mpr hg0⟩
      obtain ⟨gStar, hgStar, hmax⟩ := Finset.exists_max_image symGroup.toFinset score hne_fin
      exact ⟨gStar, List.mem_toFinset.mp hgStar, fun g hg => hmax g (List.mem_toFinset.mpr hg)⟩
    obtain ⟨gStar, hgStar, hmax⟩ := hex_max
    refine ⟨act gStar u, fun i => hu0 _, fun i => huH _, ?_, ?_, ?_⟩
    · exact (Equiv.sum_comp (spEquiv gStar) u).trans hsum
    · intro c hc
      rcases List.mem_map.mp hc with ⟨h, hh, rfl⟩
      -- By closure, ∃ g3 ∈ symGroup with spEquiv g3 = spEquiv gStar ∘ spEquiv h
      have hcl := List.contains_iff_mem.mp (hokCl gStar hgStar h hh)
      rcases List.mem_map.mp hcl with ⟨g3, hg3, hvecEq⟩
      have hspEq : ∀ j : Fin B, spEquiv g3 j = spEquiv gStar (spEquiv h j) := by
        intro j
        apply Fin.ext
        have hget := congrArg (fun l => l[j.val]?) hvecEq
        have hjLen : j.val < (List.finRange B).length := by simp [j.isLt]
        simp only [List.getElem?_map, List.getElem?_eq_getElem hjLen, List.getElem_finRange,
          Option.map_some, Option.some.injEq] at hget
        exact hget
      -- Compute c_sh(h)^T (act gStar u) = score g3 ≤ score gStar = c0^T (act gStar u).
      have hfind : ∀ i : Fin B,
          ((List.finRange B).find? fun j => stepPermFn B hB h j == i) = some ((spEquiv h).symm i) := by
        intro i
        have hp : ∀ j : Fin B, (stepPermFn B hB h j == i) = true ↔ j = (spEquiv h).symm i := by
          intro j
          rw [beq_iff_eq]
          change spEquiv h j = i ↔ j = (spEquiv h).symm i
          exact (Equiv.eq_symm_apply (spEquiv h)).symm
        cases hf : (List.finRange B).find? (fun j => stepPermFn B hB h j == i) with
        | none =>
          have hno := List.find?_eq_none.mp hf ((spEquiv h).symm i) (List.mem_finRange _)
          exact False.elim (hno ((hp _).mpr rfl))
        | some j0 =>
          have hokj := List.find?_some hf
          exact congrArg some ((hp j0).mp hokj)
      have hcut_eq : (∑ i : Fin B,
          (((symC0.getD i.val 0 : ℚ) -
            match (List.finRange B).find? fun j => stepPermFn B hB h j == i with
            | some j => (symC0.getD j.val 0 : ℚ) | none => 0 : ℚ) : ℝ) * act gStar u i) =
          score gStar - score g3 := by
        have hterm : ∀ i : Fin B,
            (((symC0.getD i.val 0 : ℚ) -
              match (List.finRange B).find? fun j => stepPermFn B hB h j == i with
              | some j => (symC0.getD j.val 0 : ℚ) | none => 0 : ℚ) : ℝ) * act gStar u i =
            (symC0.getD i.val 0 : ℝ) * act gStar u i -
              (symC0.getD ((spEquiv h).symm i).val 0 : ℝ) * act gStar u i := by
          intro i; rw [hfind i]; push_cast; ring
        simp_rw [hterm, Finset.sum_sub_distrib]
        congr 1
        rw [← Equiv.sum_comp (spEquiv h)]
        apply Finset.sum_congr rfl; intro j _
        simp only [Equiv.symm_apply_apply, act, hspEq j]
      rw [hcut_eq]
      linarith [hmax g3 hg3]
    · rw [hF_inv gStar hgStar]; exact hF

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **Main K5 Schur-RLT Exclusion Theorem**:
every certificate verified by `checkSchurRLTCert` excludes every geometric realization
via `SharedSchurKernel.Block.downward`, `SharedSchurKernel.dihedral_iff`,
`SignedCircleTangent.pair_sum_lower` / Eq. (20), `HermitianSchur.checkSymmetricInt_sound`,
and binary hyperplane split-tree induction. -/
theorem schur_rlt_excluded (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert cert = true) (R : SchurRLTRealization cert) :
    False := by
  unfold checkSchurRLTCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hok : checkSchurHeaderGuard cert = true := by
    simpa [Bool.not_eq_true'] using hbad
  unfold checkSchurHeaderGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨hhdr, hAncOk⟩, hFaceOk⟩, hRodPos⟩
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, _⟩, _⟩, _⟩, hfacesOk⟩, hUposQ⟩, hUhalfQ⟩, hHposQ⟩, hHhalfQ⟩, hHsinInt⟩, hdenY⟩, _⟩, _⟩, _⟩, _⟩
  cases hsym : checkDihedralGroup cert.B cert.kTri cert.symGroup cert.symC0 with
  | none => simp [hsym] at hchk
  | some symCuts =>
    simp only [hsym, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hblock, htree⟩
    -- Step 1: Downward Schur bound via `SharedSchurKernel.Block.downward`
    have hdown := Block.downward (b := schurBlock cert) hblock R.z
    have hKeq := eval_buildKTerms_eq_boundaryFormF (denK := cert.denK) cert.kTri R.u R.phase
      (R.z ∘ Fin.castAdd (cert.n + cert.faces.size)) R.anchor_polar
    -- Bound Q(y) ≤ (rodSum / denY) * U^2
    set rodSum : Int :=
      (List.range cert.B).foldl (fun acc j =>
        acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
      (List.range cert.faces.size).foldl (fun acc fi =>
        acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
          cert.faceRodW.getD (3 * fi + 2) 0) 0
    have hQ_le : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (buildQTerms cert) ≤
        (((rodSum : ℚ) / (cert.denY : ℚ)) * cert.U ^ 2 : ℚ) := by
      have hBpos : 0 < cert.B := by omega
      have hdYpos : (0 : ℝ) < (cert.denY : ℝ) := Nat.cast_pos.mpr hdenY
      set N := cert.B + (cert.n + cert.faces.size)
      have hN_eq : N = cert.B + (cert.n + cert.faces.size) := rfl
      set dY : ℚ := (cert.denY : ℚ)
      have hev_flat : ∀ {α : Type} (f : α → Terms N) (l : List α),
          DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (l.flatMap f) =
            (l.map fun x => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (f x)).sum := by
        intro α f l; induction l with
        | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        | cons x xs ih => simp [List.flatMap_cons, eval_append, ih]
      have hfoldInt : ∀ (l : List Nat) (f : Nat → Int) (acc : Int),
          l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
        intro l f; induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      have hanc_le : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.B).flatMap fun j =>
            let w0 : ℚ := (cert.ancRodW.getD (2 * j) 0 : ℚ) / dY
            let w1 : ℚ := (cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY
            (match mkFin? N j, mkFin? N (cert.B + j) with
              | some a, some b => if w0 == 0 then [] else [(w0, .rod a b)] | _, _ => []) ++
            (match mkFin? N j, mkFin? N (cert.B + (j + 1) % cert.B) with
              | some a, some b => if w1 == 0 then [] else [(w1, .rod a b)] | _, _ => [])) ≤
          (((List.range cert.B).foldl (fun acc j =>
            acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) /
            (cert.denY : ℝ) * R.r ^ 2 := by
        rw [hev_flat]
        have hf : (List.range cert.B).foldl (fun acc j =>
            acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 =
            ((List.range cert.B).map fun j => cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.B) (fun j => cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0
        rw [hf]
        have hcast : ((((List.range cert.B).map fun j =>
            cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) /
              (cert.denY : ℝ) * R.r ^ 2 =
            ((List.range cert.B).map fun j =>
              ((cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ) +
               (cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun j => cert.ancRodW.getD (2 * j) 0 +
              cert.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) / (cert.denY : ℝ) * R.r ^ 2 =
              (l.map fun j => ((cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ) +
                (cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hcast]
        refine list_map_sum_le (List.range cert.B) _ _ fun j hj => ?_
        have hjB : j < cert.B := List.mem_range.mp hj
        have hmod : (j + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
        rw [eval_append]
        simp only [mkFin?, show j < N by omega, show cert.B + j < N by omega,
          show cert.B + (j + 1) % cert.B < N by omega, ↓reduceDIte]
        have hev0 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((cert.ancRodW.getD (2 * j) 0 : ℚ) / dY == 0) = true then []
             else [((cert.ancRodW.getD (2 * j) 0 : ℚ) / dY,
               Atom.rod ⟨j, by omega⟩ ⟨cert.B + j, by omega⟩)]) =
            ((cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + j, by omega⟩) := by
          split_ifs with h0
          · have : ((cert.ancRodW.getD (2 * j) 0 : ℚ) / dY : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dY] at this; rw [this, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, dY]
        have hev1 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY == 0) = true then []
             else [((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY,
               Atom.rod ⟨j, by omega⟩ ⟨cert.B + (j + 1) % cert.B, by omega⟩)]) =
            ((cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + (j + 1) % cert.B, by omega⟩) := by
          split_ifs with h0
          · have : ((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dY] at this; rw [this, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, dY]
        rw [hev0, hev1, ← R.anchor_rod_eq ⟨j, hjB⟩ (by dsimp; omega) (by dsimp; omega)]
        have hsNN : 0 ≤ (cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ) +
            (cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ) := by
          rw [← add_div]; exact div_nonneg (by exact_mod_cast hAncOk j hjB) hdYpos.le
        nlinarith [R.anchor_rod_le ⟨j, hjB⟩ (by omega)]
      have hfac_le : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.faces.size).flatMap fun fi =>
            let (u, v, w) := cert.faces.getD fi (0, 0, 0)
            let w0 : ℚ := (cert.faceRodW.getD (3 * fi) 0 : ℚ) / dY
            let w1 : ℚ := (cert.faceRodW.getD (3 * fi + 1) 0 : ℚ) / dY
            let w2 : ℚ := (cert.faceRodW.getD (3 * fi + 2) 0 : ℚ) / dY
            let wf := cert.B + cert.n + fi
            let mkR (wt : ℚ) (c : Nat) : Terms N :=
              match mkFin? N wf, mkFin? N (cert.B + c) with
              | some a, some b => if wt == 0 then [] else [(wt, .rod a b)] | _, _ => []
            mkR w0 u ++ mkR w1 v ++ mkR w2 w) ≤
          (((List.range cert.faces.size).foldl (fun acc fi =>
            acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
              cert.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) /
            (cert.denY : ℝ) * R.r ^ 2 := by
        rw [hev_flat]
        have hf : (List.range cert.faces.size).foldl (fun acc fi =>
            acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
              cert.faceRodW.getD (3 * fi + 2) 0) 0 =
            ((List.range cert.faces.size).map fun fi =>
              cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
                cert.faceRodW.getD (3 * fi + 2) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.faces.size) (fun fi =>
              cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
                cert.faceRodW.getD (3 * fi + 2) 0) 0
        rw [hf]
        have hcast : ((((List.range cert.faces.size).map fun fi =>
            cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
              cert.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) / (cert.denY : ℝ) * R.r ^ 2 =
            ((List.range cert.faces.size).map fun fi =>
              ((cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
               (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
               (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun fi => cert.faceRodW.getD (3 * fi) 0 +
              cert.faceRodW.getD (3 * fi + 1) 0 + cert.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) /
              (cert.denY : ℝ) * R.r ^ 2 =
              (l.map fun fi => ((cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
                (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
                (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hcast]
        refine list_map_sum_le (List.range cert.faces.size) _ _ fun fi hfi => ?_
        have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
        have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
        have hvb := hfacesOk _ (Array.getElem_mem_toList hfiF)
        rw [hfget]; dsimp only
        rcases htri : cert.faces[fi] with ⟨u, v, w⟩
        rw [htri] at hvb
        dsimp only at hvb
        rw [eval_append, eval_append]
        have hevR : ∀ (wt : Int) (c : Nat) (hc : cert.B + c < N),
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
              (match mkFin? N (cert.B + cert.n + fi), mkFin? N (cert.B + c) with
               | some a, some b => if ((wt : ℚ) / dY == 0) = true then [] else [((wt : ℚ) / dY, Atom.rod a b)]
               | _, _ => []) =
            ((wt : ℝ) / (cert.denY : ℝ)) * sqDist (R.z ⟨cert.B + cert.n + fi, by omega⟩) (R.z ⟨cert.B + c, hc⟩) := by
          intro wt c hc
          simp only [mkFin?, show cert.B + cert.n + fi < N by omega, hc, ↓reduceDIte]
          split_ifs with h0
          · have : ((wt : ℚ) / dY : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dY] at this; rw [this, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, dY]
        rw [hevR _ u (by omega), hevR _ v (by omega), hevR _ w (by omega)]
        have hfeq := R.face_rod_eq ⟨fi, hfiF⟩
        have hfle := R.face_rod_le ⟨fi, hfiF⟩
        simp only [Fin.getElem_fin, htri] at hfeq hfle
        rw [← (hfeq (by omega) (by omega) (by omega)).1, ← (hfeq (by omega) (by omega) (by omega)).2]
        have hsNN : 0 ≤ (cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
            (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
            (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ) := by
          have : (cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
              (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
              (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ) =
              ((cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
                cert.faceRodW.getD (3 * fi + 2) 0 : Int) : ℝ) / (cert.denY : ℝ) := by push_cast; ring
          rw [this]; exact div_nonneg (by exact_mod_cast hFaceOk fi hfiF) hdYpos.le
        nlinarith [hfle (by omega)]
      unfold buildQTerms; rw [eval_append]
      have hr2 : R.r ^ 2 ≤ (cert.U : ℝ) ^ 2 := by
        rw [pow_two, pow_two]; exact mul_self_le_mul_self R.r_pos.le R.r_le_U
      have hrodNN : (0 : ℝ) ≤ (rodSum : ℝ) / (cert.denY : ℝ) :=
        div_nonneg (by exact_mod_cast hRodPos.le) hdYpos.le
      have hmono := mul_le_mul_of_nonneg_left hr2 hrodNN
      have hadd_div : ((((List.range cert.B).foldl (fun acc j =>
          acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) / (cert.denY : ℝ)) * R.r ^ 2 +
          ((((List.range cert.faces.size).foldl (fun acc fi =>
          acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
            cert.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) / (cert.denY : ℝ)) * R.r ^ 2 =
          ((rodSum : ℝ) / (cert.denY : ℝ)) * R.r ^ 2 := by
        dsimp [rodSum]; push_cast; ring
      have hcast_rhs : ((((rodSum : ℚ) / (cert.denY : ℚ)) * cert.U ^ 2 : ℚ) : ℝ) =
          ((rodSum : ℝ) / (cert.denY : ℝ)) * (cert.U : ℝ) ^ 2 := by
        push_cast; rfl
      rw [hcast_rhs]
      exact (add_le_add hanc_le hfac_le).trans (by linarith [hadd_div, hmono])
    have hF_le : boundaryFormF (fun j k => (kEntryQ cert.B cert.denK cert.kTri j.val k.val : ℝ)) R.u ≤
        ((((rodSum : ℚ) / (cert.denY : ℚ)) * cert.U ^ 2 : ℚ) : ℝ) := by
      dsimp [schurBlock] at hdown
      linarith [hdown, hKeq, hQ_le]
    -- Step 2: u_i ≤ H from sin(π * H) > U ≥ r
    have hHsin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.H : ℝ)) := by
      have hu := (FixedIv.ofRat_contains cert.U).2
      have hs := (FixedIv.sin_contains (FixedIv.mul_contains FixedIv.pi_contains (FixedIv.ofRat_contains cert.H))).1
      have hlt : ((FixedIv.ofRat cert.U).hi : ℝ) / (S : ℝ) <
          ((FixedIv.sin (FixedIv.mul FixedIv.pi (FixedIv.ofRat cert.H))).lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hHsinInt) S_pos_real
      linarith
    have huH : ∀ i : Fin cert.B, R.u i ≤ (cert.H : ℝ) := by
      intro i
      have h1 := R.u_le_arcsin i
      have h2 : Real.arcsin R.r ≤ Real.arcsin (Real.sin (Real.pi * (cert.H : ℝ))) :=
        Real.arcsin_le_arcsin (R.r_le_U.trans hHsin.le)
      have hH0 : (0 : ℝ) < (cert.H : ℝ) := by exact_mod_cast hHposQ
      have hHhalf : (cert.H : ℝ) < 1 / 2 := by
        have h' : (cert.H : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hHhalfQ
        norm_num at h'; exact h'
      rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at h2
      nlinarith [Real.pi_pos]
    -- Step 3: Dihedral fundamental-domain reduction
    obtain ⟨u', hu'0, hu'H, hu'Sum, hu'Cuts, hu'F⟩ :=
      dihedral_fundamental_domain (denK := cert.denK) (by omega) cert.kTri cert.symGroup cert.symC0
        hsym R.u R.u_nonneg huH R.u_sum hF_le
    -- Step 4: Binary hyperplane split-tree contradiction.
    exact checkHyperplaneTree_sound cert.tree symCuts htree u' hu'0 hu'H hu'Sum hu'Cuts hu'F

end

end DiskCovering.N30.Lower.Energy.SchurRLT
