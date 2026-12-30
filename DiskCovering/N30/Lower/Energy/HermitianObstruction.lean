module

public import DiskCovering.N30.Root.Comparison
public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Geometry.ShortTurnPath
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.Energy.Graph.ClosedTurnGaps

@[expose] public section

/-!
Unified K5 Hermitian obstruction checker and complete kernel soundness proof,
covering both full-cut / full-cut Hermitian certificates (`del_cuts`, `avor_cuts`,
`cap_W`, `cap_c`, `orient_w`, anchor-footprint tangents, convex winding) and
ordered-anchor-phase (`OHP`) split-tree certificates with `8`-hop DBM lifting.

All Hermitian positive-semidefiniteness checks call
`DiskCovering.Energy.Schur.Exact.HermitianSchur.check` directly, which executes
in precompiled native C via `HermitianSchurBridge`'s `@[csimp]` theorem with
zero duplicated Schur code.
-/

namespace DiskCovering.N30.Lower.Energy.HermitianObstruction

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ radius_lt_upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (upperRadius_pos upperRadius_lt_half)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos)
open DiskCovering.N30.Lower.Geometry.ShortTurnPath (prefix_eq_turn_of_edge_bound)
open DiskCovering.Energy.Schur.Exact.HermitianSchur (Atom Terms)
open DiskCovering.Energy.Analytic.CircleAnchorArea (sineArea_lower_two_pi_concave)
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.SignedAngle
open DiskCovering.Geometry.Basic.PrincipalAngleLift
open scoped BigOperators Classical

/-! ### Section 1: Fixed Constants and Certificate Data Structures -/

/-- Integer radian quantization scale (`10^8` ticks per radian) for DBM bounds. -/
def angleScale : Int := 100000000

/-- Grid step (`10^-3` rad = `10^5` ticks) for secant-trigonometric arc bounds. -/
def arcStep : Int := 100000

/-- Certified lower integer bound on `2π * angleScale`. -/
def tauLo : Int := fdivPos (FixedIv.twoPi.lo * angleScale) S

/-- Certified upper integer bound on `2π * angleScale`. -/
def tauHi : Int := cdivPos (FixedIv.twoPi.hi * angleScale) S

/-- Certified rational upper bound on equilateral triangle area `A0 = 3√3 / 4`. -/
def a0HiQ : ℚ := 12990381056766579702 / 10 ^ 19

/-- Convert the lower endpoint of a `FixedIv` to an exact rational `lo / S`. -/
def fixedLoQ (iv : FixedIv) : ℚ := (iv.lo : ℚ) / (S : ℚ)

/-- Convert the upper endpoint of a `FixedIv` to an exact rational `hi / S`. -/
def fixedHiQ (iv : FixedIv) : ℚ := (iv.hi : ℚ) / (S : ℚ)

/-- Oriented CCW triangle face `(u, v, w)` on vertex indices `0..n-1`. -/
abbrev TriFace := Nat × Nat × Nat

/-- Local Delaunay empty-circle cut `(1/3)(|W-u|²+|W-v|²+|W-w|²) - |W-x|² ≤ 0`. -/
structure DelCut where
  faceIdx : Nat
  center : Nat
  weight : Int
  deriving DecidableEq, Repr

/-- Local anchor Voronoi cut `(1/2)(|a_j-O_j|²+|a_j-O_{j+1}|²) - |a_j-x|² ≤ 0`. -/
structure AvorCut where
  anchor : Nat
  center : Nat
  weight : Int
  deriving DecidableEq, Repr

/-- Anchor-footprint radial tangent inequality `|X|² ≥ U² a_h + c_h |a_{j-1}-a_j|²`. -/
structure FootprintTangent where
  node : Nat
  owner : Nat
  hops : Nat
  t : ℚ
  R : ℚ
  weight : Int
  cFloor : ℚ
  deriving DecidableEq, Repr

/-- Ordered-anchor trigonometric phase row `(i < j, a cos + b sin - m (θ_j - θ_i))`. -/
structure ArcRow where
  i : Nat
  j : Nat
  a : Int
  b : Int
  m : Int
  deriving DecidableEq, Repr

/-- Nonnegative dual DBM flow `(i, j, weight)` paying linear angle terms. -/
structure ArcFlow where
  i : Nat
  j : Nat
  weight : Int
  deriving DecidableEq, Repr

/-- Unified leaf certificate covering both full-cut full-cut and OHP Hermitian forms. -/
structure HermitianLeaf where
  den : Nat
  chordPrice : ℚ
  ancRodW : Array Int
  faceRodW : Array Int
  ancDiag : Array Int
  muO : Int
  nuS : Int
  orientW : Array Int
  capWW : Array Int
  capCW : Array Int
  tangents : List FootprintTangent
  delCuts : List DelCut
  avorCuts : List AvorCut
  arcScale : Nat
  arcRows : List ArcRow
  arcFlows : List ArcFlow
  deriving DecidableEq, Repr

/-- Binary DBM angle-box split tree unifying both full-cut and OHP tree encodings. -/
inductive HermitianTree where
  | empty
  | leaf (data : HermitianLeaf)
  | split (a b : Nat) (cut : Int) (left right : HermitianTree)
  deriving DecidableEq, Repr

/-- Complete K5 Hermitian obstruction certificate for one triangulation `(n, B, K, d)`. -/
structure HermitianCert where
  n : Nat
  B : Nat
  K : Nat
  d : Nat
  U : ℚ
  capTurn : ℚ
  faces : Array TriFace
  word : Array Nat
  k1Faces : Array TriFace
  isoShift : Nat
  isoMirror : Bool
  isoMap : Array Nat
  isoInv : Array Nat
  tree : HermitianTree
  deriving DecidableEq, Repr

/-! ### Section 2: Combinatorial Triangulation Audit & `K1 word↔faces` Isomorphism -/

/-- Canonical cyclic rotation of an oriented triple, optionally reflected. -/
def canonFace (f : TriFace) (mirror : Bool) : TriFace :=
  let (a, b, c) := if mirror then (f.1, f.2.2, f.2.1) else f
  if a ≤ b && a ≤ c then (a, b, c)
  else if b ≤ a && b ≤ c then (b, c, a)
  else (c, a, b)

/-- Count directed edge occurrences in a list of oriented faces. -/
def edgeCountIn (faces : List TriFace) (u v : Nat) : Nat :=
  faces.foldl (fun acc f =>
    let (a, b, c) := f
    acc + (if a == u && b == v then 1 else 0) +
      (if b == u && c == v then 1 else 0) +
      (if c == u && a == v then 1 else 0)) 0

/-- Exact combinatorial planar triangulation check (Euler `F = 2n - B - 2`,
CCW outer owner cycle `0..B-1`, CCW shell cycle `B..B+K-1`). -/
def auditPlanarTriangulation (n B K : Nat) (faces : Array TriFace) : Bool :=
  let fl := faces.toList
  let iii := fl.filter fun (u, v, w) => B ≤ u && B ≤ v && B ≤ w
  3 ≤ B && B < n && 3 ≤ K && K < n - B &&
  faces.size == 2 * n - B - 2 &&
  fl.all (fun (u, v, w) => u < n && v < n && w < n && u != v && v != w && u != w) &&
  (List.range B).all (fun j =>
    let jn := (j + 1) % B
    edgeCountIn fl j jn == 1 && edgeCountIn fl jn j == 0) &&
  fl.all (fun (u, v, w) =>
    [(u, v), (v, w), (w, u)].all fun (a, b) =>
      let isBnd := a < B && b == (a + 1) % B
      if isBnd then edgeCountIn fl a b == 1 && edgeCountIn fl b a == 0
      else edgeCountIn fl a b == 1 && edgeCountIn fl b a == 1) &&
  (List.range K).all (fun i =>
    let u := B + i
    let v := B + (i + 1) % K
    edgeCountIn iii u v == 1 && edgeCountIn iii v u == 0) &&
  iii.all (fun (u, v, w) =>
    [(u, v), (v, w), (w, u)].all fun (a, b) =>
      let isSh := B ≤ a && a < B + K && b == B + (a - B + 1) % K
      if isSh then edgeCountIn iii a b == 1 && edgeCountIn iii b a == 0
      else edgeCountIn iii a b == 1 && edgeCountIn iii b a == 1)

/-- Check that `word` matches the exact `SOO` face count per shell vertex. -/
def checkWordMatchesFaces (B K : Nat) (word : Array Nat) (faces : Array TriFace) : Bool :=
  word.size == K &&
  word.toList.sum == B &&
  (List.range K).all fun k =>
    let cnt := faces.toList.foldl (fun acc (u, v, w) =>
      let oCnt := (if u < B then 1 else 0) + (if v < B then 1 else 0) + (if w < B then 1 else 0)
      if oCnt == 2 && (u == B + k || v == B + k || w == B + k) then acc + 1 else acc) 0
    cnt == word.getD k 0

/-- Check an explicit finite graph isomorphism between `k1Faces` and `entryFaces`
preserving boundary cyclic order `0..B-1` up to `(shift, mirror)`. -/
def checkK1FaceIso (n B : Nat) (k1Faces entryFaces : Array TriFace)
    (shift : Nat) (mirror : Bool) (isoMap isoInv : Array Nat) : Bool :=
  0 < B && B ≤ n &&
  isoMap.size == n && isoInv.size == n &&
  k1Faces.size == entryFaces.size &&
  (List.range n).all (fun i =>
    let y := isoMap.getD i n
    let x := isoInv.getD i n
    y < n && x < n && isoInv.getD y n == i && isoMap.getD x n == i) &&
  (List.range B).all (fun j =>
    let target := if mirror then (shift % B + B - j % B) % B else (shift + j) % B
    isoMap.getD j n == target) &&
  let c2 := entryFaces.toList.map fun f => canonFace f mirror
  let c1m := k1Faces.toList.map fun (a, b, c) =>
    canonFace (isoMap.getD a n, isoMap.getD b n, isoMap.getD c n) false
  c1m.all (fun f => c2.contains f) && c2.all (fun f => c1m.contains f)

/-- Soundness of `checkK1FaceIso`: yields a genuine `Fin n ≃ Fin n` preserving
boundary cyclic order and matching canonicalized face sets. -/
theorem k1FaceIso_sound {n B : Nat} {k1Faces entryFaces : Array TriFace}
    {shift : Nat} {mirror : Bool} {isoMap isoInv : Array Nat}
    (h : checkK1FaceIso n B k1Faces entryFaces shift mirror isoMap isoInv = true) :
    ∃ e : Fin n ≃ Fin n,
      (∀ j : Fin n, j.val < B →
        (e j).val = if mirror then (shift % B + B - j.val % B) % B else (shift + j.val) % B) ∧
      (∀ f ∈ k1Faces.toList,
        canonFace (isoMap.getD f.1 n, isoMap.getD f.2.1 n, isoMap.getD f.2.2 n) false ∈
          entryFaces.toList.map (fun g => canonFace g mirror)) := by
  simp only [checkK1FaceIso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hbij⟩, hbnd⟩, ⟨hfwd, _⟩⟩
  have hltM : ∀ i : Fin n, isoMap.getD i.val n < n := fun i => (hbij i.val i.isLt).1.1.1
  have hltI : ∀ i : Fin n, isoInv.getD i.val n < n := fun i => (hbij i.val i.isLt).1.1.2
  refine ⟨{
    toFun := fun i => ⟨isoMap.getD i.val n, hltM i⟩
    invFun := fun i => ⟨isoInv.getD i.val n, hltI i⟩
    left_inv := fun i => Fin.ext (hbij i.val i.isLt).1.2
    right_inv := fun i => Fin.ext (hbij i.val i.isLt).2
  }, ?_, ?_⟩
  · intro j hj
    exact hbnd j.val hj
  · intro f hf
    have hmem : canonFace (isoMap.getD f.1 n, isoMap.getD f.2.1 n, isoMap.getD f.2.2 n) false ∈
        k1Faces.toList.map (fun g => canonFace (isoMap.getD g.1 n, isoMap.getD g.2.1 n, isoMap.getD g.2.2 n) false) :=
      List.mem_map.mpr ⟨f, hf, rfl⟩
    exact List.contains_iff_mem.mp (hfwd _ hmem)

/-! ### Section 3: 8-Hop Unit-Rod Distance Bounds, `ShortTurnPath`, and DBM Closure -/

/-- All unit-radius rods `(u, v)` in the `B + n + F` node graph. -/
def unitRods (n B : Nat) (faces : Array TriFace) : List (Nat × Nat) :=
  let anc := (List.range B).flatMap fun j =>
    [(j, B + j), (j, B + (j + 1) % B)]
  let fac := (List.range faces.size).flatMap fun fi =>
    let (u, v, w) := faces.getD fi (0, 0, 0)
    [(B + n + fi, B + u), (B + n + fi, B + v), (B + n + fi, B + w)]
  anc ++ fac

/-- One relaxation sweep updating hop distances along all undirected unit rods. -/
def relaxHopStep (rods : List (Nat × Nat)) (dist : Array Nat) : Array Nat :=
  rods.foldl (fun d (u, v) =>
    let du := d.getD u 99
    let dv := d.getD v 99
    let d1 := if du + 1 < dv then d.set! v (du + 1) else d
    let du1 := d1.getD u 99
    let dv1 := d1.getD v 99
    if dv1 + 1 < du1 then d1.set! u (dv1 + 1) else d1) dist

/-- Compute hop-distance upper bounds from `src` up to `maxHops` sweeps. -/
def computeHopDists (nNodes src maxHops : Nat) (rods : List (Nat × Nat)) : Array Nat :=
  let init := (Array.replicate nNodes 99).set! src 0
  (List.range maxHops).foldl (fun d _ => relaxHopStep rods d) init

/-- Certified upper integer bound on `2 * arcsin(m * U / 2) * angleScale`. -/
def chordCapInt (U : ℚ) (m : Nat) : Option Int :=
  match FixedIv.asin (FixedIv.ofRat ((m : ℚ) * U / 2)) with
  | none => none
  | some iv => some (cdivPos (2 * iv.hi * angleScale) S)

/-- Generate forced forward and backward DBM edges from `≤ 8`-hop unit-rod paths. -/
def anchorPathEdges (nNodes B : Nat) (U : ℚ) (capRadInt : Int)
    (rods : List (Nat × Nat)) : List Edge :=
  (List.range B).flatMap fun j =>
    let dist := computeHopDists nNodes j 8 rods
    (List.range B).flatMap fun k =>
      if j < k then
        let m := dist.getD k 99
        if 1 ≤ m && m ≤ 8 then
          match chordCapInt U m with
          | none => []
          | some bnd =>
            let fwd := if ((k - j : Nat) : Int) * capRadInt + bnd < tauLo then
              [⟨j, k, bnd⟩] else []
            let bwd := if ((B - (k - j) : Nat) : Int) * capRadInt + bnd < tauLo then
              [⟨k, j, bnd - tauLo⟩] else []
            fwd ++ bwd
        else []
      else []

/-- Initial DBM edges for ordered anchors `0 = θ_0 ≤ θ_1 ≤ … ≤ θ_{B-1} ≤ 2π`. -/
def baseDBMEdges (nNodes B : Nat) (U : ℚ) (capRadInt : Int)
    (rods : List (Nat × Nat)) : List Edge :=
  let adj := (List.range (B - 1)).flatMap fun j =>
    [⟨j, j + 1, capRadInt⟩, ⟨j + 1, j, 0⟩]
  let wrap : List Edge :=
    if 0 < B then [⟨B - 1, 0, capRadInt - tauLo⟩, ⟨0, B - 1, tauHi⟩] else []
  adj ++ wrap ++ anchorPathEdges nNodes B U capRadInt rods

/-- Run exact Floyd-Warshall DBM closure via `IntegerDifferenceClosure.run`. -/
def closeDBM (B : Nat) (edges : List Edge) : Array (Array Int) :=
  DiskCovering.Exact.Root.IntegerDifferenceClosure.run (B := B) (10 * angleScale) edges

/-- Check whether a closed DBM has a negative diagonal entry (infeasible). -/
def dbmInfeasible (B : Nat) (dbm : Array (Array Int)) : Bool :=
  (List.finRange B).any fun j => matrixGet (10 * angleScale) dbm j j < 0

/-! ### Section 4: Ordered-Anchor Trigonometric Lower Bound (`angularFormCredit`) -/

/-- Interval evaluation of `a cos(x / angleScale) + b sin(x / angleScale) - m (x / angleScale)`. -/
def evalArcPoint (a b m xInt : Int) : FixedIv :=
  let t := FixedIv.ofFrac xInt angleScale
  let c := FixedIv.cos t
  let s := FixedIv.sin t
  FixedIv.sub (FixedIv.add (FixedIv.scaleInt a c) (FixedIv.scaleInt b s))
    (FixedIv.scaleInt m t)

/-- Grid traversal finding the minimum lower endpoint on `[lo, hi]` with step `≤ arcStep`. -/
def minArcGridAux (a b m hi : Int) : Nat → Int → Int → Int
  | 0, _, acc => min acc (evalArcPoint a b m hi).lo
  | fuel + 1, cur, acc =>
      let acc' := min acc (evalArcPoint a b m cur).lo
      if hi ≤ cur then acc'
      else minArcGridAux a b m hi fuel (min hi (cur + arcStep)) acc'

/-- Exact rational lower bound on `min_{t ∈ [lo/angleScale, hi/angleScale]} (a cos t + b sin t - m t)`. -/
def lowerArcTermQ (a b m lo hi : Int) : ℚ :=
  let steps := if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2
  let minLo := minArcGridAux a b m hi steps lo (evalArcPoint a b m lo).lo
  let M : ℚ := (a.natAbs + b.natAbs : Nat)
  let h : ℚ := (arcStep : ℚ) / (angleScale : ℚ)
  (minLo : ℚ) / (S : ℚ) - M * h ^ 2 / 8

/-- Compute exact rational credit from ordered-anchor `arcRows` and `arcFlows`. -/
def angularFormCredit (B : Nat) (dbm : Array (Array Int))
    (rows : List ArcRow) (flows : List ArcFlow) : Option ℚ :=
  if dbmInfeasible B dbm then none
  else
    let top := 10 * angleScale
    let okRows := rows.all fun r => r.i < r.j && r.j < B
    let okFlows := flows.all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight
    if !(okRows && okFlows) then none
    else
      let rowCred := rows.foldl (fun acc r =>
        if hi : r.i < B then
          if hj : r.j < B then
            let lo := -matrixGet top dbm ⟨r.j, hj⟩ ⟨r.i, hi⟩
            let hiB := matrixGet top dbm ⟨r.i, hi⟩ ⟨r.j, hj⟩
            acc + lowerArcTermQ r.a r.b r.m lo hiB
          else acc
        else acc) (0 : ℚ)
      let flowCred := flows.foldl (fun acc fl =>
        if hi : fl.i < B then
          if hj : fl.j < B then
            let u := matrixGet top dbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩
            acc - ((fl.weight * u : Int) : ℚ) / (angleScale : ℚ)
          else acc
        else acc) (0 : ℚ)
      let gradSum := (List.range B).foldl (fun acc k =>
        if k == 0 then acc
        else
          let gk :=
            rows.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) 0 +
            flows.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) 0
          acc + min 0 gk) (0 : Int)
      some (rowCred + flowCred + ((tauHi * gradSum : Int) : ℚ) / (angleScale : ℚ))

/-! ### Section 5: Target Area / Convex-Winding Lower Bounds & Unified Leaf Checker -/

/-- Exact rational lower bound on `Area(a)` from gap cap `capTurn` (`0 < capTurn < 1/2`),
certified by `CircleAnchorArea.sineArea_lower_two_pi_concave`. -/
def areaLowerQ (capTurn : ℚ) : Option ℚ :=
  if 0 < capTurn && capTurn < 1 / 2 then
    let k : Nat := (capTurn.den / capTurn.num.toNat)
    let rem : ℚ := 1 - (k : ℚ) * capTurn
    if 0 ≤ rem && rem ≤ capTurn then
      let sCap := FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn))
      let sRem := FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat rem))
      some (((k : ℚ) * fixedLoQ sCap + fixedLoQ sRem) / 2)
    else none
  else none

/-- Exact rational Jensen lower bound on `Area(a) + (chordPrice/4) L(a)` when `chordPrice > 0`. -/
def convexWindingLowerQ (B : Nat) (capTurn chordPrice : ℚ) : Option ℚ :=
  if 3 ≤ B && (1 : ℚ) / (B : ℚ) ≤ capTurn && capTurn < 1 / 4 && 0 < chordPrice then
    let capRad := FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn)
    let cCap := FixedIv.cos capRad
    let sCap := FixedIv.sin capRad
    if 0 < cCap.lo && fixedHiQ sCap ≤ chordPrice * fixedLoQ cCap then
      let avgRad := FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 B)
      let sAvg := FixedIv.sin avgRad
      let cAvg := FixedIv.cos avgRad
      some (((B : ℚ) / 2) * (fixedLoQ sAvg + chordPrice * (1 - fixedHiQ cAvg)))
    else none
  else none

/-- Certified rational target lower bound for `Area(a) + (chordPrice/4) L(a)`. -/
def targetLowerQ (B : Nat) (capTurn chordPrice : ℚ) : Option ℚ :=
  if chordPrice == 0 then areaLowerQ capTurn
  else if 0 < chordPrice then convexWindingLowerQ B capTurn chordPrice
  else none

/-- Helper constructing a `Fin m` index safely. -/
def mkFin? (m i : Nat) : Option (Fin m) :=
  if h : i < m then some ⟨i, h⟩ else none

/-- Build a directed cycle-area term list `(q / 2) * ∑ cross(v_k, v_{k+1})`. -/
def cycleAreaTerms {N : Nat} (q : ℚ) (cyc : List Nat) : Terms N :=
  if q == 0 || cyc.length < 2 then []
  else
    let m := cyc.length
    (List.range m).filterMap fun idx =>
      match cyc[idx]?, cyc[(idx + 1) % m]? with
      | some u, some v =>
        match mkFin? N u, mkFin? N v with
        | some fu, some fv => some (q / 2, .cross fu fv)
        | _, _ => none
      | _, _ => none

/-- Exact rational parameters `(a_h, c_h)` for one anchor-footprint tangent. -/
def tangentParams (U : ℚ) (tg : FootprintTangent) : ℚ × ℚ :=
  let Q := 1 / U
  let a_t := Q ^ 2 + 1 - Q * (tg.t + 1 / tg.t)
  let b_t := Q * (tg.t + Q ^ 2 / tg.t - 2 * Q)
  let h : ℚ := (tg.hops : ℚ)
  let k_fac := 1 - h / tg.R
  let a_h := k_fac * a_t + h ^ 2 - h * tg.R
  let c_h := U ^ 2 * k_fac * b_t / 4
  (a_h, c_h)

/-- Chord debit terms `-(chordPrice / 4) * L_cycle(a)` for a leaf. -/
def leafChordTerms (B N : Nat) (chordPrice : ℚ) : Terms N :=
  if chordPrice == 0 then []
  else (List.range B).filterMap fun j =>
    match mkFin? N j, mkFin? N ((j + 1) % B) with
    | some a, some b => some (-(chordPrice / 4), .rod a b)
    | _, _ => none

/-- Anchor footprint tangent terms `(w / dQ) * (-|X|² + cFloor * |a_{j-1} - a_j|²)` for a leaf. -/
def leafTangentTerms (B N : Nat) (dQ : ℚ) (tangents : List FootprintTangent) : Terms N :=
  tangents.flatMap fun tg =>
    if tg.weight == (0 : Int) then []
    else
      let wq : ℚ := (tg.weight : ℚ) / dQ
      let aPrev := (tg.owner + B - 1) % B
      let aCur := tg.owner
      let tNode := match mkFin? N tg.node with
        | some fn => [(-wq, .norm fn)]
        | none => []
      let tChord := match mkFin? N aPrev, mkFin? N aCur with
        | some fp, some fc => [(wq * tg.cFloor, .rod fp fc)]
        | _, _ => []
      tNode ++ tChord

/-- Radial center-cap terms `(w/dQ) * |c_i|²` for a leaf. -/
def leafCapCTerms (n B N : Nat) (dQ : ℚ) (capCW : Array Int) : Terms N :=
  if capCW.isEmpty then []
  else (List.range n).filterMap fun vi =>
    let wv : ℚ := (capCW.getD vi 0 : ℚ) / dQ
    if wv == 0 then none
    else match mkFin? N (B + vi) with
      | some a => some (wv, .norm a)
      | none => none

/-- Delaunay empty-circle cut terms for a leaf. -/
def leafDelTerms (n B N : Nat) (dQ : ℚ) (faces : Array TriFace) (delCuts : List DelCut) : Terms N :=
  delCuts.flatMap fun dc =>
    if dc.weight == (0 : Int) then []
    else
      let wq : ℚ := (dc.weight : ℚ) / dQ
      let f := faces.getD dc.faceIdx (0, 0, 0)
      let wf := B + n + dc.faceIdx
      let mkR (wt : ℚ) (c : Nat) : Terms N :=
        match mkFin? N wf, mkFin? N (B + c) with
        | some a, some b => [(wt, .rod a b)]
        | _, _ => []
      mkR (wq / 3) f.1 ++ mkR (wq / 3) f.2.1 ++ mkR (wq / 3) f.2.2 ++ mkR (-wq) dc.center

/-- Anchor Voronoi cut terms for a leaf. -/
def leafAvorTerms (B N : Nat) (dQ : ℚ) (avorCuts : List AvorCut) : Terms N :=
  avorCuts.flatMap fun ac =>
    if ac.weight == (0 : Int) then []
    else
      let wq : ℚ := (ac.weight : ℚ) / dQ
      let o0 := ac.anchor
      let o1 := (ac.anchor + 1) % B
      let mkR (wt : ℚ) (c : Nat) : Terms N :=
        match mkFin? N ac.anchor, mkFin? N (B + c) with
        | some a, some b => [(wt, .rod a b)]
        | _, _ => []
      mkR (wq / 2) o0 ++ mkR (wq / 2) o1 ++ mkR (-wq) ac.center

/-- Assemble the Hermitian `Terms (B + n + F)` list for one unified leaf. -/
def buildLeafTerms (n B K : Nat) (faces : Array TriFace) (leaf : HermitianLeaf) :
    Terms (B + n + faces.size) :=
  let N := B + n + faces.size
  let dQ : ℚ := (leaf.den : ℚ)
  let sQ : ℚ := (leaf.arcScale : ℚ)
  -- 1. Anchor rods
  let ancRods : Terms N := (List.range B).flatMap fun j =>
    let w0 : ℚ := (leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ
    let w1 : ℚ := (leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ
    let t0 := match mkFin? N j, mkFin? N (B + j) with
      | some a, some b => if w0 == 0 then [] else [(w0, .rod a b)]
      | _, _ => []
    let t1 := match mkFin? N j, mkFin? N (B + (j + 1) % B) with
      | some a, some b => if w1 == 0 then [] else [(w1, .rod a b)]
      | _, _ => []
    t0 ++ t1
  -- 2. Face circumcenter rods
  let faceRods : Terms N := (List.range faces.size).flatMap fun fi =>
    let (u, v, w) := faces.getD fi (0, 0, 0)
    let w0 : ℚ := (leaf.faceRodW.getD (3 * fi) 0 : ℚ) / dQ
    let w1 : ℚ := (leaf.faceRodW.getD (3 * fi + 1) 0 : ℚ) / dQ
    let w2 : ℚ := (leaf.faceRodW.getD (3 * fi + 2) 0 : ℚ) / dQ
    let wf := B + n + fi
    let mkR (wt : ℚ) (c : Nat) : Terms N :=
      match mkFin? N wf, mkFin? N (B + c) with
      | some a, some b => if wt == 0 then [] else [(wt, .rod a b)]
      | _, _ => []
    mkR w0 u ++ mkR w1 v ++ mkR w2 w
  -- 3. Anchor diagonals
  let ancDiags : Terms N := (List.range B).filterMap fun j =>
    let wd : ℚ := (leaf.ancDiag.getD j 0 : ℚ) / dQ
    if wd == 0 then none
    else match mkFin? N j with
      | some a => some (wd, .norm a)
      | none => none
  -- 4. Cycle areas: -Area(a), +muO/den Area(O), +nuS/den Area(S), -orientW/den Area(f)
  let areaA : Terms N := cycleAreaTerms (-1) (List.range B)
  let areaO : Terms N := cycleAreaTerms ((leaf.muO : ℚ) / dQ) ((List.range B).map (B + ·))
  let areaS : Terms N := cycleAreaTerms ((leaf.nuS : ℚ) / dQ) ((List.range K).map (B + B + ·))
  let orientT : Terms N :=
    if leaf.orientW.isEmpty then []
    else (List.range faces.size).flatMap fun fi =>
      let wo : ℚ := (leaf.orientW.getD fi 0 : ℚ) / dQ
      let f := faces.getD fi (0, 0, 0)
      cycleAreaTerms (-wo) [B + f.1, B + f.2.1, B + f.2.2]
  -- 5. Convex winding chord debit -(chordPrice / 4) * L_cycle(a)
  let chordT : Terms N := leafChordTerms B N leaf.chordPrice
  -- 6. Ordered-anchor phase rows: -(1/sQ) * (a cos + b sin)
  let arcT : Terms N := leaf.arcRows.flatMap fun r =>
    let aq : ℚ := (r.a : ℚ) / sQ
    let bq : ℚ := (r.b : ℚ) / sQ
    match mkFin? N r.i, mkFin? N r.j with
    | some fi, some fj =>
      [(-(aq / 2), .norm fi), (-(aq / 2), .norm fj), (aq / 2, .rod fi fj), (-bq, .cross fi fj)]
    | _, _ => []
  -- 7. Radial caps |W_f|² ≤ 1 and |c_i|² ≤ 1 - r²
  let capWT : Terms N :=
    if leaf.capWW.isEmpty then []
    else (List.range faces.size).filterMap fun fi =>
      let wv : ℚ := (leaf.capWW.getD fi 0 : ℚ) / dQ
      if wv == 0 then none
      else match mkFin? N (B + n + fi) with
        | some a => some (wv, .norm a)
        | none => none
  let capCT : Terms N := leafCapCTerms n B N dQ leaf.capCW
  -- 8. Anchor footprint tangents: (w/dQ) * (-|X|² + cFloor * |a_{j-1} - a_j|²)
  let tangT : Terms N := leafTangentTerms B N dQ leaf.tangents
  -- 9. Delaunay empty-circle cuts
  let delT : Terms N := leafDelTerms n B N dQ faces leaf.delCuts
  -- 10. Anchor Voronoi cuts
  let avorT : Terms N := leafAvorTerms B N dQ leaf.avorCuts
  ancRods ++ faceRods ++ ancDiags ++ areaA ++ areaO ++ areaS ++
    orientT ++ chordT ++ arcT ++ capWT ++ capCT ++ tangT ++ delT ++ avorT

/-- Guard predicate checking sizes, sign constraints, cuts, and tangent hops for a leaf. -/
def checkLeafGuard (n B : Nat) (U : ℚ) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (leaf : HermitianLeaf) : Bool :=
  let Fcnt := faces.size
  let N := B + n + Fcnt
  let okSizes :=
    0 < leaf.den && 0 < leaf.arcScale && 0 ≤ leaf.chordPrice &&
    leaf.ancRodW.size == 2 * B && leaf.faceRodW.size == 3 * Fcnt &&
    leaf.ancDiag.size == B && 0 ≤ leaf.muO && 0 ≤ leaf.nuS &&
    (leaf.orientW.isEmpty || (leaf.orientW.size == Fcnt && leaf.orientW.toList.all (0 ≤ ·))) &&
    (leaf.capWW.isEmpty || (leaf.capWW.size == Fcnt && leaf.capWW.toList.all (0 ≤ ·))) &&
    (leaf.capCW.isEmpty || (leaf.capCW.size == n && leaf.capCW.toList.all (0 ≤ ·)))
  let okAncSums := (List.range B).all fun j =>
    0 ≤ leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0
  let okFaceSums := (List.range Fcnt).all fun fi =>
    0 ≤ leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
      leaf.faceRodW.getD (3 * fi + 2) 0
  let okDel := leaf.delCuts.all fun dc =>
    dc.faceIdx < Fcnt && dc.center < n && 0 ≤ dc.weight &&
    let (u, v, w) := faces.getD dc.faceIdx (0, 0, 0)
    dc.center != u && dc.center != v && dc.center != w
  let okAvor := leaf.avorCuts.all fun ac =>
    ac.anchor < B && ac.center < n && 0 ≤ ac.weight &&
    ac.center != ac.anchor && ac.center != (ac.anchor + 1) % B
  let okTang := leaf.tangents.all fun tg =>
    B ≤ tg.node && tg.node < N && tg.owner < B && tg.hops ≤ 3 && 0 ≤ tg.weight &&
    0 < tg.t && ((tg.hops : ℚ) < tg.R) &&
    let (_, c_h) := tangentParams U tg
    0 ≤ tg.cFloor && tg.cFloor ≤ c_h &&
    let dist := computeHopDists N (B + tg.owner) tg.hops rods
    dist.getD tg.node 99 ≤ tg.hops
  okSizes && okAncSums && okFaceSums && okDel && okAvor && okTang

/-- Validate one leaf certificate against a feasible DBM using `HermitianSchur.check`. -/
def checkLeaf (n B K : Nat) (U capTurn : ℚ) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (dbm : Array (Array Int)) (leaf : HermitianLeaf) : Bool :=
  let Fcnt := faces.size
  if !checkLeafGuard n B U faces rods leaf then false
  else
    match targetLowerQ B capTurn leaf.chordPrice,
          angularFormCredit B dbm leaf.arcRows leaf.arcFlows with
    | some targetLo, some arcCred =>
      let dQ : ℚ := (leaf.den : ℚ)
      let sQ : ℚ := (leaf.arcScale : ℚ)
      let rodSum : Int :=
        (List.range B).foldl (fun acc j =>
          acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 +
        (List.range Fcnt).foldl (fun acc fi =>
          acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
            leaf.faceRodW.getD (3 * fi + 2) 0) 0
      let FT : Nat := 2 * n - B - 2
      let FH : Nat := 2 * (n - B) - K - 2
      let areaBudget : ℚ :=
        (leaf.muO : ℚ) * ((FT : ℚ) * a0HiQ) + (leaf.nuS : ℚ) * ((FH : ℚ) * a0HiQ)
      let capWSum : Int := leaf.capWW.toList.sum
      let capCSum : Int := leaf.capCW.toList.sum
      let ancDiagSum : Int := leaf.ancDiag.toList.sum
      let tangDebit : ℚ := leaf.tangents.foldl (fun acc tg =>
        let (a_h, _) := tangentParams U tg
        acc + (tg.weight : ℚ) * a_h) 0
      let r2Coeff : ℚ := (rodSum : ℚ) + areaBudget - (capCSum : ℚ)
      let upper : ℚ :=
        (U ^ 2 * (r2Coeff - tangDebit) + ((capWSum + capCSum + ancDiagSum : Int) : ℚ)) / dQ -
          arcCred / sQ
      decide (0 ≤ r2Coeff && upper < targetLo) &&
        DiskCovering.Energy.Schur.Exact.HermitianSchur.check (buildLeafTerms n B K faces leaf)
    | _, _ => false

/-- Recursive binary DBM split-tree checker. -/
def checkTree (n B K : Nat) (U capTurn : ℚ) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (edges : List Edge) : HermitianTree → Bool
  | .empty => dbmInfeasible B (closeDBM B edges)
  | .leaf data =>
      let dbm := closeDBM B edges
      if dbmInfeasible B dbm then true
      else checkLeaf n B K U capTurn faces rods dbm data
  | .split a b cut left right =>
      let dbm := closeDBM B edges
      if dbmInfeasible B dbm then true
      else
        a < B && b < B && a != b &&
        checkTree n B K U capTurn faces rods (⟨a, b, cut⟩ :: edges) left &&
        checkTree n B K U capTurn faces rods (⟨b, a, -cut⟩ :: edges) right

/-- Header guard checking radius bounds, planar audit, word match, and K1 face isomorphism. -/
def checkHeaderGuard (cert : HermitianCert) : Bool :=
  let capSinLo := (FixedIv.sin (FixedIv.mul FixedIv.pi (FixedIv.ofRat cert.capTurn))).lo
  let uIv := FixedIv.ofRat cert.U
  cert.n == cert.B + cert.K + cert.d &&
  0 < cert.U && cert.U < 1 / 2 &&
  0 < cert.capTurn && cert.capTurn < 1 / 2 &&
  uIv.hi < capSinLo &&
  auditPlanarTriangulation cert.n cert.B cert.K cert.faces &&
  checkWordMatchesFaces cert.B cert.K cert.word cert.faces &&
  checkK1FaceIso cert.n cert.B cert.k1Faces cert.faces
    cert.isoShift cert.isoMirror cert.isoMap cert.isoInv

/-- Top-level K5 Hermitian obstruction certificate checker. -/
def checkHermitianCert (cert : HermitianCert) : Bool :=
  let N := cert.B + cert.n + cert.faces.size
  if !checkHeaderGuard cert then false
  else
    match FixedIv.asin (FixedIv.ofRat cert.U) with
    | none => false
    | some aIv =>
      let capRadInt := cdivPos (2 * aIv.hi * angleScale) S
      let rods := unitRods cert.n cert.B cert.faces
      let baseEdges := baseDBMEdges N cert.B cert.U capRadInt rods
      checkTree cert.n cert.B cert.K cert.U cert.capTurn cert.faces rods baseEdges cert.tree

/-! ### Section 6: Geometric Realization & Complete Kernel Soundness Proofs -/

noncomputable section

theorem a0_le_a0HiQ : A0 ≤ (a0HiQ : ℝ) := by
  unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A a0HiQ
  have hsq : Real.sqrt 3 ≤ (17320508075688772936 / 10 ^ 19 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

theorem tauLo_le : (tauLo : ℝ) ≤ 2 * Real.pi * (angleScale : ℝ) := by
  have hpi := FixedIv.twoPi_contains.1
  have hf := FixedIv.fdivPos_le_real (FixedIv.twoPi.lo * angleScale) S S_pos
  have h1 : (tauLo : ℝ) ≤ ((FixedIv.twoPi.lo : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by
    unfold tauLo
    have hmul : ((FixedIv.twoPi.lo * angleScale : Int) : ℝ) / (S : ℝ) =
        ((FixedIv.twoPi.lo : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by push_cast; ring
    linarith [hf, hmul]
  have ha : (0 : ℝ) ≤ (angleScale : ℝ) := by norm_num [angleScale]
  exact h1.trans (mul_le_mul_of_nonneg_right hpi ha)

theorem le_tauHi : 2 * Real.pi * (angleScale : ℝ) ≤ (tauHi : ℝ) := by
  have hpi := FixedIv.twoPi_contains.2
  have hc := FixedIv.real_le_cdivPos (FixedIv.twoPi.hi * angleScale) S S_pos
  have h1 : ((FixedIv.twoPi.hi : ℝ) / (S : ℝ)) * (angleScale : ℝ) ≤ (tauHi : ℝ) := by
    unfold tauHi
    have hmul : ((FixedIv.twoPi.hi * angleScale : Int) : ℝ) / (S : ℝ) =
        ((FixedIv.twoPi.hi : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by push_cast; ring
    linarith [hc, hmul]
  have ha : (0 : ℝ) ≤ (angleScale : ℝ) := by norm_num [angleScale]
  exact (mul_le_mul_of_nonneg_right hpi ha).trans h1

/-- Pure algebraic soundness of an equal-radius 2-rod group (anchor switch point). -/
theorem anchor_equal_rod_le {p c0 c1 : Point} {r w0 w1 : ℝ}
    (heq : sqDist p c0 = sqDist p c1) (hrod : sqDist p c0 ≤ r ^ 2)
    (hsum : 0 ≤ w0 + w1) :
    w0 * sqDist p c0 + w1 * sqDist p c1 ≤ (w0 + w1) * r ^ 2 := by
  rw [← heq]
  nlinarith

/-- Pure algebraic soundness of an equal-radius 3-rod group (Voronoi face circumcenter). -/
theorem face_equal_rod_le {p c0 c1 c2 : Point} {r w0 w1 w2 : ℝ}
    (heq1 : sqDist p c0 = sqDist p c1) (heq2 : sqDist p c0 = sqDist p c2)
    (hrod : sqDist p c0 ≤ r ^ 2) (hsum : 0 ≤ w0 + w1 + w2) :
    w0 * sqDist p c0 + w1 * sqDist p c1 + w2 * sqDist p c2 ≤ (w0 + w1 + w2) * r ^ 2 := by
  rw [← heq1, ← heq2]
  nlinarith

/-- Soundness of a local Delaunay empty-circle cut. -/
theorem del_cut_nonpos {W cu cv cw cx : Point} {w : ℝ} (hw : 0 ≤ w)
    (hev : sqDist W cu = sqDist W cv) (hew : sqDist W cu = sqDist W cw)
    (hemp : sqDist W cu ≤ sqDist W cx) :
    (w / 3) * sqDist W cu + (w / 3) * sqDist W cv + (w / 3) * sqDist W cw - w * sqDist W cx ≤ 0 := by
  rw [← hev, ← hew]
  nlinarith

/-- Soundness of a local anchor Voronoi cut. -/
theorem avor_cut_nonpos {a o0 o1 cx : Point} {w : ℝ} (hw : 0 ≤ w)
    (heq : sqDist a o0 = sqDist a o1) (hemp : sqDist a o0 ≤ sqDist a cx) :
    (w / 2) * sqDist a o0 + (w / 2) * sqDist a o1 - w * sqDist a cx ≤ 0 := by
  rw [← heq]
  nlinarith

private theorem anchor_footprint_O_alg {U t d2 : ℝ} (hU : U ≠ 0) (ht : t ≠ 0) :
    U ^ 2 * ((1 / U) ^ 2 + 1 - (1 / U) * (t + 1 / t)) +
      (U ^ 2 * ((1 / U) * (t + (1 / U) ^ 2 / t - 2 * (1 / U))) / 4) * (4 * d2) =
    (1 - d2) + (U ^ 2 - d2) - (U * t) * (1 - d2) - (1 / (U * t)) * (U ^ 2 - d2) := by
  field_simp [hU, ht]
  ring

private theorem reverse_triangle_sq (O X : Point) :
    (length O - length (vsub X O)) ^ 2 ≤ length X ^ 2 := by
  have h1 : length O - length (vsub X O) ≤ length X := by
    have hdot : dot X (vsub O X) ≤ length X * length (vsub O X) :=
      DiskCovering.Geometry.Basic.dot_le_length_mul X (vsub O X)
    have hswap : length (vsub O X) = length (vsub X O) :=
      DiskCovering.Geometry.Basic.length_vsub_swap O X
    have hsq : length O ^ 2 = length X ^ 2 + length (vsub O X) ^ 2 + 2 * dot X (vsub O X) := by
      rw [length_sq, length_sq, length_sq]; dsimp [dot, sqNorm, vsub]; ring
    have hsq2 : length O ^ 2 ≤ (length X + length (vsub X O)) ^ 2 := by
      rw [hswap] at hdot hsq; nlinarith
    nlinarith [length_nonneg O, length_nonneg X, length_nonneg (vsub X O)]
  have h2 : length (vsub X O) - length O ≤ length X := by
    have hdot : dot O (vsub X O) ≤ length O * length (vsub X O) :=
      DiskCovering.Geometry.Basic.dot_le_length_mul O (vsub X O)
    have hsq : length X ^ 2 = length O ^ 2 + length (vsub X O) ^ 2 + 2 * dot O (vsub X O) := by
      rw [length_sq, length_sq, length_sq]; dsimp [dot, sqNorm, vsub]; ring
    have hsq2 : length (vsub X O) ^ 2 ≤ (length X + length O) ^ 2 := by
      have hdot2 : dot X (vsub O X) ≤ length X * length (vsub O X) :=
        DiskCovering.Geometry.Basic.dot_le_length_mul X (vsub O X)
      have hsq' : length (vsub X O) ^ 2 = length X ^ 2 + length O ^ 2 - 2 * dot X O := by
        rw [length_sq, length_sq, length_sq]; dsimp [dot, sqNorm, vsub]; ring
      have hdot3 : -dot X O ≤ length X * length O := by
        have hcs := DiskCovering.Geometry.Basic.dot_le_length_mul (-X.1, -X.2) O
        have hlen : length (-X.1, -X.2) = length X := by unfold length sqNorm; congr 1; ring
        have hd : dot (-X.1, -X.2) O = -dot X O := by unfold dot; ring
        rw [hlen, hd] at hcs
        exact hcs
      nlinarith
    nlinarith [length_nonneg O, length_nonneg X, length_nonneg (vsub X O)]
  have habs : |length O - length (vsub X O)| ≤ length X := abs_le.mpr ⟨by linarith, h1⟩
  have hmul := mul_self_le_mul_self (abs_nonneg _) habs
  rw [← pow_two, ← pow_two, sq_abs] at hmul
  exact hmul

private theorem hop_cauchy_sq {o d x R U : ℝ} {h : Nat} (hd0 : 0 ≤ d)
    (hRh : (h : ℝ) < R) (hU0 : 0 < U) (hrev : (o - d) ^ 2 ≤ x ^ 2) (hdU : d ≤ (h : ℝ) * U) :
    (1 - (h : ℝ) / R) * o ^ 2 + ((h : ℝ) ^ 2 - (h : ℝ) * R) * U ^ 2 ≤ x ^ 2 := by
  by_cases hh0 : h = 0
  · subst hh0
    have hd_eq : d = 0 := le_antisymm (by simpa using hdU) hd0
    subst hd_eq
    simpa using hrev
  · have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh0)
    have hRpos : 0 < R := lt_of_le_of_lt hhpos.le hRh
    have hq : 0 ≤ ((h : ℝ) / R) * o ^ 2 - 2 * o * d + (R / (h : ℝ)) * d ^ 2 := by
      have hsq : 0 ≤ ((h : ℝ) * o - R * d) ^ 2 := sq_nonneg _
      have hident : ((h : ℝ) / R) * o ^ 2 - 2 * o * d + (R / (h : ℝ)) * d ^ 2 =
          ((h : ℝ) * o - R * d) ^ 2 / ((h : ℝ) * R) := by
        field_simp [hhpos.ne', hRpos.ne']; ring
      rw [hident]
      exact div_nonneg hsq (mul_pos hhpos hRpos).le
    have hcs : (1 - (h : ℝ) / R) * o ^ 2 + (1 - R / (h : ℝ)) * d ^ 2 ≤ x ^ 2 := by
      nlinarith [hrev, hq]
    have hneg : 1 - R / (h : ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hhpos]; exact hRh.le
    have hdsq : d ^ 2 ≤ ((h : ℝ) * U) ^ 2 := by
      rw [pow_two, pow_two]; exact mul_self_le_mul_self hd0 hdU
    have hterm : ((h : ℝ) ^ 2 - (h : ℝ) * R) * U ^ 2 ≤ (1 - R / (h : ℝ)) * d ^ 2 := by
      have h1 := mul_le_mul_of_nonpos_left hdsq hneg
      have h2 : (1 - R / (h : ℝ)) * ((h : ℝ) * U) ^ 2 = ((h : ℝ) ^ 2 - (h : ℝ) * R) * U ^ 2 := by
        field_simp [hhpos.ne']
      linarith
    linarith

/-- Soundness of an anchor-footprint radial tangent inequality for `h` unit-radius hops. -/
theorem anchor_footprint_tangent_sound {X O aPrev aCur : Point} {r U t R cLo : ℝ} {h : Nat}
    (hr0 : 0 ≤ r) (hrU : r ≤ U) (hU0 : 0 < U) (hU1 : U < 1)
    (ht : 0 < t) (hRh : (h : ℝ) < R)
    (haPrev : sqNorm aPrev = 1) (haCur : sqNorm aCur = 1)
    (hOprev : sqDist O aPrev ≤ r ^ 2) (hOcur : sqDist O aCur ≤ r ^ 2)
    (hXhop : length (vsub X O) ≤ (h : ℝ) * r)
    (_hc0 : 0 ≤ cLo)
    (hcLe : cLo ≤ U ^ 2 * (1 - (h : ℝ) / R) * ((1 / U) * (t + (1 / U) ^ 2 / t - 2 * (1 / U))) / 4) :
    -sqNorm X + cLo * sqDist aPrev aCur ≤
      -(U ^ 2 * ((1 - (h : ℝ) / R) * ((1 / U) ^ 2 + 1 - (1 / U) * (t + 1 / t)) +
        (h : ℝ) ^ 2 - (h : ℝ) * R)) := by
  set d2 : ℝ := sqDist aPrev aCur / 4
  let m : Point := ((aPrev.1 + aCur.1) / 2, (aPrev.2 + aCur.2) / 2)
  have hm_sq : sqNorm m + d2 = 1 := by
    have h1 : sqNorm m + d2 = (sqNorm aPrev + sqNorm aCur) / 2 := by
      dsimp [m, d2, sqNorm, sqDist]; ring
    linarith
  have hOm_sq : sqNorm (vsub O m) + d2 = (sqDist O aPrev + sqDist O aCur) / 2 := by
    dsimp [m, d2, sqNorm, vsub, sqDist]; ring
  have hA0 : 0 ≤ 1 - d2 := by linarith only [hm_sq, sqNorm_nonneg m]
  have hB0 : 0 ≤ U ^ 2 - d2 := by
    have hrU2 : r ^ 2 ≤ U ^ 2 := by rw [pow_two, pow_two]; exact mul_self_le_mul_self hr0 hrU
    linarith only [hOm_sq, hOprev, hOcur, hrU2, sqNorm_nonneg (vsub O m)]
  have hm_len : length m = Real.sqrt (1 - d2) := by
    unfold length; congr 1; linarith only [hm_sq]
  have hOm_len : length (vsub O m) ≤ Real.sqrt (U ^ 2 - d2) := by
    unfold length
    have hrU2 : r ^ 2 ≤ U ^ 2 := by rw [pow_two, pow_two]; exact mul_self_le_mul_self hr0 hrU
    exact Real.sqrt_le_sqrt (by linarith only [hOm_sq, hOprev, hOcur, hrU2])
  have hO_tri : Real.sqrt (1 - d2) - Real.sqrt (U ^ 2 - d2) ≤ length O := by
    have htr : length m ≤ length O + length (vsub O m) := by
      have hdot : dot O (vsub m O) ≤ length O * length (vsub m O) :=
        DiskCovering.Geometry.Basic.dot_le_length_mul O (vsub m O)
      have hswap : length (vsub m O) = length (vsub O m) :=
        DiskCovering.Geometry.Basic.length_vsub_swap m O
      have hsq : length m ^ 2 = length O ^ 2 + length (vsub m O) ^ 2 + 2 * dot O (vsub m O) := by
        rw [length_sq, length_sq, length_sq]; dsimp [m, dot, sqNorm, vsub]; ring
      have hsq2 : length m ^ 2 ≤ (length O + length (vsub O m)) ^ 2 := by
        rw [hswap] at hdot hsq
        have hexp : (length O + length (vsub O m)) ^ 2 =
            length O ^ 2 + length (vsub O m) ^ 2 + 2 * (length O * length (vsub O m)) := by ring
        linarith only [hdot, hsq, hexp]
      have hnn := add_nonneg (length_nonneg O) (length_nonneg (vsub O m))
      nlinarith only [hsq2, length_nonneg m, hnn]
    linarith only [htr, hm_len, hOm_len]
  have hdiff_nn : 0 ≤ Real.sqrt (1 - d2) - Real.sqrt (U ^ 2 - d2) := by
    have hU2le : U ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self hU0.le hU1.le
      rw [← pow_two] at this; linarith only [this]
    have : U ^ 2 - d2 ≤ 1 - d2 := by linarith only [hU2le]
    linarith only [Real.sqrt_le_sqrt this]
  have hO_sq : (Real.sqrt (1 - d2) - Real.sqrt (U ^ 2 - d2)) ^ 2 ≤ sqNorm O := by
    have h1 := mul_self_le_mul_self hdiff_nn hO_tri
    rw [← pow_two, ← pow_two, length_sq] at h1
    exact h1
  set lam : ℝ := U * t
  have hlam : 0 < lam := mul_pos hU0 ht
  have hamgm : 2 * Real.sqrt (1 - d2) * Real.sqrt (U ^ 2 - d2) ≤
      lam * (1 - d2) + (1 / lam) * (U ^ 2 - d2) := by
    have hsq : 0 ≤ (Real.sqrt lam * Real.sqrt (1 - d2) -
        Real.sqrt (1 / lam) * Real.sqrt (U ^ 2 - d2)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt lam * Real.sqrt (1 / lam) = 1 := by
      rw [← Real.sqrt_mul hlam.le, mul_one_div_cancel hlam.ne', Real.sqrt_one]
    have h2 : (Real.sqrt lam * Real.sqrt (1 - d2)) ^ 2 = lam * (1 - d2) := by
      rw [mul_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt hA0]
    have h3 : (Real.sqrt (1 / lam) * Real.sqrt (U ^ 2 - d2)) ^ 2 = (1 / lam) * (U ^ 2 - d2) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one hlam.le), Real.sq_sqrt hB0]
    have hexp : (Real.sqrt lam * Real.sqrt (1 - d2) -
        Real.sqrt (1 / lam) * Real.sqrt (U ^ 2 - d2)) ^ 2 =
        lam * (1 - d2) + (1 / lam) * (U ^ 2 - d2) -
        2 * Real.sqrt (1 - d2) * Real.sqrt (U ^ 2 - d2) := by
      rw [sub_sq, h2, h3]
      have hmid : 2 * (Real.sqrt lam * Real.sqrt (1 - d2)) * (Real.sqrt (1 / lam) * Real.sqrt (U ^ 2 - d2)) =
          2 * (Real.sqrt lam * Real.sqrt (1 / lam)) * (Real.sqrt (1 - d2) * Real.sqrt (U ^ 2 - d2)) := by
        ring
      rw [hmid, h1]; ring
    linarith only [hsq, hexp]
  have hO_lin : (1 - d2) + (U ^ 2 - d2) - lam * (1 - d2) - (1 / lam) * (U ^ 2 - d2) ≤ sqNorm O := by
    have hexp : (Real.sqrt (1 - d2) - Real.sqrt (U ^ 2 - d2)) ^ 2 =
        (1 - d2) + (U ^ 2 - d2) - 2 * Real.sqrt (1 - d2) * Real.sqrt (U ^ 2 - d2) := by
      rw [sub_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
    linarith only [hO_sq, hexp, hamgm]
  have hO_alg := anchor_footprint_O_alg (d2 := d2) hU0.ne' ht.ne'
  have hd2_eq : sqDist aPrev aCur = 4 * d2 := by dsimp [d2]; ring
  have hO_bound :
      U ^ 2 * ((1 / U) ^ 2 + 1 - (1 / U) * (t + 1 / t)) +
        (U ^ 2 * ((1 / U) * (t + (1 / U) ^ 2 / t - 2 * (1 / U))) / 4) * sqDist aPrev aCur ≤
      sqNorm O := by
    rw [hd2_eq, hO_alg]
    exact hO_lin
  have hRpos : 0 < R := lt_of_le_of_lt (Nat.cast_nonneg h) hRh
  have hkpos : 0 < 1 - (h : ℝ) / R := by
    rw [sub_pos, div_lt_one hRpos]; exact hRh
  have hX_sq : (1 - (h : ℝ) / R) * sqNorm O + ((h : ℝ) ^ 2 - (h : ℝ) * R) * U ^ 2 ≤ sqNorm X := by
    have hstep := hop_cauchy_sq (o := length O) (d := length (vsub X O)) (x := length X)
      (R := R) (U := U) (h := h) (length_nonneg _) hRh hU0 (reverse_triangle_sq O X)
      (hXhop.trans (mul_le_mul_of_nonneg_left hrU (Nat.cast_nonneg h)))
    rwa [length_sq, length_sq] at hstep
  have hdist_nn : 0 ≤ sqDist aPrev aCur := by unfold sqDist; positivity
  have hc_mul := mul_le_mul_of_nonneg_right hcLe hdist_nn
  have hO_scaled := mul_le_mul_of_nonneg_left hO_bound hkpos.le
  have hcomb :
      (1 - (h : ℝ) / R) * (U ^ 2 * ((1 / U) ^ 2 + 1 - (1 / U) * (t + 1 / t)) +
        (U ^ 2 * ((1 / U) * (t + (1 / U) ^ 2 / t - 2 * (1 / U))) / 4) * sqDist aPrev aCur) +
      ((h : ℝ) ^ 2 - (h : ℝ) * R) * U ^ 2 -
      (U ^ 2 * (1 - (h : ℝ) / R) * ((1 / U) * (t + (1 / U) ^ 2 / t - 2 * (1 / U))) / 4) * sqDist aPrev aCur =
      U ^ 2 * ((1 - (h : ℝ) / R) * ((1 / U) ^ 2 + 1 - (1 / U) * (t + 1 / t)) +
        (h : ℝ) ^ 2 - (h : ℝ) * R) := by ring
  linarith only [hX_sq, hO_scaled, hc_mul, hcomb]

/-- Second-derivative secant lower bound for `g(t) = a cos t + b sin t - m t` on `[u, v]`. -/
theorem secant_trig_lower {a b m u v t : ℝ} (hut : u ≤ t) (htv : t ≤ v) :
    min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v) -
      (|a| + |b|) * (v - u) ^ 2 / 8 ≤
    a * Real.cos t + b * Real.sin t - m * t := by
  by_cases huv : u = v
  · subst huv
    have ht : t = u := le_antisymm htv hut
    subst ht; simp
  · have hlt : u < v := lt_of_le_of_ne (hut.trans htv) huv
    set M : ℝ := |a| + |b|
    let g : ℝ → ℝ := fun x => a * Real.cos x + b * Real.sin x - m * x
    let L : ℝ → ℝ := fun x => g u + ((g v - g u) / (v - u)) * (x - u)
    let phi : ℝ → ℝ := fun x => L x - g x - (M / 2) * (v - x) * (x - u)
    let phi' : ℝ → ℝ := fun x =>
      (g v - g u) / (v - u) - (-a * Real.sin x + b * Real.cos x - m) -
        (M / 2) * (v + u - 2 * x)
    have hderiv1 : ∀ x : ℝ, HasDerivAt phi (phi' x) x := by
      intro x
      have hL : HasDerivAt L ((g v - g u) / (v - u)) x := by
        have h1 : HasDerivAt (fun y : ℝ => y - u) 1 x := (hasDerivAt_id' x).sub_const u
        exact ((h1.const_mul ((g v - g u) / (v - u))).const_add (g u)).congr_deriv (by ring)
      have hg : HasDerivAt g (-a * Real.sin x + b * Real.cos x - m) x :=
        ((((Real.hasDerivAt_cos x).const_mul a).add ((Real.hasDerivAt_sin x).const_mul b)).sub
          ((hasDerivAt_id' x).const_mul m)).congr_deriv (by ring)
      have hq : HasDerivAt (fun y => (M / 2) * (v - y) * (y - u)) ((M / 2) * (v + u - 2 * x)) x := by
        have h1 : HasDerivAt (fun y : ℝ => v - y) (-1) x :=
          ((hasDerivAt_const x v).sub (hasDerivAt_id' x)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => y - u) 1 x := (hasDerivAt_id' x).sub_const u
        exact ((h1.const_mul (M / 2)).mul h2).congr_deriv (by ring)
      exact (hL.sub hg).sub hq
    have hderiv2 : ∀ x : ℝ, HasDerivAt phi' (a * Real.cos x + b * Real.sin x + M) x := by
      intro x
      have h1 : HasDerivAt (fun y => -a * Real.sin y + b * Real.cos y - m)
          (-a * Real.cos x - b * Real.sin x) x :=
        ((((Real.hasDerivAt_sin x).const_mul (-a)).add
          ((Real.hasDerivAt_cos x).const_mul b)).sub_const m).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y => (M / 2) * (v + u - 2 * y)) (-M) x := by
        have hlin : HasDerivAt (fun y => v + u - 2 * y) (-2) x :=
          ((hasDerivAt_const x (v + u)).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
        exact (hlin.const_mul (M / 2)).congr_deriv (by ring)
      exact (((hasDerivAt_const x ((g v - g u) / (v - u))).sub h1).sub h2).congr_deriv (by ring)
    have hdd_nn : ∀ x : ℝ, 0 ≤ a * Real.cos x + b * Real.sin x + M := by
      intro x
      have hca : -|a| ≤ a * Real.cos x := by
        have := abs_le.mp (show |a * Real.cos x| ≤ |a| by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one x))
        exact this.1
      have hsb : -|b| ≤ b * Real.sin x := by
        have := abs_le.mp (show |b * Real.sin x| ≤ |b| by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one x))
        exact this.1
      dsimp [M]; linarith
    have hconv : ConvexOn ℝ (Set.Icc u v) phi :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v)
        (show Differentiable ℝ phi from fun x => (hderiv1 x).differentiableAt).continuous.continuousOn
        (fun x _ => (hderiv1 x).hasDerivWithinAt)
        (fun x _ => (hderiv2 x).hasDerivWithinAt)
        (fun x _ => hdd_nn x)
    have hpu : phi u = 0 := by simp [phi, L]
    have hpv : phi v = 0 := by
      simp only [phi, L, sub_self, mul_zero, zero_mul, sub_zero]
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne]; ring
    set α : ℝ := (v - t) / (v - u)
    set β : ℝ := (t - u) / (v - u)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htv) (sub_pos.mpr hlt).le
    have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hut) (sub_pos.mpr hlt).le
    have hαβ : α + β = 1 := by
      dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have ht_comb : α * u + β * v = t := by
      dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hphi_le : phi t ≤ 0 := by
      have hc := hconv.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hα0 hβ0 hαβ
      simp only [smul_eq_mul, ht_comb, hpu, hpv, mul_zero, add_zero] at hc
      exact hc
    have hL_ge : min (g u) (g v) ≤ L t := by
      have hLeq : L t = α * g u + β * g v := by
        dsimp [L, α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [hLeq]
      have h1 : α * min (g u) (g v) ≤ α * g u := mul_le_mul_of_nonneg_left (min_le_left _ _) hα0
      have h2 : β * min (g u) (g v) ≤ β * g v := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ0
      have hsum_m : α * min (g u) (g v) + β * min (g u) (g v) = min (g u) (g v) := by
        rw [← add_mul, hαβ, one_mul]
      linarith
    have hquad : (v - t) * (t - u) ≤ (v - u) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((v - t) - (t - u))]
    have hM0 : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hq_mul : (M / 2) * ((v - t) * (t - u)) ≤ M * (v - u) ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ M / 2)
      linarith
    have hphi_eq : phi t = L t - g t - (M / 2) * ((v - t) * (t - u)) := by dsimp [phi]; ring
    dsimp [g, M] at hphi_eq hL_ge hq_mul
    linarith [hphi_le, hphi_eq, hL_ge, hq_mul]

/-- Soundness of `evalArcPoint`: its `lo` endpoint lower-bounds `a cos + b sin - m t`. -/
theorem evalArcPoint_lo_le (a b m xInt : Int) :
    ((evalArcPoint a b m xInt).lo : ℝ) / (S : ℝ) ≤
      (a : ℝ) * Real.cos ((xInt : ℝ) / (angleScale : ℝ)) +
      (b : ℝ) * Real.sin ((xInt : ℝ) / (angleScale : ℝ)) -
      (m : ℝ) * ((xInt : ℝ) / (angleScale : ℝ)) := by
  have ht : (FixedIv.ofFrac xInt angleScale).Contains ((xInt : ℝ) / (angleScale : ℝ)) :=
    FixedIv.ofFrac_contains (by decide)
  have hc := FixedIv.cos_contains ht
  have hs := FixedIv.sin_contains ht
  exact (FixedIv.sub_contains
    (FixedIv.add_contains (FixedIv.scaleInt_contains a hc) (FixedIv.scaleInt_contains b hs))
    (FixedIv.scaleInt_contains m ht)).1

/-- Soundness of `minArcGridAux`: the returned lower bound applies on `[cur, hi]`
whenever `fuel` covers `(hi - cur) / arcStep`. -/
theorem minArcGridAux_sound (a b m hi : Int) :
    ∀ (fuel : Nat) (cur acc : Int) {t : ℝ},
      (cur : ℝ) ≤ t * (angleScale : ℝ) → t * (angleScale : ℝ) ≤ (hi : ℝ) →
      hi - cur ≤ (fuel : Int) * arcStep →
      ((minArcGridAux a b m hi fuel cur acc : ℝ) / (S : ℝ)) -
        ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 ≤
      (a : ℝ) * Real.cos t + (b : ℝ) * Real.sin t - (m : ℝ) * t
  | 0, cur, acc, t, hlo, hhi, hcov => by
      have hle : hi ≤ cur := by omega
      have hcur_eq : (cur : ℝ) = (hi : ℝ) := le_antisymm (hlo.trans hhi) (by exact_mod_cast hle)
      have ht_eq : t = (hi : ℝ) / (angleScale : ℝ) := by
        have hpos : (angleScale : ℝ) ≠ 0 := by norm_num [angleScale]
        have : t * (angleScale : ℝ) = (hi : ℝ) := le_antisymm hhi (hcur_eq ▸ hlo)
        field_simp [hpos]; linarith
      rw [ht_eq]
      simp only [minArcGridAux]
      have hmin : ((min acc (evalArcPoint a b m hi).lo : Int) : ℝ) / (S : ℝ) ≤
          ((evalArcPoint a b m hi).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) S_pos_real.le
      have hev := evalArcPoint_lo_le a b m hi
      have hnn : 0 ≤ ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 := by
        positivity
      linarith
  | fuel + 1, cur, acc, t, hlo, hhi, hcov => by
      unfold minArcGridAux
      by_cases hdone : hi ≤ cur
      · simp only [hdone, ↓reduceIte]
        have hcur_eq : (cur : ℝ) = (hi : ℝ) := le_antisymm (hlo.trans hhi) (by exact_mod_cast hdone)
        have ht_eq : t = (cur : ℝ) / (angleScale : ℝ) := by
          have hpos : (angleScale : ℝ) ≠ 0 := by norm_num [angleScale]
          have : t * (angleScale : ℝ) = (cur : ℝ) := le_antisymm (hcur_eq.symm ▸ hhi) hlo
          field_simp [hpos]; linarith
        rw [ht_eq]
        have hmin : ((min acc (evalArcPoint a b m cur).lo : Int) : ℝ) / (S : ℝ) ≤
            ((evalArcPoint a b m cur).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) S_pos_real.le
        have hev := evalArcPoint_lo_le a b m cur
        have hnn : 0 ≤ ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 := by
          positivity
        linarith
      · simp only [hdone, ↓reduceIte]
        set nxt := min hi (cur + arcStep)
        have hmono : ∀ (f : Nat) (c x : Int), minArcGridAux a b m hi f c x ≤ x := by
          intro f
          induction f with
          | zero => intro c x; exact min_le_left _ _
          | succ f ih =>
            intro c x
            unfold minArcGridAux
            split_ifs
            · exact min_le_left _ _
            · exact (ih _ _).trans (min_le_left _ _)
        have hmono_acc : ∀ (f : Nat) (c x y : Int), x ≤ y →
            minArcGridAux a b m hi f c x ≤ minArcGridAux a b m hi f c y := by
          intro f
          induction f with
          | zero => intro c x y hxy; exact min_le_min_right _ hxy
          | succ f ih =>
            intro c x y hxy
            unfold minArcGridAux
            split_ifs
            · exact min_le_min_right _ hxy
            · exact ih _ _ _ (min_le_min_right _ hxy)
        by_cases hseg : t * (angleScale : ℝ) ≤ (nxt : ℝ)
        · have hpos : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
          have hu : (cur : ℝ) / (angleScale : ℝ) ≤ t := (div_le_iff₀ hpos).mpr hlo
          have hv : t ≤ (nxt : ℝ) / (angleScale : ℝ) := (le_div_iff₀ hpos).mpr hseg
          have hsec := secant_trig_lower (a := (a : ℝ)) (b := (b : ℝ)) (m := (m : ℝ)) hu hv
          have hres_le_cur : minArcGridAux a b m hi fuel nxt (min acc (evalArcPoint a b m cur).lo) ≤
              (evalArcPoint a b m cur).lo :=
            (hmono fuel nxt _).trans (min_le_right _ _)
          have hres_le_nxt : minArcGridAux a b m hi fuel nxt (min acc (evalArcPoint a b m cur).lo) ≤
              (evalArcPoint a b m nxt).lo := by
            cases fuel with
            | zero =>
              have hnxt_eq : nxt = hi := by
                have : hi - cur ≤ arcStep := by simpa using hcov
                dsimp [nxt]; omega
              rw [hnxt_eq]; exact min_le_right _ _
            | succ f' =>
              unfold minArcGridAux
              split_ifs
              · exact min_le_right _ _
              · exact (hmono f' _ _).trans (min_le_right _ _)
          have h1 : ((minArcGridAux a b m hi fuel nxt (min acc (evalArcPoint a b m cur).lo) : Int) : ℝ) / (S : ℝ) ≤
              (a : ℝ) * Real.cos ((cur : ℝ) / (angleScale : ℝ)) +
              (b : ℝ) * Real.sin ((cur : ℝ) / (angleScale : ℝ)) -
              (m : ℝ) * ((cur : ℝ) / (angleScale : ℝ)) :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hres_le_cur) S_pos_real.le).trans
              (evalArcPoint_lo_le a b m cur)
          have h2 : ((minArcGridAux a b m hi fuel nxt (min acc (evalArcPoint a b m cur).lo) : Int) : ℝ) / (S : ℝ) ≤
              (a : ℝ) * Real.cos ((nxt : ℝ) / (angleScale : ℝ)) +
              (b : ℝ) * Real.sin ((nxt : ℝ) / (angleScale : ℝ)) -
              (m : ℝ) * ((nxt : ℝ) / (angleScale : ℝ)) :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hres_le_nxt) S_pos_real.le).trans
              (evalArcPoint_lo_le a b m nxt)
          have hmin12 := le_min h1 h2
          have hwidth : (nxt : ℝ) / (angleScale : ℝ) - (cur : ℝ) / (angleScale : ℝ) ≤
              (arcStep : ℝ) / (angleScale : ℝ) := by
            rw [← sub_div]
            apply div_le_div_of_nonneg_right _ hpos.le
            have : nxt - cur ≤ arcStep := by dsimp [nxt]; omega
            exact_mod_cast this
          have hwidth_nn : 0 ≤ (nxt : ℝ) / (angleScale : ℝ) - (cur : ℝ) / (angleScale : ℝ) := by
            linarith
          have hsqw : ((nxt : ℝ) / (angleScale : ℝ) - (cur : ℝ) / (angleScale : ℝ)) ^ 2 ≤
              ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 := by
            rw [pow_two, pow_two]; exact mul_self_le_mul_self hwidth_nn hwidth
          have habs : |(a : ℝ)| + |(b : ℝ)| = ((a.natAbs + b.natAbs : Nat) : ℝ) := by
            have hna : ∀ z : Int, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
              rcases Int.natAbs_eq z with h | h
              · have h' : (z : ℝ) = ((z.natAbs : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) h
                rw [h', Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
              · have h' : (z : ℝ) = ((-(z.natAbs : Int) : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) h
                rw [h', Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            push_cast; rw [hna a, hna b]
          rw [habs] at hsec
          have hMnn : (0 : ℝ) ≤ ((a.natAbs + b.natAbs : Nat) : ℝ) := Nat.cast_nonneg _
          have herr := mul_le_mul_of_nonneg_left hsqw hMnn
          linarith
        · have hcov' : hi - nxt ≤ (fuel : Int) * arcStep := by
            have hs : (0 : Int) < arcStep := by decide
            dsimp [nxt]
            push_cast at hcov
            by_cases hlt : hi ≤ cur + arcStep
            · rw [min_eq_left hlt]; nlinarith
            · rw [min_eq_right (le_of_not_ge hlt)]; linarith
          exact minArcGridAux_sound a b m hi fuel nxt (min acc (evalArcPoint a b m cur).lo)
            (le_of_not_ge hseg) hhi hcov'

/-- Soundness of `lowerArcTermQ`. -/
theorem lowerArcTermQ_sound {a b m lo hi : Int} {t : ℝ}
    (hlo : (lo : ℝ) ≤ t * (angleScale : ℝ)) (hhi : t * (angleScale : ℝ) ≤ (hi : ℝ)) :
    (lowerArcTermQ a b m lo hi : ℝ) ≤ (a : ℝ) * Real.cos t + (b : ℝ) * Real.sin t - (m : ℝ) * t := by
  have hcov : hi - lo ≤ ((if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2 : Nat) : Int) * arcStep := by
    split_ifs with h
    · have : (0 : Int) < arcStep := by decide
      omega
    · have hpos : 0 < hi - lo := by omega
      have hs : (0 : Int) < arcStep := by decide
      have hdiv : 0 ≤ (hi - lo) / arcStep := Int.ediv_nonneg hpos.le hs.le
      have hto : (((hi - lo) / arcStep).toNat : Int) = (hi - lo) / arcStep :=
        Int.toNat_of_nonneg hdiv
      have hrem := Int.mul_ediv_add_emod (hi - lo) arcStep
      have hlt := Int.emod_lt_of_pos (hi - lo) hs
      push_cast
      rw [hto]
      nlinarith
  have h := minArcGridAux_sound a b m hi
    (if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2) lo (evalArcPoint a b m lo).lo hlo hhi hcov
  unfold lowerArcTermQ
  push_cast at h ⊢
  exact h

/-- Convexity Jensen lower bound for `Area(a) + (chordPrice/4) L(a)` when `chordPrice > 0`. -/
theorem convex_winding_jensen {B : Nat} (hB : 0 < B) (g : Fin B → ℝ) {cap c : ℝ}
    (hc0 : 0 < c) (hcap0 : 0 < cap) (hcapPi : cap < Real.pi / 2)
    (hcurv : Real.sin cap ≤ c * Real.cos cap)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ cap) (hsum : ∑ j, g j = 2 * Real.pi) :
    ((B : ℝ) / 2) * (Real.sin (2 * Real.pi / (B : ℝ)) + c * (1 - Real.cos (2 * Real.pi / (B : ℝ)))) ≤
      (1 / 2) * ∑ j, (Real.sin (g j) + c * (1 - Real.cos (g j))) := by
  let f : ℝ → ℝ := fun t => Real.sin t + c * (1 - Real.cos t)
  let f' : ℝ → ℝ := fun t => Real.cos t + c * Real.sin t
  have hd1 : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h1 := Real.hasDerivAt_sin t
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul c
    convert h1.add h2 using 1; dsimp [f']; ring
  have hd2 : ∀ t, HasDerivAt f' (c * Real.cos t - Real.sin t) t := fun t => by
    have h1 := Real.hasDerivAt_cos t
    have h2 := (Real.hasDerivAt_sin t).const_mul c
    convert h1.add h2 using 1; ring
  have hconv : ConvexOn ℝ (Set.Icc 0 cap) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 cap)
      (show Differentiable ℝ f from fun t => (hd1 t).differentiableAt).continuous.continuousOn
      (fun t _ => (hd1 t).hasDerivWithinAt)
      (fun t _ => (hd2 t).hasDerivWithinAt) ?_
    intro t ht
    have hm := interior_subset ht
    have hs : Real.sin t ≤ Real.sin cap :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hm.1, Real.pi_pos]) hcapPi.le hm.2
    have hcs : Real.cos cap ≤ Real.cos t :=
      Real.cos_le_cos_of_nonneg_of_le_pi hm.1 (by linarith [hcapPi, Real.pi_pos]) hm.2
    nlinarith
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hwt : ∑ _j : Fin B, (1 / (B : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hBpos.ne']
  have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ => (1 / (B : ℝ))) (p := g)
    (fun _ _ => by positivity) hwt (fun j _ => hg j)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum] at hj
  have harg : 1 / (B : ℝ) * (2 * Real.pi) = 2 * Real.pi / (B : ℝ) := by ring
  rw [harg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ (B : ℝ) / 2 by positivity)
  have hlhs : ((B : ℝ) / 2) * ((1 / (B : ℝ)) * ∑ j, f (g j)) = (1 / 2) * ∑ j, f (g j) := by
    field_simp [hBpos.ne']
  linarith

/-- Soundness of `targetLowerQ` via `CircleAnchorArea.sineArea_lower_two_pi_concave` (for
`chordPrice = 0`) and `convex_winding_jensen` (for `chordPrice > 0`). -/
theorem targetLowerQ_sound {B : Nat} {capTurn chordPrice target : ℚ}
    (hchk : targetLowerQ B capTurn chordPrice = some target)
    (g : Fin B → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 2 * Real.pi * (capTurn : ℝ))
    (hsum : ∑ j, g j = 2 * Real.pi) :
    (target : ℝ) ≤
      (1 / 2) * ∑ j, (Real.sin (g j) + (chordPrice : ℝ) * (1 - Real.cos (g j))) := by
  unfold targetLowerQ at hchk
  split_ifs at hchk with hcp0 hcpPos
  · have hcp : chordPrice = 0 := beq_iff_eq.mp hcp0
    subst hcp
    unfold areaLowerQ at hchk
    dsimp only at hchk
    split_ifs at hchk with hcap hrem
    · simp only [Option.some.injEq] at hchk
      subst hchk
      set k : Nat := capTurn.den / capTurn.num.toNat
      have hcap' : 0 < capTurn ∧ capTurn < 1 / 2 := by simpa [Bool.and_eq_true] using hcap
      have hrem' : 0 ≤ 1 - (k : ℚ) * capTurn ∧ 1 - (k : ℚ) * capTurn ≤ capTurn := by
        simpa [Bool.and_eq_true] using hrem
      have hc0 : 0 ≤ 2 * Real.pi * (capTurn : ℝ) := by
        have : (0 : ℝ) < (capTurn : ℝ) := by exact_mod_cast hcap'.1
        positivity
      have hcPi : 2 * Real.pi * (capTurn : ℝ) ≤ Real.pi := by
        have hlt : (capTurn : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hcap'.2
        norm_num at hlt
        nlinarith [Real.pi_pos]
      have hl : (k : ℝ) * (2 * Real.pi * (capTurn : ℝ)) ≤ 2 * Real.pi := by
        have h1 : (0 : ℝ) ≤ ((1 - (k : ℚ) * capTurn : ℚ) : ℝ) := Rat.cast_nonneg.mpr hrem'.1
        push_cast at h1
        nlinarith [Real.pi_pos]
      have hu : 2 * Real.pi ≤ ((k + 1 : Nat) : ℝ) * (2 * Real.pi * (capTurn : ℝ)) := by
        have h1 : ((1 - (k : ℚ) * capTurn : ℚ) : ℝ) ≤ (capTurn : ℝ) := Rat.cast_le.mpr hrem'.2
        push_cast at h1 ⊢
        nlinarith [Real.pi_pos]
      have hconc := sineArea_lower_two_pi_concave g k hc0 hcPi hg hsum hl hu
      have hsCap := (FixedIv.sin_contains
        (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains capTurn))).1
      have hsRem := (FixedIv.sin_contains
        (FixedIv.mul_contains FixedIv.twoPi_contains
          (FixedIv.ofRat_contains (1 - (k : ℚ) * capTurn)))).1
      have harg : 2 * Real.pi * ((1 - (k : ℚ) * capTurn : ℚ) : ℝ) =
          2 * Real.pi - (k : ℝ) * (2 * Real.pi * (capTurn : ℝ)) := by push_cast; ring
      rw [harg] at hsRem
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have htarget : (((k : ℚ) * fixedLoQ (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn))) +
          fixedLoQ (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat (1 - (k : ℚ) * capTurn))))) / 2 : ℚ) ≤
          ((k : ℝ) * Real.sin (2 * Real.pi * (capTurn : ℝ)) +
            Real.sin (2 * Real.pi - (k : ℝ) * (2 * Real.pi * (capTurn : ℝ)))) / 2 := by
        unfold fixedLoQ; push_cast
        have hkm := mul_le_mul_of_nonneg_left hsCap hk0
        linarith
      simpa only [Rat.cast_zero, zero_mul, add_zero] using htarget.trans hconc
  · unfold convexWindingLowerQ at hchk
    dsimp only at hchk
    split_ifs at hchk with hdom hcurv
    · simp only [Option.some.injEq] at hchk
      subst hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom hcurv
      rcases hdom with ⟨⟨⟨hB3, hBcap⟩, hcapQ⟩, hcp⟩
      have hBpos : 0 < B := by omega
      have hc0 : (0 : ℝ) < (chordPrice : ℝ) := by exact_mod_cast hcp
      have hcap0 : 0 < 2 * Real.pi * (capTurn : ℝ) := by
        have h1 : (0 : ℚ) < (1 : ℚ) / (B : ℚ) := by positivity
        have h2 : (0 : ℝ) < (capTurn : ℝ) := by exact_mod_cast (h1.trans_le hBcap)
        positivity
      have hcapPi : 2 * Real.pi * (capTurn : ℝ) < Real.pi / 2 := by
        have hlt : (capTurn : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr hcapQ
        norm_num at hlt
        nlinarith [Real.pi_pos]
      have hcCap := FixedIv.cos_contains
        (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains capTurn))
      have hsCap := FixedIv.sin_contains
        (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains capTurn))
      have hcurvR : Real.sin (2 * Real.pi * (capTurn : ℝ)) ≤
          (chordPrice : ℝ) * Real.cos (2 * Real.pi * (capTurn : ℝ)) := by
        have hle : (fixedHiQ (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn))) : ℝ) ≤
            (chordPrice : ℝ) * (fixedLoQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofRat capTurn))) : ℝ) := by
          exact_mod_cast hcurv.2
        unfold fixedHiQ fixedLoQ at hle; push_cast at hle
        nlinarith [hsCap.2, hcCap.1]
      have hj := convex_winding_jensen hBpos g hc0 hcap0 hcapPi hcurvR hg hsum
      have havg : FixedIv.Contains (FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 B)) (2 * Real.pi / (B : ℝ)) := by
        have h1 := FixedIv.ofFrac_contains (num := (1 : Int)) (den := (B : Int))
          (show (B : Int) ≠ 0 by exact_mod_cast hBpos.ne')
        push_cast at h1
        simpa [div_eq_mul_inv] using FixedIv.mul_contains FixedIv.twoPi_contains h1
      have hsAvg := (FixedIv.sin_contains havg).1
      have hcAvg := (FixedIv.cos_contains havg).2
      have hBnn : (0 : ℝ) ≤ (B : ℝ) / 2 := by positivity
      have hlb : ((((B : ℚ) / 2) * (fixedLoQ (FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 B))) +
          chordPrice * (1 - fixedHiQ (FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 B))))) : ℚ) : ℝ) ≤
          ((B : ℝ) / 2) * (Real.sin (2 * Real.pi / (B : ℝ)) +
            (chordPrice : ℝ) * (1 - Real.cos (2 * Real.pi / (B : ℝ)))) := by
        unfold fixedLoQ fixedHiQ; push_cast
        have hinner : ((FixedIv.sin (FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 B))).lo : ℝ) / (S : ℝ) +
            (chordPrice : ℝ) * (1 - ((FixedIv.cos (FixedIv.mul FixedIv.twoPi (FixedIv.ofFrac 1 B))).hi : ℝ) / (S : ℝ)) ≤
            Real.sin (2 * Real.pi / (B : ℝ)) + (chordPrice : ℝ) * (1 - Real.cos (2 * Real.pi / (B : ℝ))) := by
          nlinarith [hsAvg, hcAvg]
        exact mul_le_mul_of_nonneg_left hinner hBnn
      exact hlb.trans hj

/-- Triangle-inequality distance bound along unit-radius rods for `computeHopDists`. -/
theorem computeHopDists_sound {N : Nat} (z : Fin N → Point) {r : ℝ} (_hr : 0 ≤ r)
    (rods : List (Nat × Nat))
    (hrods : ∀ e ∈ rods, ∀ (hu : e.1 < N) (hv : e.2 < N),
      length (vsub (z ⟨e.1, hu⟩) (z ⟨e.2, hv⟩)) ≤ r)
    (src : Fin N) (maxHops : Nat) (hmax : maxHops < 99) :
    ∀ (v : Fin N),
      let d := (computeHopDists N src.val maxHops rods).getD v.val 99
      d ≤ maxHops → length (vsub (z v) (z src)) ≤ (d : ℝ) * r := by
  let Inv (d : Array Nat) : Prop :=
    d.size = N ∧
    ∀ v : Fin N, d.getD v.val 99 ≤ maxHops → length (vsub (z v) (z src)) ≤ (d.getD v.val 99 : ℝ) * r
  have hupd : ∀ (arr : Array Nat) (p q : Nat), Inv arr →
      (∀ (hp : p < N) (hq : q < N), length (vsub (z ⟨q, hq⟩) (z ⟨p, hp⟩)) ≤ r) →
      Inv (if arr.getD p 99 + 1 < arr.getD q 99 then arr.set! q (arr.getD p 99 + 1) else arr) := by
    intro arr p q ⟨hszN, harr⟩ hpq
    split_ifs with hlt
    · refine ⟨by rw [Array.set!, Array.size_setIfInBounds, hszN], ?_⟩
      intro w hw
      by_cases hq : q < arr.size
      · by_cases hwq : w.val = q
        · have hget : (arr.set! q (arr.getD p 99 + 1)).getD w.val 99 = arr.getD p 99 + 1 := by
            subst hwq; simp [Array.set!, Array.setIfInBounds, hq, Array.getD]
          rw [hget] at hw ⊢
          have hpN : p < N := by
            by_contra hpge
            have hge : arr.size ≤ p := by omega
            have hd99 : arr.getD p 99 = 99 := by simp [Array.getD, show ¬ p < arr.size by omega]
            omega
          have hpLe : arr.getD p 99 ≤ maxHops := by omega
          have h1 := harr ⟨p, hpN⟩ hpLe
          have h2 := hpq hpN (hwq ▸ w.isLt)
          have htri := DiskCovering.Geometry.Basic.length_vsub_triangle (z w) (z ⟨p, hpN⟩) (z src)
          have h2' : length (vsub (z w) (z ⟨p, hpN⟩)) ≤ r := by
            have hw' : w = ⟨q, hwq ▸ w.isLt⟩ := Fin.ext hwq
            rw [hw']; exact h2
          push_cast; linarith
        · have hget : (arr.set! q (arr.getD p 99 + 1)).getD w.val 99 = arr.getD w.val 99 := by
            simp only [Array.set!, Array.setIfInBounds, hq, ↓reduceDIte]
            have hwsz : w.val < arr.size := by omega
            simp [Array.getD, hwsz, Array.getElem_set_ne _ _ (Ne.symm hwq)]
          rw [hget] at hw ⊢
          exact harr w hw
      · have hset : arr.set! q (arr.getD p 99 + 1) = arr := by
          simp [Array.set!, Array.setIfInBounds, hq]
        rw [hset] at hw ⊢
        exact harr w hw
    · exact ⟨hszN, harr⟩
  have hrelax : ∀ (rs : List (Nat × Nat)) (d : Array Nat), Inv d →
      (∀ e ∈ rs, ∀ (hu : e.1 < N) (hv : e.2 < N), length (vsub (z ⟨e.1, hu⟩) (z ⟨e.2, hv⟩)) ≤ r) →
      Inv (relaxHopStep rs d) := by
    intro rs
    induction rs with
    | nil => intro d hd _; exact hd
    | cons e es ih =>
      intro d hd hrs
      rcases e with ⟨u, v⟩
      have he := hrs (u, v) (by simp)
      have hes : ∀ e' ∈ es, ∀ (hu : e'.1 < N) (hv : e'.2 < N),
          length (vsub (z ⟨e'.1, hu⟩) (z ⟨e'.2, hv⟩)) ≤ r :=
        fun e' hm => hrs e' (List.mem_cons_of_mem _ hm)
      have h1 := hupd d u v hd (fun hu hv => by
        rw [DiskCovering.Geometry.Basic.length_vsub_swap]; exact he hu hv)
      have h2 := hupd _ v u h1 (fun hv hu => he hu hv)
      exact ih _ h2 hes
  have hinit : Inv ((Array.replicate N 99).set! src.val 0) := by
    refine ⟨by simp [Array.set!, Array.setIfInBounds], ?_⟩
    intro v hv
    by_cases hvs : v.val = src.val
    · have hv' : v = src := Fin.ext hvs
      subst hv'
      have h0 : ((Array.replicate N 99).set! v.val 0).getD v.val 99 = 0 := by
        simp [Array.set!, Array.setIfInBounds, Array.getD]
      rw [h0]
      simp [length, sqNorm, vsub]
    · have h99 : ((Array.replicate N 99).set! src.val 0).getD v.val 99 = 99 := by
        have hne : src.val ≠ v.val := Ne.symm hvs
        simp [Array.set!, Array.setIfInBounds, Array.getD, v.isLt,
          Array.getElem_set_ne _ _ hne]
      rw [h99] at hv
      omega
  have hfold : ∀ (l : List Nat) (d : Array Nat), Inv d →
      Inv (l.foldl (fun acc _ => relaxHopStep rods acc) d) := by
    intro l
    induction l with
    | nil => intro d hd; exact hd
    | cons _ ls ih => intro d hd; exact ih _ (hrelax rods d hd hrods)
  exact (hfold (List.range maxHops) _ hinit).2

/-- Chord-angle bound from unit-circle Euclidean chord length `≤ m * U`. -/
theorem chordCapInt_sound {U : ℚ} {m : Nat} {bnd : Int}
    (hcap : chordCapInt U m = some bnd) {p q : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1) (_hU : 0 ≤ (U : ℝ))
    (hchord : length (vsub q p) ≤ (m : ℝ) * (U : ℝ)) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn p q| ≤
      (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
  unfold chordCapInt at hcap
  cases has : FixedIv.asin (FixedIv.ofRat ((m : ℚ) * U / 2)) with
  | none => simp [has] at hcap
  | some iv =>
    simp only [has, Option.some.injEq] at hcap
    subst hcap
    have hcont := FixedIv.asin_contains has (FixedIv.ofRat_contains ((m : ℚ) * U / 2))
    have hsin_eq : 2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) =
        length (vsub q p) := by
      have ha := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
      have hsin_nn : 0 ≤ Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])
      have hlp : length p = 1 := by simp [length, hp]
      have hlq : length q = 1 := by simp [length, hq]
      have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram p q
      have hdist := sqDist_eq q p
      have hcos_half : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) =
          1 - 2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) ^ 2 := by
        have h := Real.cos_two_mul (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2)
        have h2 : 2 * (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) =
            DiskCovering.Geometry.Basic.VectorAngle.angle p q := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2)]
      have hsq : (2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2)) ^ 2 =
          length (vsub q p) ^ 2 := by
        rw [length_sq]
        have hdot_sym : dot q p = dot p q := by dsimp [dot]; ring
        change _ = sqDist q p
        rw [hdist, hp, hq, hdot_sym, hgram, hlp, hlq, hcos_half]
        ring
      have hnn1 : 0 ≤ 2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) := by linarith
      have hnn2 : 0 ≤ length (vsub q p) := length_nonneg _
      nlinarith
    have ha := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
    have hsin_le : Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) ≤
        ((m : ℚ) * U / 2 : ℚ) := by
      push_cast; linarith
    have harcsin := Real.arcsin_le_arcsin hsin_le
    rw [Real.arcsin_sin (by linarith [ha.1, Real.pi_pos]) (by linarith [ha.2])] at harcsin
    have hhi : Real.arcsin (((m : ℚ) * U / 2 : ℚ) : ℝ) ≤ (iv.hi : ℝ) / (S : ℝ) := hcont.1.2
    have hangle_le : DiskCovering.Geometry.Basic.VectorAngle.angle p q ≤
        2 * ((iv.hi : ℝ) / (S : ℝ)) := by linarith
    have hcdiv := FixedIv.real_le_cdivPos (2 * iv.hi * angleScale) S S_pos
    have hmul_eq : ((2 * iv.hi * angleScale : Int) : ℝ) / (S : ℝ) =
        2 * ((iv.hi : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by push_cast; ring
    have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
    have hangle_bnd : DiskCovering.Geometry.Basic.VectorAngle.angle p q ≤
        (cdivPos (2 * iv.hi * angleScale) S : ℝ) / (angleScale : ℝ) := by
      rw [le_div_iff₀ haScale]
      have h1 := mul_le_mul_of_nonneg_right hangle_le haScale.le
      linarith [hcdiv, hmul_eq]
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc
      DiskCovering.Geometry.Basic.VectorAngle.angle p q / (2 * Real.pi) ≤
          ((cdivPos (2 * iv.hi * angleScale) S : ℝ) / (angleScale : ℝ)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hangle_bnd h2pi.le
      _ = (cdivPos (2 * iv.hi * angleScale) S : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
        rw [div_div]; ring

/-- Geometric realization of a `HermitianCert`: actual points `z: Fin (B + n + F) → Point`,
ordered anchor gaps `g: Fin B → ℝ`, and working covering radius `0 < r ≤ cert.U`. -/
structure HermitianRealization (cert : HermitianCert) where
  r : ℝ
  r_pos : 0 < r
  r_le_U : r ≤ (cert.U : ℝ)
  z : Fin (cert.B + cert.n + cert.faces.size) → Point
  g : Fin cert.B → ℝ
  phase : ℝ
  gap_nonneg : ∀ j : Fin cert.B, 0 ≤ g j
  gap_le_arcsin : ∀ j : Fin cert.B, g j ≤ 2 * Real.arcsin r
  gap_sum : ∑ j : Fin cert.B, g j = 2 * Real.pi
  anchor_polar : ∀ j : Fin cert.B,
    z ⟨j.val, by omega⟩ =
      (Real.cos (phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum g j.val),
       Real.sin (phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum g j.val))
  anchor_rod_eq : ∀ (j : Fin cert.B) (hj1 : cert.B + j.val < cert.B + cert.n + cert.faces.size)
      (hj2 : cert.B + (j.val + 1) % cert.B < cert.B + cert.n + cert.faces.size),
    sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + j.val, hj1⟩) =
      sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + (j.val + 1) % cert.B, hj2⟩)
  anchor_rod_le : ∀ (j : Fin cert.B) (hj1 : cert.B + j.val < cert.B + cert.n + cert.faces.size),
    sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + j.val, hj1⟩) ≤ r ^ 2
  anchor_voronoi : ∀ (j : Fin cert.B) (x : Fin cert.n)
      (hj1 : cert.B + j.val < cert.B + cert.n + cert.faces.size)
      (hx : cert.B + x.val < cert.B + cert.n + cert.faces.size),
    sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + j.val, hj1⟩) ≤
      sqDist (z ⟨j.val, by omega⟩) (z ⟨cert.B + x.val, hx⟩)
  face_rod_eq : ∀ (fi : Fin cert.faces.size),
    let (u, v, w) := cert.faces[fi]
    ∀ (hu : cert.B + u < cert.B + cert.n + cert.faces.size)
      (hv : cert.B + v < cert.B + cert.n + cert.faces.size)
      (hw : cert.B + w < cert.B + cert.n + cert.faces.size),
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + u, hu⟩) =
      sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + v, hv⟩) ∧
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + u, hu⟩) =
      sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + w, hw⟩)
  face_rod_le : ∀ (fi : Fin cert.faces.size),
    let (u, _, _) := cert.faces[fi]
    ∀ (hu : cert.B + u < cert.B + cert.n + cert.faces.size),
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + u, hu⟩) ≤ r ^ 2
  face_empty_circle : ∀ (fi : Fin cert.faces.size) (x : Fin cert.n),
    let (u, _, _) := cert.faces[fi]
    ∀ (hu : cert.B + u < cert.B + cert.n + cert.faces.size)
      (hx : cert.B + x.val < cert.B + cert.n + cert.faces.size),
    sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + u, hu⟩) ≤
      sqDist (z ⟨cert.B + cert.n + fi.val, by omega⟩) (z ⟨cert.B + x.val, hx⟩)
  face_orient_nonneg : ∀ (fi : Fin cert.faces.size),
    let (u, v, w) := cert.faces[fi]
    ∀ (hu : cert.B + u < cert.B + cert.n + cert.faces.size)
      (hv : cert.B + v < cert.B + cert.n + cert.faces.size)
      (hw : cert.B + w < cert.B + cert.n + cert.faces.size),
    0 ≤ (cross (z ⟨cert.B + u, hu⟩) (z ⟨cert.B + v, hv⟩) +
         cross (z ⟨cert.B + v, hv⟩) (z ⟨cert.B + w, hw⟩) +
         cross (z ⟨cert.B + w, hw⟩) (z ⟨cert.B + u, hu⟩)) / 2
  witness_norm_le : ∀ (fi : Fin cert.faces.size),
    sqNorm (z ⟨cert.B + cert.n + fi.val, by omega⟩) ≤ 1
  center_radial_wall : ∀ (i : Fin cert.n),
    sqNorm (z ⟨cert.B + i.val, by omega⟩) ≤ 1 - r ^ 2
  area_O_le :
    (hBn : cert.B ≤ cert.n) →
    (1 / 2 : ℝ) * (∑ j : Fin cert.B,
      cross (z ⟨cert.B + j.val, by omega⟩)
        (z ⟨cert.B + (j.val + 1) % cert.B,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1)
            (Nat.pos_of_ne_zero (by intro h; have := j.isLt; omega))) cert.B) (by omega)⟩)) ≤
      ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * A0 * r ^ 2
  area_S_le :
    (hBKn : cert.B + cert.K ≤ cert.n) →
    (1 / 2 : ℝ) * (∑ i : Fin cert.K,
      cross (z ⟨cert.B + cert.B + i.val, by omega⟩)
        (z ⟨cert.B + cert.B + (i.val + 1) % cert.K,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (i.val + 1)
            (Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega))) (cert.B + cert.B)) (by omega)⟩)) ≤
      ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * A0 * r ^ 2

/-- Lifted anchor angle `θ_k = prefixSum g k` (in radians). -/
def liftedAngle {cert : HermitianCert} (R : HermitianRealization cert) (k : Nat) : ℝ :=
  DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g k

/-- Scaled integer-unit anchor angle `angleScale * θ_k` for `IntegerDifferenceClosure`. -/
def scaledAngle {cert : HermitianCert} (R : HermitianRealization cert) (k : Nat) : ℝ :=
  (angleScale : ℝ) * liftedAngle R k

private theorem anchor_sqNorm {cert : HermitianCert} (R : HermitianRealization cert)
    (j : Fin cert.B) : sqNorm (R.z ⟨j.val, by omega⟩) = 1 := by
  rw [R.anchor_polar j]
  unfold sqNorm
  have := Real.sin_sq_add_cos_sq (R.phase + liftedAngle R j.val)
  dsimp [liftedAngle] at this
  linarith

private theorem anchor_length_one {cert : HermitianCert} (R : HermitianRealization cert)
    (j : Fin cert.B) : length (R.z ⟨j.val, by omega⟩) = 1 := by
  simp [length, anchor_sqNorm R j]

private theorem liftedAngle_bounds {cert : HermitianCert} (R : HermitianRealization cert)
    (k : Nat) : 0 ≤ liftedAngle R k ∧ liftedAngle R k ≤ 2 * Real.pi := by
  unfold liftedAngle DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exact R.gap_nonneg i; exact le_rfl
  · calc
      (∑ i : Fin cert.B, if i.val < k then R.g i else 0) ≤ ∑ i : Fin cert.B, R.g i :=
        Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact R.gap_nonneg i
      _ = 2 * Real.pi := R.gap_sum

private theorem turn_polar_step {a b : ℝ} (hab0 : 0 ≤ b - a) (habPi : b - a < Real.pi) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) =
      (b - a) / (2 * Real.pi) := by
  have hp1 : sqNorm (Real.cos a, Real.sin a) = 1 := by
    unfold sqNorm; linarith [Real.sin_sq_add_cos_sq a]
  have hp2 : sqNorm (Real.cos b, Real.sin b) = 1 := by
    unfold sqNorm; linarith [Real.sin_sq_add_cos_sq b]
  have hl1 : length (Real.cos a, Real.sin a) = 1 := by simp [length, hp1]
  have hl2 : length (Real.cos b, Real.sin b) = 1 := by simp [length, hp2]
  have hcos : dot (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = Real.cos (b - a) := by
    unfold dot; rw [Real.cos_sub]; ring
  have hsin : cross (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = Real.sin (b - a) := by
    unfold cross; rw [Real.sin_sub]; ring
  have hsin_nn : 0 ≤ Real.sin (b - a) := Real.sin_nonneg_of_nonneg_of_le_pi hab0 habPi.le
  have hang : DiskCovering.Geometry.Basic.VectorAngle.angle (Real.cos a, Real.sin a)
      (Real.cos b, Real.sin b) = b - a := by
    unfold DiskCovering.Geometry.Basic.VectorAngle.angle
    rw [hcos, hl1, hl2, mul_one, div_one, Real.arccos_cos hab0 habPi.le]
  unfold DiskCovering.Geometry.Basic.SignedAngle.turn DiskCovering.Geometry.Basic.SignedAngle.value
  simp only [hsin, hang, hsin_nn, ↓reduceIte]

private theorem unitRods_bound {cert : HermitianCert} (R : HermitianRealization cert)
    (_hB : 0 < cert.B) (hBn : cert.B < cert.n)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n) :
    ∀ e ∈ unitRods cert.n cert.B cert.faces,
      ∀ (hu : e.1 < cert.B + cert.n + cert.faces.size)
        (hv : e.2 < cert.B + cert.n + cert.faces.size),
        length (vsub (R.z ⟨e.1, hu⟩) (R.z ⟨e.2, hv⟩)) ≤ R.r := by
  intro e he hu hv
  have hsq_le : ∀ p q : Point, sqDist p q ≤ R.r ^ 2 → length (vsub p q) ≤ R.r := by
    intro p q hsq
    have h1 : length (vsub p q) ^ 2 ≤ R.r ^ 2 := by
      rw [length_sq]; exact hsq
    nlinarith [length_nonneg (vsub p q), R.r_pos]
  unfold unitRods at he
  rcases List.mem_append.mp he with hanc | hfac
  · rcases List.mem_flatMap.mp hanc with ⟨j, hj, hmem⟩
    have hjB : j < cert.B := List.mem_range.mp hj
    rcases List.mem_cons.mp hmem with rfl | hmem2
    · exact hsq_le _ _ (R.anchor_rod_le ⟨j, hjB⟩ hv)
    · rcases List.mem_singleton.mp hmem2 with rfl
      have heq := R.anchor_rod_eq ⟨j, hjB⟩ (by omega) hv
      exact hsq_le _ _ (heq ▸ R.anchor_rod_le ⟨j, hjB⟩ (by omega))
  · rcases List.mem_flatMap.mp hfac with ⟨fi, hfi, hmem⟩
    have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
    have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by
      simp [Array.getD, hfiF]
    rw [hfget] at hmem
    have hmemF : cert.faces[fi] ∈ cert.faces.toList := Array.getElem_mem_toList hfiF
    have hvb := hfaces _ hmemF
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩
    rw [htri] at hmem hvb
    dsimp only at hvb
    have hfeq := R.face_rod_eq ⟨fi, hfiF⟩
    have hfle := R.face_rod_le ⟨fi, hfiF⟩
    simp only [Fin.getElem_fin, htri] at hfeq hfle
    rcases List.mem_cons.mp hmem with rfl | hmem2
    · exact hsq_le _ _ (hfle hv)
    · rcases List.mem_cons.mp hmem2 with rfl | hmem3
      · have heq := (hfeq (by omega) hv (by omega)).1
        exact hsq_le _ _ (heq ▸ hfle (by omega))
      · rcases List.mem_singleton.mp hmem3 with rfl
        have heq := (hfeq (by omega) (by omega) hv).2
        exact hsq_le _ _ (heq ▸ hfle (by omega))

/-- Soundness of ALL `baseDBMEdges` (adjacent gaps, wrap-around, and 8-hop `ShortTurnPath` bounds). -/
theorem baseDBMEdges_sound {cert : HermitianCert} (R : HermitianRealization cert)
    (hB : 0 < cert.B) (hBn : cert.B < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hUhalf : (cert.U : ℝ) < 1 / 2)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    {capRadInt : Int} (hcapRad : 2 * Real.arcsin (cert.U : ℝ) * (angleScale : ℝ) ≤ (capRadInt : ℝ)) :
    ∀ e ∈ baseDBMEdges (cert.B + cert.n + cert.faces.size) cert.B cert.U capRadInt
        (unitRods cert.n cert.B cert.faces),
      scaledAngle R e.target - scaledAngle R e.source ≤ (e.weight : ℝ) := by
  have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
  have hgapCap : ∀ j : Fin cert.B, (angleScale : ℝ) * R.g j ≤ (capRadInt : ℝ) := fun j => by
    have h1 := R.gap_le_arcsin j
    have h2 : Real.arcsin R.r ≤ Real.arcsin (cert.U : ℝ) := Real.arcsin_le_arcsin R.r_le_U
    have h3 : R.g j * (angleScale : ℝ) ≤ 2 * Real.arcsin (cert.U : ℝ) * (angleScale : ℝ) := by
      nlinarith
    linarith
  have hgapPi : ∀ j : Fin cert.B, R.g j < Real.pi := fun j => by
    have h1 := R.gap_le_arcsin j
    have h2 : Real.arcsin R.r ≤ Real.arcsin (1 / 2 : ℝ) :=
      Real.arcsin_le_arcsin (R.r_le_U.trans hUhalf.le)
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hhalf] at h2
    linarith [Real.pi_pos]
  intro e he
  unfold baseDBMEdges at he
  rcases List.mem_append.mp he with h12 | hpath
  · rcases List.mem_append.mp h12 with hadj | hwrap
    · rcases List.mem_flatMap.mp hadj with ⟨j, hj, hm⟩
      have hjB : j < cert.B - 1 := List.mem_range.mp hj
      have hjLt : j < cert.B := by omega
      have hstep := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨j, hjLt⟩
      rcases List.mem_cons.mp hm with rfl | hm2
      · unfold scaledAngle liftedAngle
        rw [← mul_sub, hstep]
        exact hgapCap ⟨j, hjLt⟩
      · rcases List.mem_singleton.mp hm2 with rfl
        unfold scaledAngle liftedAngle
        rw [← mul_sub, show DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j -
            DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j + 1) = -R.g ⟨j, hjLt⟩ by linarith]
        have hnn := R.gap_nonneg ⟨j, hjLt⟩
        push_cast; nlinarith
    · simp only [hB, ↓reduceIte] at hwrap
      have hlast : cert.B - 1 < cert.B := by omega
      have hstep := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨cert.B - 1, hlast⟩
      have hB_eq : (cert.B - 1) + 1 = cert.B := by omega
      rw [hB_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hstep
      rcases List.mem_cons.mp hwrap with rfl | hm2
      · unfold scaledAngle liftedAngle
        simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, mul_zero,
          zero_sub, Int.cast_sub]
        have hg := hgapCap ⟨cert.B - 1, hlast⟩
        have htl := tauLo_le
        nlinarith
      · rcases List.mem_singleton.mp hm2 with rfl
        unfold scaledAngle liftedAngle
        simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, mul_zero, sub_zero]
        have hbd := (liftedAngle_bounds R (cert.B - 1)).2
        have hth := le_tauHi
        unfold liftedAngle at hbd
        nlinarith
  · -- 8-hop ShortTurnPath lifting.
    unfold anchorPathEdges at hpath
    rcases List.mem_flatMap.mp hpath with ⟨j, hj, hkmem⟩
    have hjB : j < cert.B := List.mem_range.mp hj
    rcases List.mem_flatMap.mp hkmem with ⟨k, hk, hrest⟩
    have hkB : k < cert.B := List.mem_range.mp hk
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte] at hrest
      set m := (computeHopDists (cert.B + cert.n + cert.faces.size) j 8
        (unitRods cert.n cert.B cert.faces)).getD k 99
      by_cases hm : (decide (1 ≤ m) && decide (m ≤ 8)) = true
      · simp only [hm, ↓reduceIte] at hrest
        have hm' : 1 ≤ m ∧ m ≤ 8 := by simpa [Bool.and_eq_true] using hm
        cases hcap : chordCapInt cert.U m with
        | none => simp [hcap] at hrest
        | some bnd =>
          simp only [hcap] at hrest
          have hdist_r := computeHopDists_sound R.z R.r_pos.le
            (unitRods cert.n cert.B cert.faces) (unitRods_bound R hB hBn hfaces)
            ⟨j, by omega⟩ 8 (by decide) ⟨k, by omega⟩ hm'.2
          have hdist_U : length (vsub (R.z ⟨k, by omega⟩) (R.z ⟨j, by omega⟩)) ≤ (m : ℝ) * (cert.U : ℝ) :=
            hdist_r.trans (mul_le_mul_of_nonneg_left R.r_le_U (Nat.cast_nonneg m))
          have hturn_jk := chordCapInt_sound hcap (anchor_sqNorm R ⟨j, hjB⟩) (anchor_sqNorm R ⟨k, hkB⟩)
            hUpos.le hdist_U
          have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
          have h2piA : (0 : ℝ) < 2 * Real.pi * (angleScale : ℝ) := by positivity
          rcases List.mem_append.mp hrest with hfwd | hbwd
          · by_cases hsmall : ((k - j : Nat) : Int) * capRadInt + bnd < tauLo
            · simp only [hsmall, ↓reduceIte, List.mem_singleton] at hfwd
              subst hfwd
              let p : Nat → Point := fun t =>
                R.z ⟨(j + t) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j + t) hB) (by omega)⟩
              have hp_pos : ∀ t, t ≤ k - j → 0 < length (p t) := fun t _ => by
                rw [anchor_length_one R ⟨(j + t) % cert.B, Nat.mod_lt _ hB⟩]; norm_num
              have hstep_turn : ∀ (t : Nat) (_ht : t < k - j),
                  DiskCovering.Geometry.Basic.SignedAngle.turn (p t) (p (t + 1)) =
                    R.g ⟨j + t, by omega⟩ / (2 * Real.pi) := by
                intro t ht
                have hm1 : (j + t) % cert.B = j + t := Nat.mod_eq_of_lt (by omega)
                have hm2 : (j + (t + 1)) % cert.B = j + t + 1 := Nat.mod_eq_of_lt (by omega)
                dsimp [p]
                have h1 : R.z ⟨(j + t) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j + t) hB) (by omega)⟩ =
                    R.z ⟨j + t, by omega⟩ := by congr 1; exact Fin.ext hm1
                have h2 : R.z ⟨(j + (t + 1)) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j + (t + 1)) hB) (by omega)⟩ =
                    R.z ⟨j + t + 1, by omega⟩ := by congr 1; exact Fin.ext hm2
                rw [h1, h2, R.anchor_polar ⟨j + t, by omega⟩, R.anchor_polar ⟨j + t + 1, by omega⟩]
                have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨j + t, by omega⟩
                have hdiff : (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j + t + 1)) -
                    (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j + t)) =
                    R.g ⟨j + t, by omega⟩ := by linarith
                rw [turn_polar_step (by linarith [R.gap_nonneg ⟨j + t, by omega⟩])
                  (by linarith [hgapPi ⟨j + t, by omega⟩]), hdiff]
              have he_bnd : ∀ t, t < k - j →
                  |DiskCovering.Geometry.Basic.SignedAngle.turn (p t) (p (t + 1))| ≤
                    (capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                intro t ht
                rw [hstep_turn t ht, abs_of_nonneg (div_nonneg (R.gap_nonneg _) h2pi.le)]
                rw [div_le_div_iff₀ h2pi h2piA]
                have := hgapCap ⟨j + t, by omega⟩
                nlinarith [Real.pi_pos]
              have hp0 : p 0 = R.z ⟨j, by omega⟩ := by
                dsimp [p]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hjB)
              have hpk : p (k - j) = R.z ⟨k, by omega⟩ := by
                dsimp [p]; congr 1; apply Fin.ext
                change (j + (k - j)) % cert.B = k
                rw [show j + (k - j) = k by omega]; exact Nat.mod_eq_of_lt hkB
              have hend : |DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p (k - j))| ≤
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                rw [hp0, hpk]; exact hturn_jk
              have hsmallR : ((k - j : Nat) : ℝ) * ((capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ))) +
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) < 1 := by
                have hltI : (((k - j : Nat) : Int) * capRadInt + bnd : ℝ) < (tauLo : ℝ) := by
                  exact_mod_cast hsmall
                have htl := tauLo_le
                have hnum : ((k - j : Nat) : ℝ) * (capRadInt : ℝ) + (bnd : ℝ) <
                    2 * Real.pi * (angleScale : ℝ) := by push_cast at hltI; linarith
                rw [← mul_div_assoc, ← add_div, div_lt_one h2piA]
                exact hnum
              have hlift := prefix_eq_turn_of_edge_bound hp_pos he_bnd hend hsmallR
              have hpref_eq : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» p (k - j) =
                  (liftedAngle R k - liftedAngle R j) / (2 * Real.pi) := by
                unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
                have hcongr : (∑ t ∈ Finset.range (k - j),
                    DiskCovering.Geometry.Basic.SignedAngle.turn (p t) (p (t + 1))) =
                    ∑ t ∈ Finset.range (k - j),
                      (liftedAngle R (j + t + 1) - liftedAngle R (j + t)) / (2 * Real.pi) := by
                  apply Finset.sum_congr rfl
                  intro t ht
                  have htl : t < k - j := Finset.mem_range.mp ht
                  rw [hstep_turn t htl]
                  unfold liftedAngle
                  rw [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨j + t, by omega⟩]
                rw [hcongr, ← Finset.sum_div]
                congr 1
                have htele : ∀ d, j + d ≤ cert.B →
                    (∑ t ∈ Finset.range d, (liftedAngle R (j + t + 1) - liftedAngle R (j + t))) =
                      liftedAngle R (j + d) - liftedAngle R j := by
                  intro d
                  induction d with
                  | zero => intro _; simp
                  | succ d ih =>
                    intro hd
                    rw [Finset.sum_range_succ, ih (by omega)]
                    have : j + (d + 1) = j + d + 1 := by omega
                    rw [this]; ring
                rw [htele (k - j) (by omega), show j + (k - j) = k by omega]
              have hle_bnd : (liftedAngle R k - liftedAngle R j) / (2 * Real.pi) ≤
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                rw [← hpref_eq, hlift]
                exact (le_abs_self _).trans hend
              unfold scaledAngle
              rw [← mul_sub]
              have hmul := mul_le_mul_of_nonneg_right hle_bnd h2piA.le
              have h1 : (liftedAngle R k - liftedAngle R j) / (2 * Real.pi) * (2 * Real.pi * (angleScale : ℝ)) =
                  (angleScale : ℝ) * (liftedAngle R k - liftedAngle R j) := by
                field_simp [h2pi.ne']
              have h2 : (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) * (2 * Real.pi * (angleScale : ℝ)) =
                  (bnd : ℝ) := by
                field_simp [h2piA.ne']
              linarith
            · simp [hsmall] at hfwd
          · by_cases hsmall : ((cert.B - (k - j) : Nat) : Int) * capRadInt + bnd < tauLo
            · simp only [hsmall, ↓reduceIte, List.mem_singleton] at hbwd
              subst hbwd
              let dSteps : Nat := cert.B - (k - j)
              let p : Nat → Point := fun t =>
                R.z ⟨(k + t) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (k + t) hB) (by omega)⟩
              have hp_pos : ∀ t, t ≤ dSteps → 0 < length (p t) := fun t _ => by
                rw [anchor_length_one R ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩]; norm_num
              have hstep_turn : ∀ (t : Nat) (_ht : t < dSteps),
                  DiskCovering.Geometry.Basic.SignedAngle.turn (p t) (p (t + 1)) =
                    R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩ / (2 * Real.pi) := by
                intro t ht
                set idx := (k + t) % cert.B
                have hidx : idx < cert.B := Nat.mod_lt _ hB
                dsimp [p]
                by_cases hwrap_t : idx + 1 < cert.B
                · have hnxt : (k + (t + 1)) % cert.B = idx + 1 := by
                    have : k + (t + 1) = (k + t) + 1 := by omega
                    rw [this, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < cert.B by omega)]
                    exact Nat.mod_eq_of_lt hwrap_t
                  have h2 : R.z ⟨(k + (t + 1)) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (k + (t + 1)) hB) (by omega)⟩ =
                      R.z ⟨idx + 1, by omega⟩ := by congr 1; exact Fin.ext hnxt
                  rw [h2, R.anchor_polar ⟨idx, hidx⟩, R.anchor_polar ⟨idx + 1, hwrap_t⟩]
                  have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨idx, hidx⟩
                  have hdiff : (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (idx + 1)) -
                      (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g idx) =
                      R.g ⟨idx, hidx⟩ := by linarith
                  rw [turn_polar_step (by linarith [R.gap_nonneg ⟨idx, hidx⟩])
                    (by linarith [hgapPi ⟨idx, hidx⟩]), hdiff]
                · have hidx_last : idx + 1 = cert.B := by omega
                  have hnxt : (k + (t + 1)) % cert.B = 0 := by
                    have : k + (t + 1) = (k + t) + 1 := by omega
                    rw [this, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < cert.B by omega), hidx_last, Nat.mod_self]
                  have h2 : R.z ⟨(k + (t + 1)) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (k + (t + 1)) hB) (by omega)⟩ =
                      R.z ⟨0, by omega⟩ := by congr 1; exact Fin.ext hnxt
                  rw [h2, R.anchor_polar ⟨idx, hidx⟩, R.anchor_polar ⟨0, hB⟩]
                  simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, add_zero]
                  have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨idx, hidx⟩
                  rw [hidx_last, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hst
                  have hper : (Real.cos R.phase, Real.sin R.phase) =
                      (Real.cos (R.phase + 2 * Real.pi), Real.sin (R.phase + 2 * Real.pi)) := by
                    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
                  rw [hper]
                  have hdiff : (R.phase + 2 * Real.pi) -
                      (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g idx) =
                      R.g ⟨idx, hidx⟩ := by linarith
                  rw [turn_polar_step (by linarith [R.gap_nonneg ⟨idx, hidx⟩])
                    (by linarith [hgapPi ⟨idx, hidx⟩]), hdiff]
              have he_bnd : ∀ t, t < dSteps →
                  |DiskCovering.Geometry.Basic.SignedAngle.turn (p t) (p (t + 1))| ≤
                    (capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                intro t ht
                rw [hstep_turn t ht, abs_of_nonneg (div_nonneg (R.gap_nonneg _) h2pi.le)]
                rw [div_le_div_iff₀ h2pi h2piA]
                have := hgapCap ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩
                nlinarith [Real.pi_pos]
              have hp0 : p 0 = R.z ⟨k, by omega⟩ := by
                dsimp [p]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hkB)
              have hpd : p dSteps = R.z ⟨j, by omega⟩ := by
                dsimp [p]; congr 1; apply Fin.ext
                change (k + dSteps) % cert.B = j
                have hsum : k + dSteps = j + cert.B := by dsimp [dSteps]; omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hjB]
              have hturn_kj : |DiskCovering.Geometry.Basic.SignedAngle.turn (R.z ⟨k, by omega⟩)
                  (R.z ⟨j, by omega⟩)| ≤ (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,
                  DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
                rwa [DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hturn_jk
              have hend : |DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p dSteps)| ≤
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                rw [hp0, hpd]; exact hturn_kj
              have hsmallR : ((dSteps : Nat) : ℝ) * ((capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ))) +
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) < 1 := by
                have hltI : (((dSteps : Nat) : Int) * capRadInt + bnd : ℝ) < (tauLo : ℝ) := by
                  exact_mod_cast hsmall
                have htl := tauLo_le
                have hnum : ((dSteps : Nat) : ℝ) * (capRadInt : ℝ) + (bnd : ℝ) <
                    2 * Real.pi * (angleScale : ℝ) := by push_cast at hltI; linarith
                rw [← mul_div_assoc, ← add_div, div_lt_one h2piA]
                exact hnum
              have hlift := prefix_eq_turn_of_edge_bound hp_pos he_bnd hend hsmallR
              have hpref_eq : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» p dSteps =
                  (2 * Real.pi - (liftedAngle R k - liftedAngle R j)) / (2 * Real.pi) := by
                unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
                have hcongr : (∑ t ∈ Finset.range dSteps,
                    DiskCovering.Geometry.Basic.SignedAngle.turn (p t) (p (t + 1))) =
                    (∑ t ∈ Finset.range dSteps, R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩) / (2 * Real.pi) := by
                  rw [Finset.sum_div]
                  exact Finset.sum_congr rfl fun t ht => hstep_turn t (Finset.mem_range.mp ht)
                rw [hcongr]
                congr 1
                have hsplit : dSteps = (cert.B - k) + j := by dsimp [dSteps]; omega
                rw [hsplit, Finset.sum_range_add]
                have hpart1 : (∑ t ∈ Finset.range (cert.B - k), R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩) =
                    2 * Real.pi - liftedAngle R k := by
                  have h1 : ∀ d, k + d ≤ cert.B →
                      (∑ t ∈ Finset.range d, R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩) =
                        liftedAngle R (k + d) - liftedAngle R k := by
                    intro d
                    induction d with
                    | zero => intro _; simp
                    | succ d ih =>
                      intro hd
                      rw [Finset.sum_range_succ, ih (by omega)]
                      have hmod : (k + d) % cert.B = k + d := Nat.mod_eq_of_lt (by omega)
                      have hgf : R.g ⟨(k + d) % cert.B, Nat.mod_lt _ hB⟩ = R.g ⟨k + d, by omega⟩ := by
                        congr 1; exact Fin.ext hmod
                      rw [hgf]
                      unfold liftedAngle
                      have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨k + d, by omega⟩
                      have : k + (d + 1) = k + d + 1 := by omega
                      rw [this]; linarith
                  rw [h1 (cert.B - k) (by omega), show k + (cert.B - k) = cert.B by omega]
                  unfold liftedAngle
                  rw [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum]
                have hpart2 : (∑ t ∈ Finset.range j, R.g ⟨(k + ((cert.B - k) + t)) % cert.B, Nat.mod_lt _ hB⟩) =
                    liftedAngle R j := by
                  have h1 : ∀ d, d ≤ cert.B →
                      (∑ t ∈ Finset.range d, R.g ⟨(k + ((cert.B - k) + t)) % cert.B, Nat.mod_lt _ hB⟩) =
                        liftedAngle R d := by
                    intro d
                    induction d with
                    | zero => intro _; simp [liftedAngle]
                    | succ d ih =>
                      intro hd
                      rw [Finset.sum_range_succ, ih (by omega)]
                      have hmod : (k + ((cert.B - k) + d)) % cert.B = d := by
                        rw [show k + ((cert.B - k) + d) = d + cert.B by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      have hgf : R.g ⟨(k + ((cert.B - k) + d)) % cert.B, Nat.mod_lt _ hB⟩ = R.g ⟨d, by omega⟩ := by
                        congr 1; exact Fin.ext hmod
                      rw [hgf]
                      unfold liftedAngle
                      have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨d, by omega⟩
                      linarith
                  exact h1 j (by omega)
                rw [hpart1, hpart2]; ring
              have hle_bnd : (2 * Real.pi - (liftedAngle R k - liftedAngle R j)) / (2 * Real.pi) ≤
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                rw [← hpref_eq, hlift]
                exact (le_abs_self _).trans hend
              unfold scaledAngle
              rw [← mul_sub, Int.cast_sub]
              have hmul := mul_le_mul_of_nonneg_right hle_bnd h2piA.le
              have h1 : (2 * Real.pi - (liftedAngle R k - liftedAngle R j)) / (2 * Real.pi) *
                  (2 * Real.pi * (angleScale : ℝ)) =
                  2 * Real.pi * (angleScale : ℝ) + (angleScale : ℝ) * (liftedAngle R j - liftedAngle R k) := by
                field_simp [h2pi.ne']; ring
              have h2 : (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) * (2 * Real.pi * (angleScale : ℝ)) =
                  (bnd : ℝ) := by
                field_simp [h2piA.ne']
              have htl := tauLo_le
              linarith
            · simp [hsmall] at hbwd
      · simp [hm] at hrest
    · simp [hjk] at hrest

private theorem angularFormCredit_rows_ok {B : Nat} {dbm : Array (Array Int)}
    {rows : List ArcRow} {flows : List ArcFlow} {cred : ℚ}
    (hchk : angularFormCredit B dbm rows flows = some cred) :
    ∀ r ∈ rows, r.i < r.j ∧ r.j < B := by
  unfold angularFormCredit at hchk
  dsimp only at hchk
  split_ifs at hchk with hinf hbad
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hbad
  intro r hr
  simpa [Bool.and_eq_true] using List.all_eq_true.mp hbad.1 r hr

/-- Soundness of `angularFormCredit`: certifies `credit ≤ ∑_r (a_r cos(θ_j - θ_i) + b_r sin(θ_j - θ_i))`. -/
theorem angularFormCredit_sound {cert : HermitianCert} (R : HermitianRealization cert)
    {dbm : Array (Array Int)} {rows : List ArcRow} {flows : List ArcFlow} {cred : ℚ}
    (hdbm : ∀ i j : Fin cert.B,
      scaledAngle R j.val - scaledAngle R i.val ≤ (matrixGet (10 * angleScale) dbm i j : ℝ))
    (hchk : angularFormCredit cert.B dbm rows flows = some cred) :
    (cred : ℝ) ≤
      (rows.map fun r =>
        (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
        (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)).sum := by
  unfold angularFormCredit at hchk
  dsimp only at hchk
  split_ifs at hchk with hinf hbad
  simp only [Option.some.injEq] at hchk
  subst hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hbad
  have hokRows : ∀ r ∈ rows, r.i < r.j ∧ r.j < cert.B := by
    intro r hr
    have h := List.all_eq_true.mp hbad.1 r hr
    simpa [Bool.and_eq_true] using h
  have hokFlows : ∀ fl ∈ flows, fl.i < cert.B ∧ fl.j < cert.B ∧ 0 ≤ fl.weight := by
    intro fl hfl
    have h := List.all_eq_true.mp hbad.2 fl hfl
    simpa [Bool.and_eq_true, and_assoc] using h
  have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
  -- Helper: foldl sum identity for rowCred
  have hrowFold : ∀ (rs : List ArcRow) (acc : ℚ),
      (∀ r ∈ rs, r.i < r.j ∧ r.j < cert.B) →
      ((rs.foldl (fun a r =>
        if hi : r.i < cert.B then
          if hj : r.j < cert.B then
            a + lowerArcTermQ r.a r.b r.m (-matrixGet (10 * angleScale) dbm ⟨r.j, hj⟩ ⟨r.i, hi⟩)
              (matrixGet (10 * angleScale) dbm ⟨r.i, hi⟩ ⟨r.j, hj⟩)
          else a
        else a) acc : ℚ) : ℝ) ≤
      (acc : ℝ) + (rs.map fun r =>
        (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
        (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i) -
        (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum := by
    intro rs
    induction rs with
    | nil => intro acc _; simp
    | cons r rest ih =>
      intro acc hrs
      have hr := hrs r (by simp)
      have hrest : ∀ x ∈ rest, x.i < x.j ∧ x.j < cert.B := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      have hi : r.i < cert.B := hr.1.trans hr.2
      have hj : r.j < cert.B := hr.2
      simp only [List.foldl_cons, hi, hj, ↓reduceDIte, List.map_cons, List.sum_cons]
      have hhi := hdbm ⟨r.i, hi⟩ ⟨r.j, hj⟩
      have hlo := hdbm ⟨r.j, hj⟩ ⟨r.i, hi⟩
      unfold scaledAngle at hhi hlo
      have hlo' : ((-matrixGet (10 * angleScale) dbm ⟨r.j, hj⟩ ⟨r.i, hi⟩ : Int) : ℝ) ≤
          (liftedAngle R r.j - liftedAngle R r.i) * (angleScale : ℝ) := by
        push_cast; linarith
      have hhi' : (liftedAngle R r.j - liftedAngle R r.i) * (angleScale : ℝ) ≤
          (matrixGet (10 * angleScale) dbm ⟨r.i, hi⟩ ⟨r.j, hj⟩ : ℝ) := by linarith
      have hterm := lowerArcTermQ_sound (a := r.a) (b := r.b) (m := r.m) hlo' hhi'
      have hnext := ih (acc + lowerArcTermQ r.a r.b r.m
        (-matrixGet (10 * angleScale) dbm ⟨r.j, hj⟩ ⟨r.i, hi⟩)
        (matrixGet (10 * angleScale) dbm ⟨r.i, hi⟩ ⟨r.j, hj⟩)) hrest
      push_cast at hnext
      linarith
  -- Helper: foldl sum identity for flowCred
  have hflowFold : ∀ (fls : List ArcFlow) (acc : ℚ),
      (∀ fl ∈ fls, fl.i < cert.B ∧ fl.j < cert.B ∧ 0 ≤ fl.weight) →
      ((fls.foldl (fun a fl =>
        if hi : fl.i < cert.B then
          if hj : fl.j < cert.B then
            a - ((fl.weight * matrixGet (10 * angleScale) dbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩ : Int) : ℚ) /
              (angleScale : ℚ)
          else a
        else a) acc : ℚ) : ℝ) ≤
      (acc : ℝ) + (fls.map fun fl =>
        -(fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
    intro fls
    induction fls with
    | nil => intro acc _; simp
    | cons fl rest ih =>
      intro acc hfls
      have hfl := hfls fl (by simp)
      have hrest : ∀ x ∈ rest, x.i < cert.B ∧ x.j < cert.B ∧ 0 ≤ x.weight :=
        fun x hx => hfls x (List.mem_cons_of_mem _ hx)
      have hi : fl.i < cert.B := hfl.1
      have hj : fl.j < cert.B := hfl.2.1
      have hw : (0 : ℝ) ≤ (fl.weight : ℝ) := by exact_mod_cast hfl.2.2
      simp only [List.foldl_cons, hi, hj, ↓reduceDIte, List.map_cons, List.sum_cons]
      have hbd := hdbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩
      unfold scaledAngle at hbd
      have hdiv : liftedAngle R fl.j - liftedAngle R fl.i ≤
          (matrixGet (10 * angleScale) dbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩ : ℝ) / (angleScale : ℝ) := by
        rw [le_div_iff₀ haScale]; linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hw
      have hnext := ih (acc - ((fl.weight * matrixGet (10 * angleScale) dbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩ : Int) : ℚ) /
        (angleScale : ℚ)) hrest
      push_cast at hnext ⊢
      have hfrac : (fl.weight : ℝ) * (matrixGet (10 * angleScale) dbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩ : ℝ) /
          (angleScale : ℝ) =
          (fl.weight : ℝ) * ((matrixGet (10 * angleScale) dbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩ : ℝ) / (angleScale : ℝ)) := by
        ring
      linarith
  -- Gradient accounting: sum_{k=0}^{B-1} grad_k * θ_k = sum_r m*(θ_j - θ_i) + sum_fl w*(θ_j - θ_i)
  let gradAt (k : Nat) : Int :=
    rows.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) 0 +
    flows.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) 0
  have hrowGrad : ∀ (rs : List ArcRow) (k : Nat) (acc : Int),
      rs.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) acc =
        acc + (rs.map fun r => (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)).sum := by
    intro rs k
    induction rs with
    | nil => intro acc; simp
    | cons r rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; ring
  have hflowGrad : ∀ (fls : List ArcFlow) (k : Nat) (acc : Int),
      fls.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) acc =
        acc + (fls.map fun fl => (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)).sum := by
    intro fls k
    induction fls with
    | nil => intro acc; simp
    | cons fl rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; ring
  have hgrad_id : (∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k) =
      (rows.map fun r => (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum +
      (flows.map fun fl => (fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
    have hrowSum : ∀ (rs : List ArcRow), (∀ r ∈ rs, r.i < cert.B ∧ r.j < cert.B) →
        (∑ k ∈ Finset.range cert.B,
          (((rs.map fun r => (if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int))).sum : Int) : ℝ) *
            liftedAngle R k) =
        (rs.map fun r => (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum := by
      intro rs
      induction rs with
      | nil => intro _; simp
      | cons r rest ih =>
        intro hrs
        have hr := hrs r (by simp)
        have hstep : (∑ k ∈ Finset.range cert.B,
            ((((r :: rest).map fun x => (if x.j == k then x.m else (0 : Int)) - (if x.i == k then x.m else (0 : Int))).sum : Int) : ℝ) *
              liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B,
              ((((if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int)) : Int) : ℝ) * liftedAngle R k)) +
            (∑ k ∈ Finset.range cert.B,
              (((rest.map fun x => (if x.j == k then x.m else (0 : Int)) - (if x.i == k then x.m else (0 : Int))).sum : Int) : ℝ) *
                liftedAngle R k) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
        rw [hstep, ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
        congr 1
        have h1 : (∑ k ∈ Finset.range cert.B,
            (((if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int)) : Int) : ℝ) * liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B, if r.j = k then (r.m : ℝ) * liftedAngle R k else 0) -
            (∑ k ∈ Finset.range cert.B, if r.i = k then (r.m : ℝ) * liftedAngle R k else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          by_cases hj : r.j = k <;> by_cases hi : r.i = k <;> simp [hj, hi]
        rw [h1, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr hr.1, Finset.mem_range.mpr hr.2]
        ring
    have hflowSum : ∀ (fls : List ArcFlow), (∀ fl ∈ fls, fl.i < cert.B ∧ fl.j < cert.B) →
        (∑ k ∈ Finset.range cert.B,
          (((fls.map fun fl => (if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int))).sum : Int) : ℝ) *
            liftedAngle R k) =
        (fls.map fun fl => (fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
      intro fls
      induction fls with
      | nil => intro _; simp
      | cons fl rest ih =>
        intro hfls
        have hfl := hfls fl (by simp)
        have hstep : (∑ k ∈ Finset.range cert.B,
            ((((fl :: rest).map fun x => (if x.j == k then x.weight else (0 : Int)) - (if x.i == k then x.weight else (0 : Int))).sum : Int) : ℝ) *
              liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B,
              ((((if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int)) : Int) : ℝ) * liftedAngle R k)) +
            (∑ k ∈ Finset.range cert.B,
              (((rest.map fun x => (if x.j == k then x.weight else (0 : Int)) - (if x.i == k then x.weight else (0 : Int))).sum : Int) : ℝ) *
                liftedAngle R k) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
        rw [hstep, ih (fun x hx => hfls x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
        congr 1
        have h1 : (∑ k ∈ Finset.range cert.B,
            (((if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int)) : Int) : ℝ) * liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B, if fl.j = k then (fl.weight : ℝ) * liftedAngle R k else 0) -
            (∑ k ∈ Finset.range cert.B, if fl.i = k then (fl.weight : ℝ) * liftedAngle R k else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          by_cases hj : fl.j = k <;> by_cases hi : fl.i = k <;> simp [hj, hi]
        rw [h1, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr hfl.1, Finset.mem_range.mpr hfl.2]
        ring
    have hsplit : (∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k) =
        (∑ k ∈ Finset.range cert.B,
          (((rows.map fun r => (if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int))).sum : Int) : ℝ) * liftedAngle R k) +
        (∑ k ∈ Finset.range cert.B,
          (((flows.map fun fl => (if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int))).sum : Int) : ℝ) * liftedAngle R k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      dsimp [gradAt]
      rw [hrowGrad rows k 0, hflowGrad flows k 0, zero_add, zero_add]
      push_cast; ring
    rw [hsplit, hrowSum rows (fun r hr => ⟨(hokRows r hr).1.trans (hokRows r hr).2, (hokRows r hr).2⟩),
      hflowSum flows (fun fl hfl => ⟨(hokFlows fl hfl).1, (hokFlows fl hfl).2.1⟩)]
  have hgradFold : ∀ (ks : List Nat) (acc : Int),
      ks.foldl (fun a k => if k == 0 then a else a + min 0 (gradAt k)) acc =
        acc + (ks.map fun k => if k == 0 then 0 else min 0 (gradAt k)).sum := by
    intro ks
    induction ks with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs <;> rw [ih] <;> ring
  have hgrad_le : ((tauHi * ((List.range cert.B).foldl (fun acc k =>
      if k == 0 then acc else acc + min 0 (gradAt k)) 0) : Int) : ℝ) / (angleScale : ℝ) ≤
      ∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k := by
    rw [hgradFold, zero_add]
    have hsum_eq : (((List.range cert.B).map fun k => if k == 0 then 0 else min 0 (gradAt k)).sum : ℝ) =
        ∑ k ∈ Finset.range cert.B, (if k = 0 then (0 : ℝ) else ((min 0 (gradAt k) : Int) : ℝ)) := by
      have hl : ∀ m : Nat, (((List.range m).map fun k => if k == 0 then 0 else min 0 (gradAt k)).sum : ℝ) =
          ∑ k ∈ Finset.range m, (if k = 0 then (0 : ℝ) else ((min 0 (gradAt k) : Int) : ℝ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Finset.sum_range_succ, Int.cast_add, ih]
          congr 1
          by_cases hm0 : m = 0 <;> simp [hm0]
      exact hl cert.B
    rw [Int.cast_mul, hsum_eq, mul_div_right_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      simp [liftedAngle]
    · simp only [hk0, ↓reduceIte]
      have hth := le_tauHi
      have hbd := liftedAngle_bounds R k
      by_cases hg0 : 0 ≤ gradAt k
      · have hg0R : (0 : ℝ) ≤ (gradAt k : ℝ) := by exact_mod_cast hg0
        rw [Int.cast_min, Int.cast_zero, min_eq_left hg0R, mul_zero]
        exact mul_nonneg hg0R hbd.1
      · have hgneg : gradAt k ≤ 0 := by omega
        have hgnegR : (gradAt k : ℝ) ≤ 0 := by exact_mod_cast hgneg
        rw [Int.cast_min, Int.cast_zero, min_eq_right hgnegR]
        have hle_tau : liftedAngle R k ≤ (tauHi : ℝ) / (angleScale : ℝ) := by
          rw [le_div_iff₀ haScale]; nlinarith [hbd.2, hth, haScale]
        have hm := mul_le_mul_of_nonpos_left hle_tau hgnegR
        linarith [hm, mul_comm ((tauHi : ℝ) / (angleScale : ℝ)) (gradAt k : ℝ)]
  -- Combine rowCred + flowCred + gradSum
  have hr1 := hrowFold rows 0 hokRows
  have hf1 := hflowFold flows 0 hokFlows
  have hrowSplitAux : ∀ (rs : List ArcRow), (rs.map fun r =>
      (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
      (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i) -
      (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum =
      (rs.map fun r =>
        (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
        (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)).sum -
      (rs.map fun r => (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum := by
    intro rs; induction rs with
    | nil => simp
    | cons r rest ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hflowNegAux : ∀ (fls : List ArcFlow), (fls.map fun fl => -(fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum =
      -(fls.map fun fl => (fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
    intro fls; induction fls with
    | nil => simp
    | cons fl rest ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hrowSplit := hrowSplitAux rows
  have hflowNeg := hflowNegAux flows
  have hgrad_le' : ((((tauHi * (List.range cert.B).foldl (fun acc k =>
      if k == 0 then acc else acc + min 0 (gradAt k)) 0 : Int) : ℚ) / (angleScale : ℚ) : ℚ) : ℝ) ≤
      ∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using hgrad_le
  dsimp only [gradAt] at hgrad_le' hgrad_id
  push_cast at hr1 hf1 hgrad_le' hgrad_id ⊢
  linarith only [hgrad_id, hgrad_le', hrowSplit, hflowNeg, hr1, hf1]

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_sum_nonpos (l : List ℝ) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    linarith [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_range_map_sum (m : Nat) (f : Nat → ℝ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem array_toList_sum_eq (arr : Array Int) (m : Nat) (hsz : arr.size = m) :
    (arr.toList.sum : ℝ) = ((List.range m).map fun i => (arr.getD i 0 : ℝ)).sum := by
  have h1 : arr.toList = (List.range m).map (fun i => arr.getD i 0) := by
    apply List.ext_getElem (by simp [hsz])
    intro i h1 h2
    have hiS : i < arr.size := by simpa using h1
    simp [Array.getD, hiS]
  have hcast : ∀ l : List Nat, ((l.map fun i => arr.getD i 0).sum : ℝ) =
      (l.map fun i => (arr.getD i 0 : ℝ)).sum := fun l => by
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
  rw [h1, hcast]

private theorem hschur_eval_append {N : Nat} (z : Fin N → Point) (a b : Terms N) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (a ++ b) =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z a +
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z b := by
  induction a with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, ih, add_assoc]

private theorem hschur_eval_flatMap {N : Nat} {α : Type*} (z : Fin N → Point)
    (f : α → Terms N) (l : List α) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (l.flatMap f) =
      (l.map fun x => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (f x)).sum := by
  induction l with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih =>
    simp [List.flatMap_cons, hschur_eval_append, ih]

private theorem hschur_eval_filterMap {N : Nat} {α : Type*} (z : Fin N → Point)
    (f : α → Option (ℚ × Atom N)) (l : List α) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (l.filterMap f) =
      (l.map fun x => match f x with
        | none => 0
        | some (q, k) => (q : ℝ) * k.eval z).sum := by
  induction l with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih =>
    cases hf : f x with
    | none => simp [hf, ih]
    | some p =>
      rcases p with ⟨q, k⟩
      simp [hf, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, ih]

private theorem cycleAreaTerms_eval_range {N : Nat} (z : Fin N → Point) (q : ℚ)
    (m off : Nat) (hm : 2 ≤ m) (hN : off + m ≤ N) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z
        (cycleAreaTerms (N := N) q ((List.range m).map (off + ·))) =
      (q : ℝ) * ((1 / 2 : ℝ) * ∑ j : Fin m,
        cross (z ⟨off + j.val, by omega⟩)
          (z ⟨off + (j.val + 1) % m,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) off) hN⟩)) := by
  by_cases hq : q = 0
  · subst hq; simp [cycleAreaTerms, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  · have hqB : (q == 0) = false := beq_false_of_ne hq
    unfold cycleAreaTerms
    have hnot : ¬ m < 2 := by omega
    simp only [hqB, List.length_map, List.length_range, hnot, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    rw [hschur_eval_filterMap]
    have hsum_eq : ((List.range m).map fun j =>
        match (match ((List.range m).map (off + ·))[j]?, ((List.range m).map (off + ·))[(j + 1) % m]? with
          | some u, some v =>
            match mkFin? N u, mkFin? N v with
            | some fu, some fv => some (q / 2, Atom.cross fu fv)
            | _, _ => none
          | _, _ => none) with
        | none => (0 : ℝ)
        | some (q', k) => (q' : ℝ) * k.eval z).sum =
        ((List.range m).map fun j =>
          if hj : j < m then
            (q : ℝ) * ((1 / 2 : ℝ) * cross (z ⟨off + j, by omega⟩)
              (z ⟨off + (j + 1) % m,
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) off) hN⟩))
          else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      have hjm : j < m := List.mem_range.mp hj
      have hmod : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      simp only [List.getElem?_map, List.getElem?_range hjm, List.getElem?_range hmod,
        Option.map_some, mkFin?, show off + j < N by omega,
        show off + (j + 1) % m < N by omega,
        ↓reduceDIte, hjm, Atom.eval, Rat.cast_div, Rat.cast_ofNat]
      ring
    trans ((List.range m).map fun j =>
        if hj : j < m then
          (q : ℝ) * ((1 / 2 : ℝ) * cross (z ⟨off + j, by omega⟩)
            (z ⟨off + (j + 1) % m,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) off) hN⟩))
        else 0).sum
    · exact hsum_eq
    · rw [list_range_map_sum, Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp [j.isLt]

private theorem sqDist_polar (a b : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = 2 * (1 - Real.cos (b - a)) := by
  unfold sqDist
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private theorem cycleAreaTerms_eval_tri {N : Nat} (z : Fin N → Point) (q : ℚ)
    {u v w : Nat} (hu : u < N) (hv : v < N) (hw : w < N) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (cycleAreaTerms (N := N) q [u, v, w]) =
      (q : ℝ) * ((cross (z ⟨u, hu⟩) (z ⟨v, hv⟩) +
        cross (z ⟨v, hv⟩) (z ⟨w, hw⟩) +
        cross (z ⟨w, hw⟩) (z ⟨u, hu⟩)) / 2) := by
  by_cases hq : q = 0
  · subst hq; simp [cycleAreaTerms, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  · have hqB : (q == 0) = false := beq_false_of_ne hq
    unfold cycleAreaTerms
    simp only [hqB, List.length_cons, List.length_nil, Nat.reduceAdd,
      show ¬ (3 < 2) by decide, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [show List.range 3 = [0, 1, 2] by decide]
    simp only [List.filterMap_cons, List.filterMap_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, show (0 + 1) % 3 = 1 by decide, show (1 + 1) % 3 = 2 by decide,
      show (2 + 1) % 3 = 0 by decide, mkFin?, hu, hv, hw, ↓reduceDIte,
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, Rat.cast_div, Rat.cast_ofNat]
    ring

private theorem checkLeaf_area_chord_bound {cert : HermitianCert} (R : HermitianRealization cert)
    (hBpos : 0 < cert.B) (hB3 : 3 ≤ cert.B)
    {chordPrice targetLo : ℚ}
    (htarget : (targetLo : ℝ) ≤
      (1 / 2 : ℝ) * ∑ j : Fin cert.B, (Real.sin (R.g j) + (chordPrice : ℝ) * (1 - Real.cos (R.g j)))) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
        (cycleAreaTerms (N := cert.B + cert.n + cert.faces.size) (-1) (List.range cert.B)) +
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
        (leafChordTerms cert.B (cert.B + cert.n + cert.faces.size) chordPrice) ≤
      -(targetLo : ℝ) := by
  set N := cert.B + cert.n + cert.faces.size
  have hN_eq : N = cert.B + cert.n + cert.faces.size := rfl
  have hschur_eval_filterMap : ∀ {α : Type} (l : List α) (f : α → Option (ℚ × Atom N)),
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (l.filterMap f) =
      (l.map fun x => match f x with | none => 0 | some (q, a) => (q : ℝ) * a.eval R.z).sum := by
    intro α l f; induction l with
    | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases f x with
      | none => simpa using ih
      | some qa =>
        rcases qa with ⟨q, a⟩
        simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        rw [ih]
  have hrange_eq : List.range cert.B = (List.range cert.B).map (0 + ·) := by simp
  have hareaA : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
      (cycleAreaTerms (N := N) (-1) (List.range cert.B)) =
      -((1 / 2 : ℝ) * ∑ j : Fin cert.B, Real.sin (R.g j)) := by
    rw [hrange_eq, cycleAreaTerms_eval_range R.z (-1) cert.B 0 (by omega) (by omega)]
    push_cast
    have hcross : ∀ j : Fin cert.B,
        cross (R.z ⟨0 + j.val, by omega⟩)
          (R.z ⟨0 + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1) hBpos) 0) (by omega)⟩) =
        Real.sin (R.g j) := by
      intro j
      have h1 : R.z ⟨0 + j.val, by omega⟩ = R.z ⟨j.val, by omega⟩ := by
        congr 1; exact Fin.ext (Nat.zero_add j.val)
      rw [h1, R.anchor_polar j]
      by_cases hlast : j.val + 1 < cert.B
      · have h2 : R.z ⟨0 + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1) hBpos) 0) (by omega)⟩ =
            R.z ⟨j.val + 1, by omega⟩ := by congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hlast])
        rw [h2, R.anchor_polar ⟨j.val + 1, hlast⟩]
        have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
        have hsin : cross (Real.cos (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val),
            Real.sin (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val))
            (Real.cos (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j.val + 1)),
            Real.sin (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j.val + 1))) =
            Real.sin ((R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j.val + 1)) -
              (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val)) := by
          unfold cross; rw [Real.sin_sub]; ring
        rw [hsin, show (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j.val + 1)) -
            (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val) = R.g j by linarith]
      · have hj_eq : j.val + 1 = cert.B := by omega
        have h2 : R.z ⟨0 + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1) hBpos) 0) (by omega)⟩ =
            R.z ⟨0, by omega⟩ := by congr 1; exact Fin.ext (by simp [hj_eq])
        rw [h2, R.anchor_polar ⟨0, hBpos⟩]
        simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, add_zero]
        have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
        rw [hj_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hst
        have hsin : cross (Real.cos (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val),
            Real.sin (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val))
            (Real.cos R.phase, Real.sin R.phase) =
            Real.sin ((R.phase + 2 * Real.pi) -
              (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val)) := by
          unfold cross; rw [Real.sin_sub, Real.cos_add_two_pi, Real.sin_add_two_pi]; ring
        rw [hsin, show (R.phase + 2 * Real.pi) -
            (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val) = R.g j by linarith]
    simp_rw [hcross]; ring
  have hchord : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
      (leafChordTerms cert.B N chordPrice) =
      -((1 / 2 : ℝ) * ∑ j : Fin cert.B, (chordPrice : ℝ) * (1 - Real.cos (R.g j))) := by
    unfold leafChordTerms
    split_ifs with hcp0
    · have h0 : chordPrice = 0 := beq_iff_eq.mp hcp0
      rw [h0]; simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    · rw [hschur_eval_filterMap]
      have hterm : ∀ j : Fin cert.B,
          sqDist (R.z ⟨j.val, by omega⟩)
            (R.z ⟨(j.val + 1) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j.val + 1) hBpos) (by omega)⟩) =
          2 * (1 - Real.cos (R.g j)) := by
        intro j
        rw [R.anchor_polar j]
        by_cases hlast : j.val + 1 < cert.B
        · have h2 : R.z ⟨(j.val + 1) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j.val + 1) hBpos) (by omega)⟩ =
              R.z ⟨j.val + 1, by omega⟩ := by congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlast)
          rw [h2, R.anchor_polar ⟨j.val + 1, hlast⟩, sqDist_polar]
          have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
          rw [show (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g (j.val + 1)) -
              (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val) = R.g j by linarith]
        · have hj_eq : j.val + 1 = cert.B := by omega
          have h2 : R.z ⟨(j.val + 1) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j.val + 1) hBpos) (by omega)⟩ =
              R.z ⟨0, by omega⟩ := by congr 1; exact Fin.ext (by simp [hj_eq])
          rw [h2, R.anchor_polar ⟨0, hBpos⟩]
          simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, add_zero]
          have hper : (Real.cos R.phase, Real.sin R.phase) =
              (Real.cos (R.phase + 2 * Real.pi), Real.sin (R.phase + 2 * Real.pi)) := by
            rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
          rw [hper, sqDist_polar]
          have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
          rw [hj_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hst
          rw [show (R.phase + 2 * Real.pi) -
              (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g j.val) = R.g j by linarith]
      have hfin : -((1 / 2 : ℝ) * ∑ j : Fin cert.B, (chordPrice : ℝ) * (1 - Real.cos (R.g j))) =
          ∑ j ∈ Finset.range cert.B, (if hj : j < cert.B then
            -((1 / 2 : ℝ) * ((chordPrice : ℝ) * (1 - Real.cos (R.g ⟨j, hj⟩)))) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
      rw [hfin, ← list_range_map_sum]
      congr 1; apply List.map_congr_left; intro j hj
      have hjB : j < cert.B := List.mem_range.mp hj
      have hmod : (j + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
      simp only [mkFin?, show j < N by omega, show (j + 1) % cert.B < N by omega,
        ↓reduceDIte, hjB, Atom.eval, hterm ⟨j, hjB⟩, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
      ring
  dsimp only [N] at hareaA hchord
  rw [hareaA, hchord]
  rw [Finset.sum_add_distrib] at htarget
  linarith only [htarget]

private theorem checkLeaf_tangents_bound {cert : HermitianCert} (R : HermitianRealization cert)
    (hBpos : 0 < cert.B) (hBn : cert.B < cert.n)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hU1 : (cert.U : ℝ) < 1)
    {den : Nat} (hdQpos : (0 : ℝ) < (den : ℝ)) {tangents : List FootprintTangent}
    (hTangOk : ∀ x ∈ tangents,
      ((((((cert.B ≤ x.node ∧ x.node < cert.B + cert.n + cert.faces.size) ∧ x.owner < cert.B) ∧
        x.hops ≤ 3) ∧ 0 ≤ x.weight) ∧ 0 < x.t) ∧ (x.hops : ℚ) < x.R) ∧
      (0 ≤ x.cFloor ∧ x.cFloor ≤ (tangentParams cert.U x).2) ∧
      (computeHopDists (cert.B + cert.n + cert.faces.size) (cert.B + x.owner) x.hops
        (unitRods cert.n cert.B cert.faces)).getD x.node 99 ≤ x.hops) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
        (leafTangentTerms cert.B (cert.B + cert.n + cert.faces.size) (den : ℚ) tangents) ≤
      -((cert.U : ℝ) ^ 2 * ((tangents.foldl (fun acc tg =>
        let (a_h, _) := tangentParams cert.U tg
        acc + (tg.weight : ℚ) * a_h) 0 : ℚ) : ℝ)) / (den : ℝ) := by
  unfold leafTangentTerms
  let N := cert.B + cert.n + cert.faces.size
  have hschur_eval_append : ∀ t1 t2 : Terms N,
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (t1 ++ t2) =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z t1 +
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z t2 := by
    intro t1 t2; induction t1 with
    | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    | cons x xs ih =>
      simp only [List.cons_append, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
      rw [ih]; ring
  have hschur_eval_flatMap : ∀ {α : Type} (l : List α) (f : α → Terms N),
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (l.flatMap f) =
      (l.map fun x => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (f x)).sum := by
    intro α l f; induction l with
    | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, hschur_eval_append, ih]
  rw [hschur_eval_flatMap]
  have hfoldT : ∀ (tgs : List FootprintTangent) (acc : ℚ),
      tgs.foldl (fun a tg => let (a_h, _) := tangentParams cert.U tg; a + (tg.weight : ℚ) * a_h) acc =
      acc + (tgs.map fun tg => (tg.weight : ℚ) * (tangentParams cert.U tg).1).sum := by
    intro tgs; induction tgs with
    | nil => intro acc; simp
    | cons tg rest ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [hfoldT, zero_add]
  have hsumT : ∀ (tgs : List FootprintTangent),
      -((cert.U : ℝ) ^ 2 * (((tgs.map fun tg =>
        (tg.weight : ℚ) * (tangentParams cert.U tg).1).sum : ℚ) : ℝ)) / (den : ℝ) =
      (tgs.map fun tg =>
        ((tg.weight : ℝ) / (den : ℝ)) *
          (-((cert.U : ℝ) ^ 2 * ((tangentParams cert.U tg).1 : ℝ)))).sum := by
    intro tgs; induction tgs with
    | nil => simp
    | cons tg rest ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      rw [← ih]; ring
  rw [hsumT tangents]
  refine list_map_sum_le tangents _ _ fun tg htg => ?_
  have hokT := hTangOk tg htg
  rcases hokT with ⟨⟨⟨⟨⟨⟨⟨_, hnodeLt⟩, hownB⟩, _hhops3⟩, hwNN⟩, htPos⟩, hRh⟩, ⟨hc0, hcLe⟩, hdistOk⟩
  dsimp only
  split_ifs with hw0
  · have h0 : tg.weight = 0 := beq_iff_eq.mp hw0
    simp [h0, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  · rw [hschur_eval_append]
    set aPrev := (tg.owner + cert.B - 1) % cert.B
    have haPrevB : aPrev < cert.B := Nat.mod_lt _ hBpos
    have haPrevN : aPrev < cert.B + cert.n + cert.faces.size := by omega
    have hownN : tg.owner < cert.B + cert.n + cert.faces.size := by omega
    simp only [mkFin?, hnodeLt, haPrevN, hownN,
      ↓reduceDIte, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, add_zero]
    have hdist_r := computeHopDists_sound R.z R.r_pos.le
      (unitRods cert.n cert.B cert.faces) (unitRods_bound R hBpos hBn hfaces)
      ⟨cert.B + tg.owner, by omega⟩ tg.hops (by omega) ⟨tg.node, hnodeLt⟩ hdistOk
    have hXhop : length (vsub (R.z ⟨tg.node, hnodeLt⟩) (R.z ⟨cert.B + tg.owner, by omega⟩)) ≤
        (tg.hops : ℝ) * R.r :=
      hdist_r.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdistOk) R.r_pos.le)
    have hsqSwap : ∀ p q : Point, sqDist p q = sqDist q p := fun p q => by unfold sqDist; ring
    have hOcur : sqDist (R.z ⟨cert.B + tg.owner, by omega⟩) (R.z ⟨tg.owner, hownN⟩) ≤ R.r ^ 2 := by
      rw [hsqSwap]
      exact R.anchor_rod_le ⟨tg.owner, hownB⟩ (by omega)
    have hOprev : sqDist (R.z ⟨cert.B + tg.owner, by omega⟩) (R.z ⟨aPrev, haPrevN⟩) ≤ R.r ^ 2 := by
      rw [hsqSwap]
      have hmod1 : (aPrev + 1) % cert.B = tg.owner := by
        dsimp [aPrev]
        have : (tg.owner + cert.B - 1) % cert.B + 1 =
            if tg.owner = 0 then cert.B else tg.owner := by
          by_cases h0 : tg.owner = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show cert.B - 1 < cert.B by omega)]; omega
          · have : tg.owner + cert.B - 1 = (tg.owner - 1) + cert.B := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp [h0]; omega
        rw [this]
        split_ifs with h0
        · rw [h0]; simp
        · exact Nat.mod_eq_of_lt hownB
      have heq := R.anchor_rod_eq ⟨aPrev, haPrevB⟩ (by dsimp; omega) (by dsimp; omega)
      have hnodeEq : R.z ⟨cert.B + (aPrev + 1) % cert.B, by omega⟩ =
          R.z ⟨cert.B + tg.owner, by omega⟩ := by congr 1; exact Fin.ext (by dsimp; omega)
      rw [hnodeEq] at heq
      exact heq ▸ R.anchor_rod_le ⟨aPrev, haPrevB⟩ (by dsimp; omega)
    have hcLeR : (tg.cFloor : ℝ) ≤
        (cert.U : ℝ) ^ 2 * (1 - (tg.hops : ℝ) / (tg.R : ℝ)) *
          ((1 / (cert.U : ℝ)) * ((tg.t : ℝ) + (1 / (cert.U : ℝ)) ^ 2 / (tg.t : ℝ) - 2 * (1 / (cert.U : ℝ)))) / 4 := by
      have h' := Rat.cast_le (K := ℝ).mpr hcLe
      unfold tangentParams at h'
      simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using h'
    have htg_sound := anchor_footprint_tangent_sound
      (t := (tg.t : ℝ)) (R := (tg.R : ℝ)) (cLo := (tg.cFloor : ℝ))
      R.r_pos.le R.r_le_U hUpos hU1
      (Rat.cast_pos.mpr htPos) (by simpa only [Rat.cast_natCast] using Rat.cast_lt (K := ℝ).mpr hRh)
      (anchor_sqNorm R ⟨aPrev, haPrevB⟩) (anchor_sqNorm R ⟨tg.owner, hownB⟩)
      hOprev hOcur hXhop (Rat.cast_nonneg.mpr hc0) hcLeR
    have hwR : (0 : ℝ) ≤ (tg.weight : ℝ) / (den : ℝ) :=
      div_nonneg (by exact_mod_cast hwNN) hdQpos.le
    have hmul := mul_le_mul_of_nonneg_left htg_sound hwR
    unfold tangentParams; push_cast at hmul ⊢
    linarith only [hmul]

/-- Soundness of one verified leaf: `checkLeaf = true` contradicts `HermitianRealization`. -/
theorem checkLeaf_sound {cert : HermitianCert} (R : HermitianRealization cert)
    (hB3 : 3 ≤ cert.B) (hBn : cert.B < cert.n) (hK3 : 3 ≤ cert.K) (hKn : cert.K < cert.n - cert.B)
    (hFcnt : cert.faces.size = 2 * cert.n - cert.B - 2)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hUhalf : (cert.U : ℝ) < 1 / 2)
    (hcapSin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.capTurn : ℝ)))
    (hcapTurn : 0 < (cert.capTurn : ℝ) ∧ (cert.capTurn : ℝ) < 1 / 2)
    {dbm : Array (Array Int)} {leaf : HermitianLeaf}
    (hdbm : ∀ i j : Fin cert.B,
      scaledAngle R j.val - scaledAngle R i.val ≤ (matrixGet (10 * angleScale) dbm i j : ℝ))
    (hchk : checkLeaf cert.n cert.B cert.K cert.U cert.capTurn cert.faces
        (unitRods cert.n cert.B cert.faces) dbm leaf = true) :
    False := by
  have hBpos : 0 < cert.B := by omega
  have hU1 : (cert.U : ℝ) < 1 := by linarith
  -- Gap bound g_j ≤ 2π * capTurn from sin(π * capTurn) > U ≥ r
  have hgapCapTurn : ∀ j : Fin cert.B, 0 ≤ R.g j ∧ R.g j ≤ 2 * Real.pi * (cert.capTurn : ℝ) := by
    intro j
    refine ⟨R.gap_nonneg j, ?_⟩
    have h1 := R.gap_le_arcsin j
    have h2 : Real.arcsin R.r ≤ Real.arcsin (Real.sin (Real.pi * (cert.capTurn : ℝ))) :=
      Real.arcsin_le_arcsin (R.r_le_U.trans hcapSin.le)
    rw [Real.arcsin_sin (by nlinarith [Real.pi_pos, hcapTurn.1])
      (by nlinarith [Real.pi_pos, hcapTurn.2])] at h2
    linarith
  unfold checkLeaf at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hok : checkLeafGuard cert.n cert.B cert.U cert.faces
      (unitRods cert.n cert.B cert.faces) leaf = true := by
    simpa [Bool.not_eq_true'] using hbad
  unfold checkLeafGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨⟨⟨hsz, hAncOk⟩, hFaceOk⟩, hDelOk⟩, hAvorOk⟩, hTangOk⟩
  rcases hsz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdenPos, hsArcPos⟩, hcpNN⟩, _⟩, _⟩, hDiagSz⟩, hmuO⟩, hnuS⟩, hOriOk⟩, hCapWOk⟩, hCapCOk⟩
  cases hTgt : targetLowerQ cert.B cert.capTurn leaf.chordPrice with
  | none => simp [hTgt] at hchk
  | some targetLo =>
    cases hArc : angularFormCredit cert.B dbm leaf.arcRows leaf.arcFlows with
    | none => simp [hTgt, hArc] at hchk
    | some arcCred =>
      simp only [hTgt, hArc, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hr2NN, hmargin⟩, hschur⟩
      have heval_nn : 0 ≤ DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (buildLeafTerms cert.n cert.B cert.K cert.faces leaf) :=
        DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ hschur R.z
      have hdQpos : (0 : ℝ) < (leaf.den : ℝ) := Nat.cast_pos.mpr hdenPos
      have hsQpos : (0 : ℝ) < (leaf.arcScale : ℝ) := Nat.cast_pos.mpr hsArcPos
      have htarget := targetLowerQ_sound hTgt R.g hgapCapTurn R.gap_sum
      have harc := angularFormCredit_sound R hdbm hArc
      -- Now upper-bound each of the 14 additive blocks of `buildLeafTerms`.
      set N := cert.B + cert.n + cert.faces.size
      have hN_eq : N = cert.B + cert.n + cert.faces.size := rfl
      set dQ : ℚ := (leaf.den : ℚ)
      set sQ : ℚ := (leaf.arcScale : ℚ)
      -- Helper for foldl sum of Ints
      have hfoldInt : ∀ (l : List Nat) (f : Nat → Int) (acc : Int),
          l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
        intro l f
        induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      -- 1. Anchor rods bound
      have h1 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.B).flatMap fun j =>
            let w0 : ℚ := (leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ
            let w1 : ℚ := (leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ
            (match mkFin? N j, mkFin? N (cert.B + j) with
              | some a, some b => if w0 == 0 then [] else [(w0, .rod a b)] | _, _ => []) ++
            (match mkFin? N j, mkFin? N (cert.B + (j + 1) % cert.B) with
              | some a, some b => if w1 == 0 then [] else [(w1, .rod a b)] | _, _ => [])) ≤
          (((List.range cert.B).foldl (fun acc j =>
            acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) /
            (leaf.den : ℝ) * R.r ^ 2 := by
        rw [hschur_eval_flatMap]
        have hfold_eq : (List.range cert.B).foldl (fun acc j =>
            acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 =
            ((List.range cert.B).map fun j => leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.B) (fun j => leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0
        rw [hfold_eq]
        have hsum_cast : ((((List.range cert.B).map fun j =>
            leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
            ((List.range cert.B).map fun j =>
              ((leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ) +
               (leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun j => leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
              (l.map fun j => ((leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ) +
                (leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hsum_cast]
        refine list_map_sum_le (List.range cert.B) _ _ fun j hj => ?_
        have hjB : j < cert.B := List.mem_range.mp hj
        have hmod : (j + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
        have hBj : cert.B + j < N := by omega
        have hBmod : cert.B + (j + 1) % cert.B < N := by omega
        rw [hschur_eval_append]
        simp only [mkFin?, show j < N by omega, hBj, hBmod, ↓reduceDIte]
        have hev0 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ == 0) = true then []
             else [((leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ,
               Atom.rod ⟨j, by omega⟩ ⟨cert.B + j, hBj⟩)]) =
            ((leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + j, hBj⟩) := by
          split_ifs with h0
          · have hq0 : ((leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ : ℝ) = 0 := by
              exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dQ] at hq0; rw [hq0, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dQ]
        have hev1 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ == 0) = true then []
             else [((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ,
               Atom.rod ⟨j, by omega⟩ ⟨cert.B + (j + 1) % cert.B, hBmod⟩)]) =
            ((leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + (j + 1) % cert.B, hBmod⟩) := by
          split_ifs with h0
          · have hq0 : ((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ : ℝ) = 0 := by
              exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dQ] at hq0; rw [hq0, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dQ]
        rw [hev0, hev1]
        have hsumNN : 0 ≤ (leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ) +
            (leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ) := by
          rw [← add_div]
          exact div_nonneg (by exact_mod_cast hAncOk j hjB) hdQpos.le
        exact anchor_equal_rod_le (R.anchor_rod_eq ⟨j, hjB⟩ hBj hBmod)
          (R.anchor_rod_le ⟨j, hjB⟩ hBj) hsumNN
      -- 2. Face rods bound
      have h2 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.faces.size).flatMap fun fi =>
            let (u, v, w) := cert.faces.getD fi (0, 0, 0)
            let w0 : ℚ := (leaf.faceRodW.getD (3 * fi) 0 : ℚ) / dQ
            let w1 : ℚ := (leaf.faceRodW.getD (3 * fi + 1) 0 : ℚ) / dQ
            let w2 : ℚ := (leaf.faceRodW.getD (3 * fi + 2) 0 : ℚ) / dQ
            let wf := cert.B + cert.n + fi
            let mkR (wt : ℚ) (c : Nat) : Terms N :=
              match mkFin? N wf, mkFin? N (cert.B + c) with
              | some a, some b => if wt == 0 then [] else [(wt, .rod a b)]
              | _, _ => []
            mkR w0 u ++ mkR w1 v ++ mkR w2 w) ≤
          (((List.range cert.faces.size).foldl (fun acc fi =>
            acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) /
            (leaf.den : ℝ) * R.r ^ 2 := by
        rw [hschur_eval_flatMap]
        have hfold_eq : (List.range cert.faces.size).foldl (fun acc fi =>
            acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0) 0 =
            ((List.range cert.faces.size).map fun fi =>
              leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
                leaf.faceRodW.getD (3 * fi + 2) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.faces.size) (fun fi =>
              leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
                leaf.faceRodW.getD (3 * fi + 2) 0) 0
        rw [hfold_eq]
        have hsum_cast : ((((List.range cert.faces.size).map fun fi =>
            leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
            ((List.range cert.faces.size).map fun fi =>
              ((leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
               (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
               (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun fi => leaf.faceRodW.getD (3 * fi) 0 +
              leaf.faceRodW.getD (3 * fi + 1) 0 + leaf.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
              (l.map fun fi => ((leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
                (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
                (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hsum_cast]
        refine list_map_sum_le (List.range cert.faces.size) _ _ fun fi hfi => ?_
        have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
        have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
        have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
        rw [hfget]
        dsimp only
        rcases htri : cert.faces[fi] with ⟨u, v, w⟩
        rw [htri] at hvb
        dsimp only at hvb
        rw [hschur_eval_append, hschur_eval_append]
        have hevR : ∀ (wt : Int) (c : Nat) (hc : cert.B + c < N),
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
              (match mkFin? N (cert.B + cert.n + fi), mkFin? N (cert.B + c) with
               | some a, some b => if ((wt : ℚ) / dQ == 0) = true then [] else [((wt : ℚ) / dQ, Atom.rod a b)]
               | _, _ => []) =
            ((wt : ℝ) / (leaf.den : ℝ)) * sqDist (R.z ⟨cert.B + cert.n + fi, by omega⟩) (R.z ⟨cert.B + c, hc⟩) := by
          intro wt c hc
          simp only [mkFin?, show cert.B + cert.n + fi < N by omega, hc, ↓reduceDIte]
          split_ifs with h0
          · have hq0 : ((wt : ℚ) / dQ : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dQ] at hq0; rw [hq0, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dQ]
        rw [hevR _ u (by omega), hevR _ v (by omega), hevR _ w (by omega)]
        have hfeq := R.face_rod_eq ⟨fi, hfiF⟩
        have hfle := R.face_rod_le ⟨fi, hfiF⟩
        simp only [Fin.getElem_fin, htri] at hfeq hfle
        have hsumNN : 0 ≤ (leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
            (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
            (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ) := by
          have : (leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
              (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
              (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ) =
              ((leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
                leaf.faceRodW.getD (3 * fi + 2) 0 : Int) : ℝ) / (leaf.den : ℝ) := by
            push_cast; ring
          rw [this]
          exact div_nonneg (by exact_mod_cast hFaceOk fi hfiF) hdQpos.le
        exact face_equal_rod_le (hfeq (by omega) (by omega) (by omega)).1
          (hfeq (by omega) (by omega) (by omega)).2 (hfle (by omega)) hsumNN
      -- 3. Anchor diagonals exact equality
      have h3 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.B).filterMap fun j =>
            let wd : ℚ := (leaf.ancDiag.getD j 0 : ℚ) / dQ
            if wd == 0 then none
            else match mkFin? N j with | some a => some (wd, .norm a) | none => none) =
          (leaf.ancDiag.toList.sum : ℝ) / (leaf.den : ℝ) := by
        rw [hschur_eval_filterMap, array_toList_sum_eq leaf.ancDiag cert.B hDiagSz]
        have hdiv_list : ∀ (l : List Nat),
            ((l.map fun j => (leaf.ancDiag.getD j 0 : ℝ)).sum) / (leaf.den : ℝ) =
            (l.map fun j => (leaf.ancDiag.getD j 0 : ℝ) / (leaf.den : ℝ)).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
        rw [hdiv_list]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hjB : j < cert.B := List.mem_range.mp hj
        dsimp only
        split_ifs with h0
        · have hq0 : ((leaf.ancDiag.getD j 0 : ℚ) / dQ : ℝ) = 0 := by
            exact_mod_cast beq_iff_eq.mp h0
          push_cast [dQ] at hq0; linarith
        · simp only [mkFin?, show j < N by omega, ↓reduceDIte, Atom.eval,
            anchor_sqNorm R ⟨j, hjB⟩, mul_one, dQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      -- 4. Area(a) + chordPrice/4 * L(a) lower bound -> -(areaA + chordT) ≥ targetLo
      have h4 := checkLeaf_area_chord_bound R hBpos hB3 htarget
      -- 5. Area(O) and Area(S) bounds
      have h5O : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (cycleAreaTerms (N := N) ((leaf.muO : ℚ) / dQ) ((List.range cert.B).map (cert.B + ·))) ≤
          ((leaf.muO : ℝ) / (leaf.den : ℝ)) * (((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 := by
        rw [cycleAreaTerms_eval_range R.z ((leaf.muO : ℚ) / dQ) cert.B cert.B (by omega) (by omega)]
        push_cast [dQ]
        have hmuNN : (0 : ℝ) ≤ (leaf.muO : ℝ) / (leaf.den : ℝ) :=
          div_nonneg (by exact_mod_cast hmuO) hdQpos.le
        have hAO : ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * A0 * R.r ^ 2 ≤
            ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ) * R.r ^ 2 := by
          have ha0 := a0_le_a0HiQ
          have hnn : (0 : ℝ) ≤ ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * R.r ^ 2 := by positivity
          nlinarith only [ha0, hnn]
        have hm := mul_le_mul_of_nonneg_left ((R.area_O_le (by omega)).trans hAO) hmuNN
        linarith only [hm]
      have h5S : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (cycleAreaTerms (N := N) ((leaf.nuS : ℚ) / dQ) ((List.range cert.K).map (cert.B + cert.B + ·))) ≤
          ((leaf.nuS : ℝ) / (leaf.den : ℝ)) * (((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 := by
        rw [cycleAreaTerms_eval_range R.z ((leaf.nuS : ℚ) / dQ) cert.K (cert.B + cert.B) (by omega) (by omega)]
        push_cast [dQ]
        have hnuNN : (0 : ℝ) ≤ (leaf.nuS : ℝ) / (leaf.den : ℝ) :=
          div_nonneg (by exact_mod_cast hnuS) hdQpos.le
        have hAS : ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * A0 * R.r ^ 2 ≤
            ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ) * R.r ^ 2 := by
          have ha0 := a0_le_a0HiQ
          have hnn : (0 : ℝ) ≤ ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * R.r ^ 2 := by positivity
          nlinarith only [ha0, hnn]
        have hm := mul_le_mul_of_nonneg_left ((R.area_S_le (by omega)).trans hAS) hnuNN
        linarith only [hm]
      -- 6. Face orientation terms ≤ 0
      have h6 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (if leaf.orientW.isEmpty then []
           else (List.range cert.faces.size).flatMap fun fi =>
             cycleAreaTerms (N := N) (-((leaf.orientW.getD fi 0 : ℚ) / (leaf.den : ℚ)))
               [cert.B + (cert.faces.getD fi (0, 0, 0)).1,
                cert.B + (cert.faces.getD fi (0, 0, 0)).2.1,
                cert.B + (cert.faces.getD fi (0, 0, 0)).2.2]) ≤ 0 := by
        split_ifs with hemp
        · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · rw [hschur_eval_flatMap]
          have hokO : leaf.orientW.size = cert.faces.size ∧
              ∀ (i : Nat) (_hi : i < leaf.orientW.size), 0 ≤ leaf.orientW[i] := by
            rcases Bool.or_eq_true_iff.mp hOriOk with h | h
            · exact absurd h hemp
            · simpa [Bool.and_eq_true, List.all_eq_true] using h
          have hle0 : ∀ x ∈ ((List.range cert.faces.size).map fun fi =>
              DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
                (cycleAreaTerms (N := N) (-((leaf.orientW.getD fi 0 : ℚ) / (leaf.den : ℚ)))
                  [cert.B + (cert.faces.getD fi (0, 0, 0)).1,
                   cert.B + (cert.faces.getD fi (0, 0, 0)).2.1,
                   cert.B + (cert.faces.getD fi (0, 0, 0)).2.2])), x ≤ 0 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨fi, hfi, rfl⟩
            have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
            have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
            have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
            rw [hfget]
            rcases htri : cert.faces[fi] with ⟨u, v, w⟩
            rw [htri] at hvb
            dsimp only at hvb ⊢
            rw [cycleAreaTerms_eval_tri R.z _ (by omega) (by omega) (by omega)]
            have hwoNN : 0 ≤ leaf.orientW.getD fi 0 := by
              have hfiO : fi < leaf.orientW.size := hokO.1.symm ▸ hfiF
              have hget : leaf.orientW.getD fi 0 = leaf.orientW[fi] := by simp [Array.getD, hfiO]
              rw [hget]; exact hokO.2 fi hfiO
            have hor := R.face_orient_nonneg ⟨fi, hfiF⟩
            simp only [Fin.getElem_fin, htri] at hor
            have hor0 := hor (by omega) (by omega) (by omega)
            push_cast
            have hwR : (0 : ℝ) ≤ (leaf.orientW.getD fi 0 : ℝ) / (leaf.den : ℝ) :=
              div_nonneg (by exact_mod_cast hwoNN) hdQpos.le
            have hneg : -((leaf.orientW.getD fi 0 : ℝ) / (leaf.den : ℝ)) ≤ 0 := neg_nonpos.mpr hwR
            nlinarith only [hneg, hor0]
          exact list_sum_nonpos _ hle0
      -- 7. Ordered-anchor phase terms ≤ -arcCred / sQ
      have h7 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leaf.arcRows.flatMap fun r =>
            let aq : ℚ := (r.a : ℚ) / sQ
            let bq : ℚ := (r.b : ℚ) / sQ
            match mkFin? N r.i, mkFin? N r.j with
            | some fi, some fj =>
              [(-(aq / 2), .norm fi), (-(aq / 2), .norm fj), (aq / 2, .rod fi fj), (-bq, .cross fi fj)]
            | _, _ => []) ≤ -(arcCred : ℝ) / (leaf.arcScale : ℝ) := by
        have hokRows : ∀ r ∈ leaf.arcRows, r.i < r.j ∧ r.j < cert.B :=
          angularFormCredit_rows_ok hArc
        rw [hschur_eval_flatMap]
        have heq_rows : ∀ (rs : List ArcRow), (∀ r ∈ rs, r.i < r.j ∧ r.j < cert.B) →
            (rs.map fun r => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
              (let aq : ℚ := (r.a : ℚ) / sQ
               let bq : ℚ := (r.b : ℚ) / sQ
               match mkFin? N r.i, mkFin? N r.j with
               | some fi, some fj =>
                 [(-(aq / 2), .norm fi), (-(aq / 2), .norm fj), (aq / 2, .rod fi fj), (-bq, .cross fi fj)]
               | _, _ => [])).sum =
            -((rs.map fun r =>
              (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
              (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)).sum) / (leaf.arcScale : ℝ) := by
          intro rs
          induction rs with
          | nil => intro _; simp
          | cons r rest ih =>
            intro hrs
            have hr := hrs r (by simp)
            have hi : r.i < cert.B := hr.1.trans hr.2
            have hj : r.j < cert.B := hr.2
            simp only [List.map_cons, List.sum_cons, ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
            simp only [mkFin?, show r.i < N by omega, show r.j < N by omega, ↓reduceDIte,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval]
            have hpi := R.anchor_polar ⟨r.i, hi⟩
            have hpj := R.anchor_polar ⟨r.j, hj⟩
            have hident :
                (-(((r.a : ℝ) / (leaf.arcScale : ℝ)) / 2)) * sqNorm (R.z ⟨r.i, by omega⟩) +
                (-(((r.a : ℝ) / (leaf.arcScale : ℝ)) / 2)) * sqNorm (R.z ⟨r.j, by omega⟩) +
                (((r.a : ℝ) / (leaf.arcScale : ℝ)) / 2) * sqDist (R.z ⟨r.i, by omega⟩) (R.z ⟨r.j, by omega⟩) +
                (-((r.b : ℝ) / (leaf.arcScale : ℝ))) * cross (R.z ⟨r.i, by omega⟩) (R.z ⟨r.j, by omega⟩) =
                -((r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
                  (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)) / (leaf.arcScale : ℝ) := by
              rw [hpi, hpj]
              unfold sqNorm sqDist cross liftedAngle
              have hcos := Real.cos_sub (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.j)
                (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.i)
              have hsin := Real.sin_sub (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.j)
                (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.i)
              have harg : (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.j) -
                  (R.phase + DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.i) =
                  DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.j -
                  DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum R.g r.i := by ring
              rw [harg] at hcos hsin
              rw [hcos, hsin]; ring
            push_cast [sQ]
            simp only [add_zero]
            rw [neg_add, add_div]
            linarith only [hident]
        rw [heq_rows leaf.arcRows hokRows]
        have hdiv := div_le_div_of_nonneg_right (neg_le_neg harc) hsQpos.le
        simpa [neg_div] using hdiv
      -- 8. Radial cap_W ≤ capWSum / dQ and cap_c ≤ capCSum / dQ * (1 - r²)
      have h8W : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (if leaf.capWW.isEmpty then []
           else (List.range cert.faces.size).filterMap fun fi =>
             let wv : ℚ := (leaf.capWW.getD fi 0 : ℚ) / dQ
             if wv == 0 then none
             else match mkFin? N (cert.B + cert.n + fi) with | some a => some (wv, .norm a) | none => none) ≤
          (leaf.capWW.toList.sum : ℝ) / (leaf.den : ℝ) := by
        split_ifs with hemp
        · have hnil : leaf.capWW.toList = [] := by
            have : leaf.capWW.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hemp
            exact List.eq_nil_of_length_eq_zero (by simpa using this)
          simp [hnil, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · rw [hschur_eval_filterMap]
          have hokW : leaf.capWW.size = cert.faces.size ∧
              ∀ (i : Nat) (_hi : i < leaf.capWW.size), 0 ≤ leaf.capWW[i] := by
            rcases Bool.or_eq_true_iff.mp hCapWOk with h | h
            · exact absurd h hemp
            · simpa [Bool.and_eq_true, List.all_eq_true] using h
          have hsumW : (leaf.capWW.toList.sum : ℝ) / (leaf.den : ℝ) =
              ((List.range cert.faces.size).map fun fi => (leaf.capWW.getD fi 0 : ℝ) / (leaf.den : ℝ)).sum := by
            rw [array_toList_sum_eq leaf.capWW cert.faces.size hokW.1]
            have hdiv : ∀ l : List Nat, ((l.map fun fi => (leaf.capWW.getD fi 0 : ℝ)).sum) / (leaf.den : ℝ) =
                (l.map fun fi => (leaf.capWW.getD fi 0 : ℝ) / (leaf.den : ℝ)).sum := fun l => by
              induction l with
              | nil => simp
              | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
            exact hdiv _
          rw [hsumW]
          refine list_map_sum_le (List.range cert.faces.size) _ _ fun fi hfi => ?_
          have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
          have hwNN : 0 ≤ leaf.capWW.getD fi 0 := by
            have hfiW : fi < leaf.capWW.size := hokW.1.symm ▸ hfiF
            have hget : leaf.capWW.getD fi 0 = leaf.capWW[fi] := by simp [Array.getD, hfiW]
            rw [hget]; exact hokW.2 fi hfiW
          dsimp only
          split_ifs with h0
          · exact div_nonneg (by exact_mod_cast hwNN) hdQpos.le
          · simp only [mkFin?, show cert.B + cert.n + fi < N by omega, ↓reduceDIte, Atom.eval,
              dQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            have hwR : (0 : ℝ) ≤ (leaf.capWW.getD fi 0 : ℝ) / (leaf.den : ℝ) :=
              div_nonneg (by exact_mod_cast hwNN) hdQpos.le
            have hle1 := R.witness_norm_le ⟨fi, hfiF⟩
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hwR
      have h8C : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leafCapCTerms cert.n cert.B N dQ leaf.capCW) ≤
          ((leaf.capCW.toList.sum : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2) := by
        unfold leafCapCTerms
        split_ifs with hemp
        · have hnil : leaf.capCW.toList = [] := by
            have : leaf.capCW.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hemp
            exact List.eq_nil_of_length_eq_zero (by simpa using this)
          simp [hnil, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · rw [hschur_eval_filterMap]
          have hokC : leaf.capCW.size = cert.n ∧
              ∀ (i : Nat) (_hi : i < leaf.capCW.size), 0 ≤ leaf.capCW[i] := by
            rcases Bool.or_eq_true_iff.mp hCapCOk with h | h
            · exact absurd h hemp
            · simpa [Bool.and_eq_true, List.all_eq_true] using h
          have hsumC : ((leaf.capCW.toList.sum : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2) =
              ((List.range cert.n).map fun vi =>
                ((leaf.capCW.getD vi 0 : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2)).sum := by
            rw [array_toList_sum_eq leaf.capCW cert.n hokC.1]
            have hdiv : ∀ l : List Nat, (((l.map fun vi => (leaf.capCW.getD vi 0 : ℝ)).sum) / (leaf.den : ℝ)) * (1 - R.r ^ 2) =
                (l.map fun vi => ((leaf.capCW.getD vi 0 : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2)).sum := fun l => by
              induction l with
              | nil => simp
              | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, add_mul, ih]
            exact hdiv _
          rw [hsumC]
          refine list_map_sum_le (List.range cert.n) _ _ fun vi hvi => ?_
          have hviN : vi < cert.n := List.mem_range.mp hvi
          have hwNN : 0 ≤ leaf.capCW.getD vi 0 := by
            have hviC : vi < leaf.capCW.size := hokC.1.symm ▸ hviN
            have hget : leaf.capCW.getD vi 0 = leaf.capCW[vi] := by simp [Array.getD, hviC]
            rw [hget]; exact hokC.2 vi hviC
          dsimp only
          split_ifs with h0
          · have h1r : 0 ≤ 1 - R.r ^ 2 := by nlinarith only [R.r_le_U, R.r_pos, hU1]
            exact mul_nonneg (div_nonneg (by exact_mod_cast hwNN) hdQpos.le) h1r
          · simp only [mkFin?, show cert.B + vi < N by omega, ↓reduceDIte, Atom.eval,
              dQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            have hwR : (0 : ℝ) ≤ (leaf.capCW.getD vi 0 : ℝ) / (leaf.den : ℝ) :=
              div_nonneg (by exact_mod_cast hwNN) hdQpos.le
            exact mul_le_mul_of_nonneg_left (R.center_radial_wall ⟨vi, hviN⟩) hwR
      -- 9. Anchor footprint tangents bound
      have h9 := checkLeaf_tangents_bound R hBpos hBn hfaces hUpos hU1 hdQpos hTangOk
      -- 10. Delaunay cuts ≤ 0
      have h10 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leafDelTerms cert.n cert.B N dQ cert.faces leaf.delCuts) ≤ 0 := by
        unfold leafDelTerms
        rw [hschur_eval_flatMap]
        apply list_sum_nonpos
        intro x hx
        rcases List.mem_map.mp hx with ⟨dc, hdc, rfl⟩
        have hokD := hDelOk dc hdc
        rcases hokD with ⟨⟨⟨hfiF, hcxN⟩, hwNN⟩, _⟩
        split_ifs with hw0
        · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
          rcases htri : cert.faces[dc.faceIdx] with ⟨u, v, w⟩
          rw [htri] at hvb
          dsimp only at hvb ⊢
          rw [show cert.faces.getInternal dc.faceIdx hfiF = (u, v, w) from htri]
          dsimp only
          rw [hschur_eval_append, hschur_eval_append, hschur_eval_append]
          simp only [mkFin?, show cert.B + cert.n + dc.faceIdx < N by omega,
            show cert.B + u < N by omega, show cert.B + v < N by omega,
            show cert.B + w < N by omega, show cert.B + dc.center < N by omega,
            ↓reduceDIte, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, add_zero]
          have hfeq := R.face_rod_eq ⟨dc.faceIdx, hfiF⟩
          have hfemp := R.face_empty_circle ⟨dc.faceIdx, hfiF⟩ ⟨dc.center, hcxN⟩
          simp only [Fin.getElem_fin, htri] at hfeq hfemp
          have hcut := del_cut_nonpos
            (w := (dc.weight : ℝ) / (leaf.den : ℝ))
            (div_nonneg (by exact_mod_cast hwNN) hdQpos.le)
            (hfeq (by omega) (by omega) (by omega)).1
            (hfeq (by omega) (by omega) (by omega)).2
            (hfemp (by omega) (by omega))
          push_cast [dQ]; linarith
      -- 11. Anchor Voronoi cuts ≤ 0
      have h11 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leafAvorTerms cert.B N dQ leaf.avorCuts) ≤ 0 := by
        unfold leafAvorTerms
        rw [hschur_eval_flatMap]
        apply list_sum_nonpos
        intro x hx
        rcases List.mem_map.mp hx with ⟨ac, hac, rfl⟩
        have hokA := hAvorOk ac hac
        rcases hokA with ⟨⟨⟨⟨haB, hcxN⟩, hwNN⟩, _⟩, _⟩
        split_ifs with hw0
        · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · have hmod : (ac.anchor + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
          rw [hschur_eval_append, hschur_eval_append]
          simp only [mkFin?, show ac.anchor < N by omega,
            show cert.B + ac.anchor < N by omega, show cert.B + (ac.anchor + 1) % cert.B < N by omega,
            show cert.B + ac.center < N by omega,
            ↓reduceDIte, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, add_zero]
          have hcut := avor_cut_nonpos
            (w := (ac.weight : ℝ) / (leaf.den : ℝ))
            (div_nonneg (by exact_mod_cast hwNN) hdQpos.le)
            (R.anchor_rod_eq ⟨ac.anchor, haB⟩ (by dsimp; omega) (by dsimp; omega))
            (R.anchor_voronoi ⟨ac.anchor, haB⟩ ⟨ac.center, hcxN⟩ (by dsimp; omega) (by dsimp; omega))
          push_cast [dQ]; linarith
      -- Combine all 14 blocks of `buildLeafTerms`.
      have htotal : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (buildLeafTerms cert.n cert.B cert.K cert.faces leaf) ≤
          (((List.range cert.B).foldl (fun acc j =>
            acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) / (leaf.den : ℝ) * R.r ^ 2 +
          (((List.range cert.faces.size).foldl (fun acc fi =>
            acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) / (leaf.den : ℝ) * R.r ^ 2 +
          (leaf.ancDiag.toList.sum : ℝ) / (leaf.den : ℝ) +
          (-(targetLo : ℝ)) +
          ((leaf.muO : ℝ) / (leaf.den : ℝ)) * (((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 +
          ((leaf.nuS : ℝ) / (leaf.den : ℝ)) * (((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 +
          (0 : ℝ) +
          (-(arcCred : ℝ) / (leaf.arcScale : ℝ)) +
          (leaf.capWW.toList.sum : ℝ) / (leaf.den : ℝ) +
          ((leaf.capCW.toList.sum : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2) +
          (-((cert.U : ℝ) ^ 2 * ((leaf.tangents.foldl (fun acc tg =>
            let (a_h, _) := tangentParams cert.U tg
            acc + (tg.weight : ℚ) * a_h) 0 : ℚ) : ℝ)) / (leaf.den : ℝ)) +
          (0 : ℝ) + (0 : ℝ) := by
        unfold buildLeafTerms
        simp only [hschur_eval_append]
        have hreord : ∀ a1 a2 a3 a4A a5O a5S a6 a4C a7 a8W a8C a9 a10 a11 : ℝ,
            a1 + a2 + a3 + a4A + a5O + a5S + a6 + a4C + a7 + a8W + a8C + a9 + a10 + a11 =
            a1 + a2 + a3 + (a4A + a4C) + a5O + a5S + a6 + a7 + a8W + a8C + a9 + a10 + a11 := by
          intros; ring
        rw [hreord]
        refine add_le_add ?_ h11
        refine add_le_add ?_ h10
        refine add_le_add ?_ h9
        refine add_le_add ?_ (h8C.trans (by linarith only))
        refine add_le_add ?_ h8W
        refine add_le_add ?_ h7
        refine add_le_add ?_ h6
        refine add_le_add ?_ h5S
        refine add_le_add ?_ h5O
        refine add_le_add ?_ h4
        refine add_le_add ?_ h3.le
        exact add_le_add h1 h2
      have hr2_le : R.r ^ 2 ≤ (cert.U : ℝ) ^ 2 := by
        rw [pow_two, pow_two]; exact mul_self_le_mul_self R.r_pos.le R.r_le_U
      have hr2CoeffR := Rat.cast_nonneg (K := ℝ).mpr hr2NN
      have hmarginR := Rat.cast_lt (K := ℝ).mpr hmargin
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
        Rat.cast_intCast, Rat.cast_natCast, Int.cast_add, dQ, sQ] at hr2CoeffR hmarginR
      have hr2_mono := mul_le_mul_of_nonneg_left hr2_le (div_nonneg hr2CoeffR hdQpos.le)
      have halg : ∀ (a b c d e f g h i j k l m cw u2 td : ℝ),
          a / d * e + b / d * e + c / d + (-f) + g / d * h * e + i / d * j * e + 0 + (-k / l) +
            m / d + cw / d * (1 - e) + (-(u2 * td) / d) + 0 + 0 =
          ((a + b + (g * h + i * j) - cw) / d) * e - ((a + b + (g * h + i * j) - cw) / d) * u2 +
          (((u2 * (a + b + (g * h + i * j) - cw - td) + (m + cw + c)) / d - k / l) - f) := by
        intros; ring
      have hcomb_eq := halg
        (((List.range cert.B).foldl (fun acc j =>
          acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ)
        (((List.range cert.faces.size).foldl (fun acc fi =>
          acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
            leaf.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ)
        (leaf.ancDiag.toList.sum : ℝ) (leaf.den : ℝ) (R.r ^ 2) (targetLo : ℝ)
        (leaf.muO : ℝ) (((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ))
        (leaf.nuS : ℝ) (((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ))
        (arcCred : ℝ) (leaf.arcScale : ℝ) (leaf.capWW.toList.sum : ℝ)
        (leaf.capCW.toList.sum : ℝ) ((cert.U : ℝ) ^ 2)
        ((leaf.tangents.foldl (fun acc tg =>
          let (a_h, _) := tangentParams cert.U tg
          acc + (tg.weight : ℚ) * a_h) 0 : ℚ) : ℝ)
      linarith only [heval_nn, htotal, hr2_mono, hmarginR, hcomb_eq]

/-- Binary DBM split-tree soundness induction. -/
theorem checkTree_sound {cert : HermitianCert} (R : HermitianRealization cert)
    (hB3 : 3 ≤ cert.B) (hBn : cert.B < cert.n) (hK3 : 3 ≤ cert.K) (hKn : cert.K < cert.n - cert.B)
    (hFcnt : cert.faces.size = 2 * cert.n - cert.B - 2)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hUhalf : (cert.U : ℝ) < 1 / 2)
    (hcapSin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.capTurn : ℝ)))
    (hcapTurn : 0 < (cert.capTurn : ℝ) ∧ (cert.capTurn : ℝ) < 1 / 2) :
    ∀ (tree : HermitianTree) (edges : List Edge),
      (∀ e ∈ edges, scaledAngle R e.target - scaledAngle R e.source ≤ (e.weight : ℝ)) →
      checkTree cert.n cert.B cert.K cert.U cert.capTurn cert.faces
        (unitRods cert.n cert.B cert.faces) edges tree = true → False
  | .empty, edges, hedges, hchk => by
      have hbox : ∀ i j : Fin cert.B, scaledAngle R j.val - scaledAngle R i.val ≤ ((10 * angleScale : Int) : ℝ) := by
        intro i j
        have hi := liftedAngle_bounds R i.val
        have hj := liftedAngle_bounds R j.val
        have hpi := Real.pi_lt_four
        have ha : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
        unfold scaledAngle; push_cast; nlinarith
      have hdbm := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := cert.B) (10 * angleScale) edges
        (scaledAngle R) hbox hedges
      unfold checkTree dbmInfeasible at hchk
      rcases List.any_eq_true.mp hchk with ⟨j, _, hjneg⟩
      have hneg : matrixGet (10 * angleScale) (closeDBM cert.B edges) j j < 0 := of_decide_eq_true hjneg
      have h0 := hdbm j j
      have hnegR : (matrixGet (10 * angleScale) (closeDBM cert.B edges) j j : ℝ) < 0 := by
        exact_mod_cast hneg
      unfold closeDBM at hnegR
      linarith
  | .leaf data, edges, hedges, hchk => by
      have hbox : ∀ i j : Fin cert.B, scaledAngle R j.val - scaledAngle R i.val ≤ ((10 * angleScale : Int) : ℝ) := by
        intro i j
        have hi := liftedAngle_bounds R i.val
        have hj := liftedAngle_bounds R j.val
        have hpi := Real.pi_lt_four
        have ha : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
        unfold scaledAngle; push_cast; nlinarith
      have hdbm := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := cert.B) (10 * angleScale) edges
        (scaledAngle R) hbox hedges
      unfold checkTree at hchk
      dsimp only at hchk
      split_ifs at hchk with hinf
      · rcases List.any_eq_true.mp hinf with ⟨j, _, hjneg⟩
        have hneg : (matrixGet (10 * angleScale) (closeDBM cert.B edges) j j : ℝ) < 0 := by
          exact_mod_cast of_decide_eq_true hjneg
        have h0 := hdbm j j
        unfold closeDBM at hneg
        linarith
      · exact checkLeaf_sound R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn hdbm hchk
  | .split a b cut left right, edges, hedges, hchk => by
      have hbox : ∀ i j : Fin cert.B, scaledAngle R j.val - scaledAngle R i.val ≤ ((10 * angleScale : Int) : ℝ) := by
        intro i j
        have hi := liftedAngle_bounds R i.val
        have hj := liftedAngle_bounds R j.val
        have hpi := Real.pi_lt_four
        have ha : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
        unfold scaledAngle; push_cast; nlinarith
      have hdbm := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := cert.B) (10 * angleScale) edges
        (scaledAngle R) hbox hedges
      unfold checkTree at hchk
      dsimp only at hchk
      split_ifs at hchk with hinf
      · rcases List.any_eq_true.mp hinf with ⟨j, _, hjneg⟩
        have hneg : (matrixGet (10 * angleScale) (closeDBM cert.B edges) j j : ℝ) < 0 := by
          exact_mod_cast of_decide_eq_true hjneg
        have h0 := hdbm j j
        unfold closeDBM at hneg
        linarith
      · simp only [Bool.and_eq_true] at hchk
        by_cases hcut : scaledAngle R b - scaledAngle R a ≤ (cut : ℝ)
        · refine checkTree_sound R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn
            left (⟨a, b, cut⟩ :: edges) ?_ hchk.1.2
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hcut
          · exact hedges e he'
        · refine checkTree_sound R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn
            right (⟨b, a, -cut⟩ :: edges) ?_ hchk.2
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · push_cast; linarith
          · exact hedges e he'

/-- **Main K5 Hermitian Obstruction Exclusion Theorem**:
every certificate verified by `checkHermitianCert` (unifying full-cut full-cut
and ordered-anchor-phase split-tree certificates via `HermitianSchur.check`
and `IntegerDifferenceClosure.run`) excludes every geometric realization. -/
theorem hermitian_obstruction_excluded (cert : HermitianCert)
    (hchk : checkHermitianCert cert = true) (R : HermitianRealization cert) :
    False := by
  unfold checkHermitianCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hok : checkHeaderGuard cert = true := by
    simpa [Bool.not_eq_true'] using hbad
  unfold checkHeaderGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨_, hUposQ⟩, hUhalfQ⟩, hcapPosQ⟩, hcapHalfQ⟩, hcapSinInt⟩, haudit⟩, _⟩, _⟩
  unfold auditPlanarTriangulation at haudit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at haudit
  rcases haudit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, hK3⟩, hKn⟩, hFcnt⟩, hfacesOk⟩, _⟩, _⟩, _⟩, _⟩
  have hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n := by
    intro f hf
    have h := hfacesOk f hf
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩
  have hUpos : (0 : ℝ) < (cert.U : ℝ) := by exact_mod_cast hUposQ
  have hUhalf : (cert.U : ℝ) < 1 / 2 := by
    have h : (cert.U : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hUhalfQ
    norm_num at h; exact h
  have hcapTurn : (0 : ℝ) < (cert.capTurn : ℝ) ∧ (cert.capTurn : ℝ) < 1 / 2 := by
    refine ⟨by exact_mod_cast hcapPosQ, ?_⟩
    have h : (cert.capTurn : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hcapHalfQ
    norm_num at h; exact h
  have hcapSin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.capTurn : ℝ)) := by
    have hu := (FixedIv.ofRat_contains cert.U).2
    have hs := (FixedIv.sin_contains (FixedIv.mul_contains FixedIv.pi_contains
      (FixedIv.ofRat_contains cert.capTurn))).1
    have hlt : ((FixedIv.ofRat cert.U).hi : ℝ) / (S : ℝ) <
        ((FixedIv.sin (FixedIv.mul FixedIv.pi (FixedIv.ofRat cert.capTurn))).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hcapSinInt) S_pos_real
    linarith
  cases has : FixedIv.asin (FixedIv.ofRat cert.U) with
  | none => simp [has] at hchk
  | some aIv =>
    simp only [has] at hchk
    have haCont := (FixedIv.asin_contains has (FixedIv.ofRat_contains cert.U)).1.2
    have hcdiv := FixedIv.real_le_cdivPos (2 * aIv.hi * angleScale) S S_pos
    have hmul_eq : ((2 * aIv.hi * angleScale : Int) : ℝ) / (S : ℝ) =
        2 * ((aIv.hi : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by push_cast; ring
    have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
    have hcapRad : 2 * Real.arcsin (cert.U : ℝ) * (angleScale : ℝ) ≤
        (cdivPos (2 * aIv.hi * angleScale) S : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haCont (by norm_num : (0 : ℝ) ≤ 2)) haScale.le
      linarith
    have hbase := baseDBMEdges_sound R (by omega) hBn hUpos hUhalf hfaces hcapRad
    exact checkTree_sound R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn
      cert.tree _ hbase hchk

end

end DiskCovering.N30.Lower.Energy.HermitianObstruction
