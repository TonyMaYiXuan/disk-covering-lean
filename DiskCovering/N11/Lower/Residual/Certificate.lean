module

public import DiskCovering.N11.Lower.Residual.Geometry
public import DiskCovering.N11.Lower.Residual.CertificateData
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Exact.Interval.BoxSlabLinear
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Lower.Residual.ResidualCert
open Geometry.Basic (length)

/-! The finite input format for the 53 ordinary residual certificates.  The
actual constants below are encoded as self-contained exact rational tables
and the matching old angular forest.  Diagnostic counters and recorded
margins are deliberately omitted: acceptance must be recomputed from the
finite rows and trees. -/

/-! Exact replay of the worker's graph reduction.  A fixed `Fin 31` carrier is
used because `checkShape` proves every actual graph fits in that bound; unused
vertices have zero conductance.  The pivot selector counts all nonzero current
neighbors and resolves ties by the vertex id, matching the worker's
`(degree, vertex)` ordering. -/

abbrev Network11Q := Fin 31 → Fin 31 → ℚ

def edgeAt11 (c : OrdinaryCertificate11) (e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
    ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length) : ℕ × ℕ :=
  (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
    ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).get e

def initialNetwork11Q (c : OrdinaryCertificate11) (s : Stress11) : Network11Q :=
  fun i j => ∑ e : Fin (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
      ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length,
    let edge := edgeAt11 c e
    let weight := ((s.weightNumerators[e.val]?.getD 0 : ℕ) : ℚ) /
      (2^100 : ℚ)
    if edge.1 ≠ edge.2 then
      (if edge.1 = i.val ∧ edge.2 = j.val then weight else 0) +
        (if edge.1 = j.val ∧ edge.2 = i.val then weight else 0)
    else 0

def networkTotal11Q (W : Network11Q) (p : Fin 31) : ℚ :=
  ∑ j : Fin 31, W p j

def eliminate11Q (W : Network11Q) (p : Fin 31) : Network11Q :=
  fun i j =>
    if i = p ∨ j = p ∨ i = j then 0
    else W i j + W i p * W p j / networkTotal11Q W p

def degree11Q (W : Network11Q) (p : Fin 31) : ℕ :=
  ((List.finRange 31).filter fun q => W p q ≠ 0).length

def pivotKey11Q (W : Network11Q) (p : Fin 31) : ℕ × ℕ :=
  (degree11Q W p, p.val)

def minimumDegreePivot11Q (W : Network11Q) (free : List (Fin 31)) :
    Option (Fin 31) :=
  match free with
  | [] => none
  | p :: rest =>
      some (rest.foldl (fun best q =>
        if degree11Q W q < degree11Q W best ∨
            (degree11Q W q = degree11Q W best ∧ q.val < best.val)
          then q else best) p)

def freeVertices11Q (c : OrdinaryCertificate11) : List (Fin 31) :=
  (List.finRange 31).filter fun p =>
    c.boundaryCount ≤ p.val ∧ p.val <
      DiskCovering.N11.Lower.Residual.ResidualGeometry.nodeCount
        ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩

def replayMinimumDegree11Q (W : Network11Q) (free : List (Fin 31)) :
    ℕ → Option Network11Q
  | 0 => if free.isEmpty then some W else none
  | fuel + 1 =>
      match minimumDegreePivot11Q W free with
      | none => if free.isEmpty then some W else none
      | some p =>
          if 0 < networkTotal11Q W p then
            replayMinimumDegree11Q (eliminate11Q W p)
              (free.filter fun q => q ≠ p) fuel
          else none

def finalNetwork11Q (c : OrdinaryCertificate11) (s : Stress11) :
    Option Network11Q :=
  let free := freeVertices11Q c
  replayMinimumDegree11Q (initialNetwork11Q c s) free free.length

def downwardFloor11Check (d : ℕ) (scaled : ℚ) : Bool :=
  decide (0 ≤ scaled ∧ (d : ℚ) ≤ scaled ∧ scaled < (d : ℚ) + 1)

def downwardReplay11CheckFunctional (c : OrdinaryCertificate11) (s : Stress11) : Bool :=
  match finalNetwork11Q c s with
  | none => false
  | some W =>
      (List.finRange c.pairs.size).all fun pIndex =>
        let pair := c.pairs[pIndex.val]?.getD (0, 0)
        if hi : pair.1 < 31 ∧ pair.2 < 31 then
          let i : Fin 31 := ⟨pair.1, hi.1⟩
          let j : Fin 31 := ⟨pair.2, hi.2⟩
          let d := s.downwardNumerators[pIndex.val]?.getD 0
          let scaled := 2 * W i j * (2^70 : ℚ)
          decide (pair.1 < pair.2 ∧ pair.2 < c.boundaryCount) &&
            downwardFloor11Check d scaled
        else false

/- The checker executes the same functional specification through a flat
materialized array.  This avoids rebuilding an ever-deeper network closure at
every pivot while keeping the mathematical recurrence above as the semantics
specification. -/

abbrev FlatNetwork11Q := Array ℚ

def flatGet11Q (W : FlatNetwork11Q) (i j : Fin 31) : ℚ :=
  W[i.val * 31 + j.val]?.getD 0

def flatIndexRow11Q (k : Fin 961) : Fin 31 :=
  ⟨k.val / 31, by omega⟩

def flatIndexCol11Q (k : Fin 961) : Fin 31 :=
  ⟨k.val % 31, Nat.mod_lt _ (by decide)⟩

def flatOfNetwork11Q (W : Network11Q) : FlatNetwork11Q :=
  Array.ofFn fun k : Fin 961 => W (flatIndexRow11Q k) (flatIndexCol11Q k)

def networkOfFlat11Q (W : FlatNetwork11Q) : Network11Q :=
  fun i j => flatGet11Q W i j

def flatInitialNetwork11Q (c : OrdinaryCertificate11) (s : Stress11) :
    FlatNetwork11Q := flatOfNetwork11Q (initialNetwork11Q c s)

def flatNetworkTotal11Q (W : FlatNetwork11Q) (p : Fin 31) : ℚ :=
  ∑ j : Fin 31, flatGet11Q W p j

def flatEliminate11Q (W : FlatNetwork11Q) (p : Fin 31) : FlatNetwork11Q :=
  let total := flatNetworkTotal11Q W p
  flatOfNetwork11Q (fun i j =>
    if i = p ∨ j = p ∨ i = j then 0
    else flatGet11Q W i j + flatGet11Q W i p * flatGet11Q W p j / total)

def flatDegree11Q (W : FlatNetwork11Q) (p : Fin 31) : ℕ :=
  ((List.finRange 31).filter fun q => flatGet11Q W p q ≠ 0).length

def flatMinimumDegreePivot11Q (W : FlatNetwork11Q) (free : List (Fin 31)) :
    Option (Fin 31) :=
  match free with
  | [] => none
  | p :: rest =>
      some (rest.foldl (fun best q =>
        if flatDegree11Q W q < flatDegree11Q W best ∨
            (flatDegree11Q W q = flatDegree11Q W best ∧ q.val < best.val)
          then q else best) p)

def replayFlatMinimumDegree11Q (W : FlatNetwork11Q) (free : List (Fin 31)) :
    ℕ → Option FlatNetwork11Q
  | 0 => if free.isEmpty then some W else none
  | fuel + 1 =>
      match flatMinimumDegreePivot11Q W free with
      | none => if free.isEmpty then some W else none
      | some p =>
          if 0 < flatNetworkTotal11Q W p then
            replayFlatMinimumDegree11Q (flatEliminate11Q W p)
              (free.filter fun q => q ≠ p) fuel
          else none

def finalFlatNetwork11Q (c : OrdinaryCertificate11) (s : Stress11) :
    Option FlatNetwork11Q :=
  let free := freeVertices11Q c
  replayFlatMinimumDegree11Q (flatInitialNetwork11Q c s) free free.length

def downwardPair11Check (c : OrdinaryCertificate11) (s : Stress11)
    (W : FlatNetwork11Q) (pIndex : Fin c.pairs.size) : Bool :=
  let pair := c.pairs[pIndex.val]?.getD (0, 0)
  if hi : pair.1 < 31 ∧ pair.2 < 31 then
    let i : Fin 31 := ⟨pair.1, hi.1⟩
    let j : Fin 31 := ⟨pair.2, hi.2⟩
    let d := s.downwardNumerators[pIndex.val]?.getD 0
    let scaled := 2 * flatGet11Q W i j * (2^70 : ℚ)
    decide (pair.1 < pair.2 ∧ pair.2 < c.boundaryCount) &&
      downwardFloor11Check d scaled
  else false

def downwardReplay11Check (c : OrdinaryCertificate11) (s : Stress11) : Bool :=
  match finalFlatNetwork11Q c s with
  | none => false
  | some W =>
      (List.finRange c.pairs.size).all (downwardPair11Check c s W)

def pairTable (B : ℕ) : List (ℕ × ℕ) :=
  (List.range B).flatMap fun i =>
    (List.range B).filterMap fun j => if i < j then some (i, j) else none

def domainIncoming (nodes : Array DomainNode11) (child : ℕ) : ℕ :=
  nodes.foldl (fun count node => match node with
    | .split _ left right => count + (if left = child then 1 else 0) +
        (if right = child then 1 else 0)
    | _ => count) 0

def boundIncoming (nodes : Array BoundNode11) (child : ℕ) : ℕ :=
  nodes.foldl (fun count node => match node with
    | .split _ left right => count + (if left = child then 1 else 0) +
        (if right = child then 1 else 0)
    | _ => count) 0

/-- A flattened tree is a rooted tree only when every nonroot node has one
    earlier parent and every split has two distinct later children. -/
def domainTreeCheck (axisBound : ℕ) (nodes : Array DomainNode11) : Bool :=
  decide (0 < nodes.size) &&
  nodes.all (fun node => match node with
    | .split axis left right => decide (axis < axisBound ∧ left ≠ right ∧
        left < nodes.size ∧ right < nodes.size ∧ left ≠ 0 ∧ right ≠ 0)
    | _ => true) &&
  (List.range nodes.size).all (fun i =>
    decide (domainIncoming nodes i = if i = 0 then 0 else 1)) &&
  (List.range nodes.size).all (fun i =>
    match nodes[i]? with
    | some (.split _ left right) => decide (i < left ∧ i < right)
    | _ => true)

def boundTreeCheck (axisBound stressCount : ℕ) (nodes : Array BoundNode11) : Bool :=
  decide (0 < nodes.size) &&
  nodes.all (fun node => match node with
    | .split axis left right => decide (axis < axisBound ∧ left ≠ right ∧
        left < nodes.size ∧ right < nodes.size ∧ left ≠ 0 ∧ right ≠ 0)
    | .row row => decide (row < stressCount)
    | .mix nums den => decide (nums.size = stressCount ∧
        den = 2^52 ∧ nums.sum = den)
    | .empty => true) &&
  (List.range nodes.size).all (fun i =>
    decide (boundIncoming nodes i = if i = 0 then 0 else 1)) &&
  (List.range nodes.size).all (fun i =>
    match nodes[i]? with
    | some (.split _ left right) => decide (i < left ∧ i < right)
    | _ => true)

def rootCounts (roots : Array RefinedRoot11) (nodeCount : ℕ) : Array ℕ :=
  roots.foldl (fun counts root =>
    if root.oldLeaf < nodeCount then
      counts.modify root.oldLeaf (fun count => count + 1)
    else counts) (Array.replicate nodeCount 0)

def caseTreesCheck (c : OrdinaryCertificate11) : Bool :=
  let counts := rootCounts c.roots c.oldForest.size
  domainTreeCheck c.boundaryCount c.oldForest &&
  c.roots.all (fun root =>
    root.oldLeaf < c.oldForest.size &&
    (match c.oldForest[root.oldLeaf]?.getD .empty with
      | .leaf => true
      | _ => false) &&
    boundTreeCheck c.boundaryCount c.stresses.size root.nodes) &&
  (List.range c.oldForest.size).all (fun i =>
    match c.oldForest[i]?.getD .empty with
    | .leaf => decide (counts[i]?.getD 0 = 1)
    | _ => decide (counts[i]?.getD 0 = 0))

def stressShapeCheck (c : OrdinaryCertificate11) : Bool :=
  c.stresses.all (fun stress =>
    decide (stress.weightNumerators.size = (DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges
        ⟨c.boundaryCount, c.interiorCount, c.orbit, c.faces.toList⟩).length ∧
      stress.downwardNumerators.size = c.pairs.size ∧
      stress.weightNumerators.sum = 2^100 ∧
      0 < stress.weightNumerators.sum) &&
      stress.weightNumerators.all (fun n => decide (0 < n)) &&
      downwardReplay11Check c stress)

def ordinaryIdentityCheck (c : OrdinaryCertificate11) : Bool :=
  if h : c.entryIndex < 53 then
    let k : Fin 54 := ⟨c.entryIndex + 1, by omega⟩
    decide (c.weightBits = 100 ∧ c.conductanceBits = 70 ∧ c.mixBits = 52 ∧
      (c.boundaryCount, c.interiorCount, c.orbit) = DiskCovering.N11.Lower.Residual.ResidualInput.residualTypes k ∧
      c.faces.toList = (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases k).faces ∧
      c.pairs.toList = pairTable c.boundaryCount)
  else false

def ordinaryStructureCheck (c : OrdinaryCertificate11) : Bool :=
  ordinaryIdentityCheck c &&
  decide (c.stresses.size > 0) &&
  stressShapeCheck c && caseTreesCheck c

def structureCheck11 (cert : ResidualCertificate11) : Bool :=
  decide (cert.entries.size = 53) &&
  (List.range 53).all (fun i =>
    match cert.entries[i]? with
    | none => false
    | some c => decide (c.entryIndex = i) && ordinaryStructureCheck c)

abbrev Q := ℚ

def gapCapQ : Q := 19489 / 25000
def piLowerQ : Q := 314159265358979323846 / 10^20
def piUpperQ : Q := 314159265358979323847 / 10^20
def sumLowerQ : Q := 2 * piLowerQ
def sumUpperQ : Q := 2 * piUpperQ
def targetQ : Q := 1443877286317993 / 10^16
def trigErrorQ : Q := Exact.Interval.RationalTrig.radianError

abbrev GapBox (n : ℕ) := Exact.Interval.GapAngleBox n

def rootGapBox (n : ℕ) : GapBox n :=
  ⟨fun _ => 0, fun _ => gapCapQ⟩

def midpointChildren {n : ℕ} (b : GapBox n) (axis : Fin n) :
    GapBox n × GapBox n :=
  let mid := (b.lo axis + b.hi axis) / 2
  (b.left axis mid, b.right axis mid)

def getGapBox {n : ℕ} (boxes : Array (Option (GapBox n))) (i : ℕ) :
    Option (GapBox n) := (boxes[i]?.getD none)

def propagateDomainBoxes (c : OrdinaryCertificate11) :
    Array (Option (GapBox c.boundaryCount)) := Id.run do
  let mut boxes := (Array.replicate c.oldForest.size none).set! 0
    (some (rootGapBox c.boundaryCount))
  for i in [:c.oldForest.size] do
    match c.oldForest[i]?.getD .empty, getGapBox boxes i with
    | .split axis left right, some b =>
        if haxis : axis < c.boundaryCount then
          let (lb, rb) := midpointChildren b ⟨axis, haxis⟩
          boxes := boxes.set! left (some lb)
          boxes := boxes.set! right (some rb)
        else pure ()
    | _, _ => pure ()
  return boxes

def propagateBoundBoxes {n : ℕ} (nodes : Array BoundNode11) (root : GapBox n) :
    Array (Option (GapBox n)) := Id.run do
  let mut boxes := (Array.replicate nodes.size none).set! 0 (some root)
  for i in [:nodes.size] do
    match nodes[i]?.getD .empty, getGapBox boxes i with
    | .split axis left right, some b =>
        if haxis : axis < n then
          let (lb, rb) := midpointChildren b ⟨axis, haxis⟩
          boxes := boxes.set! left (some lb)
          boxes := boxes.set! right (some rb)
        else pure ()
    | _, _ => pure ()
  return boxes

structure LineQ where
  slope : Q
  intercept : Q
  deriving DecidableEq, Repr

def curvatureQ (lo hi : Q) : Q :=
  if lo ≤ piUpperQ ∧ piLowerQ ≤ hi then -1
  else if sumLowerQ < hi then -1
  else if hi < piLowerQ then
    Exact.Interval.RationalTrig.cosTaylor hi - trigErrorQ
  else
    Exact.Interval.RationalTrig.cosTaylor lo - trigErrorQ

def lineForInterval (lo hi : Q) : LineQ :=
  let a := (lo + hi) / 2
  let h := (hi - lo) / 2
  let s := Exact.Interval.RationalTrig.sinTaylor a
  { slope := s
    intercept := 1 - (Exact.Interval.RationalTrig.cosTaylor a + trigErrorQ) - s*a -
      trigErrorQ*h + min (curvatureQ lo hi) 0 * h^2 / 2 }

def pairInterval (c : OrdinaryCertificate11) (b : GapBox c.boundaryCount)
    (pairIndex : ℕ) : Q × Q :=
  let p := c.pairs[pairIndex]?.getD (0, 0)
  Exact.Interval.GapAngleBox.pairSegmentBounds b sumLowerQ sumUpperQ p.1 p.2

def pairLine (c : OrdinaryCertificate11) (b : GapBox c.boundaryCount)
    (pairIndex : ℕ) : LineQ :=
  let intv := pairInterval c b pairIndex
  lineForInterval intv.1 intv.2

def pairIntervalsCheck (c : OrdinaryCertificate11) (b : GapBox c.boundaryCount) : Bool :=
  c.pairs.all (fun p =>
    let intv := Exact.Interval.GapAngleBox.pairSegmentBounds
      b sumLowerQ sumUpperQ p.1 p.2
    decide (0 ≤ intv.1 ∧ intv.1 ≤ intv.2 ∧ intv.2 ≤ 7 ∧ intv.2 ≤ sumUpperQ))

def stressAt (c : OrdinaryCertificate11) (row : ℕ) : Stress11 :=
  c.stresses[row]?.getD ⟨#[], #[]⟩

def downConductance (c : OrdinaryCertificate11) (row pairIndex : ℕ) : Q :=
  ((stressAt c row).downwardNumerators[pairIndex]?.getD 0 : Q) / (2^70 : Q)

def selectedConductance (c : OrdinaryCertificate11) (node : BoundNode11)
    (pairIndex : ℕ) : Q :=
  match node with
  | .row row => downConductance c row pairIndex
  | .mix nums den =>
      ∑ row : Fin c.stresses.size,
        ((nums[row.val]?.getD 0 : Q) / (den : Q)) *
          downConductance c row.val pairIndex
  | _ => 0

structure AffineDataQ (n : ℕ) where
  intercept : Q
  coefficients : Array Q

def affineInterceptFrom (c : OrdinaryCertificate11) (node : BoundNode11)
    (lines : Array LineQ) : Q :=
  ∑ pairIndex : Fin c.pairs.size,
    selectedConductance c node pairIndex.val *
      (lines[pairIndex.val]?.getD ⟨0, 0⟩).intercept

def affineCoefficientFrom (c : OrdinaryCertificate11) (node : BoundNode11)
    (lines : Array LineQ) (axis : Fin c.boundaryCount) : Q :=
  ∑ pairIndex : Fin c.pairs.size,
    let p := c.pairs[pairIndex.val]?.getD (0, 0)
    if p.1 ≤ axis.val ∧ axis.val < p.2 then
      selectedConductance c node pairIndex.val *
        (lines[pairIndex.val]?.getD ⟨0, 0⟩).slope
    else 0

def affineDataQ (c : OrdinaryCertificate11) (b : GapBox c.boundaryCount)
    (node : BoundNode11) : AffineDataQ c.boundaryCount :=
  let lines := Array.ofFn (fun i : Fin c.pairs.size => pairLine c b i.val)
  { intercept := affineInterceptFrom c node lines
    coefficients := Array.ofFn (fun i : Fin c.boundaryCount =>
      affineCoefficientFrom c node lines i) }

def dualBoundFromData {n : ℕ} (data : AffineDataQ n) (b : GapBox n) (lambda : Q) : Q :=
  data.intercept + lambda * (if 0 ≤ lambda then sumLowerQ else sumUpperQ) +
    ∑ i : Fin n,
      let coefficient := data.coefficients[i.val]?.getD 0
      min ((coefficient - lambda) * b.lo i)
        ((coefficient - lambda) * b.hi i)

def dualWitnessCheck (c : OrdinaryCertificate11) (b : GapBox c.boundaryCount)
    (node : BoundNode11) : Bool :=
  let data := affineDataQ c b node
  (0 :: data.coefficients.toList).any (fun lambda =>
    decide (targetQ ≤ dualBoundFromData data b lambda))

/-- Exact fast path for the fixed 30-pass tightening semantics.  It performs
the same sweep and returns early only when the sweep leaves the box unchanged;
the remaining passes would then be no-ops. -/
def tightenExactFast? {n : ℕ} (sumLo sumHi : ℚ) :
    Nat → GapBox n → Option (GapBox n)
  | 0, b => some b
  | fuel + 1, b =>
      match Exact.Interval.GapAngleBox.tightenOnce? b sumLo sumHi with
      | none => none
      | some b' =>
          if b' = b then some b else tightenExactFast? sumLo sumHi fuel b'

def emptyBoxCheck {n : ℕ} (b : GapBox n) : Bool :=
  match tightenExactFast? sumLowerQ sumUpperQ 30 b with
  | none => true
  | some _ => false

def boundLeafCheck (c : OrdinaryCertificate11) (b : GapBox c.boundaryCount)
    (node : BoundNode11) : Bool :=
  match node with
  | .empty => emptyBoxCheck b
  | .row _ | .mix _ _ =>
      match tightenExactFast? sumLowerQ sumUpperQ 30 b with
      | none => true
      | some tight => pairIntervalsCheck c tight && dualWitnessCheck c tight node
  | .split _ _ _ => true

def boundTreeMathCheck (c : OrdinaryCertificate11) (root : GapBox c.boundaryCount)
    (nodes : Array BoundNode11) : Bool :=
  let boxes := propagateBoundBoxes nodes root
  (List.range nodes.size).all (fun i =>
    match nodes[i]?.getD .empty, getGapBox boxes i with
    | .split _ _ _, some _ => true
    | .empty, some b => boundLeafCheck c b .empty
    | .row _, some b => boundLeafCheck c b (nodes[i]?.getD .empty)
    | .mix _ _, some b => boundLeafCheck c b (nodes[i]?.getD .empty)
    | _, _ => false)

def ordinaryAngleTreeCheck (c : OrdinaryCertificate11) : Bool :=
  let oldBoxes := propagateDomainBoxes c
  let oldEmpty := (List.range c.oldForest.size).all (fun i =>
    match c.oldForest[i]?.getD .empty, getGapBox oldBoxes i with
    | .empty, some b => emptyBoxCheck b
    | .split _ _ _, some _ => true
    | .leaf, some _ => true
    | _, _ => false)
  oldEmpty && c.roots.all (fun root =>
    match getGapBox oldBoxes root.oldLeaf with
    | none => false
    | some b => boundTreeMathCheck c b root.nodes)

def angleAndLinearCheck11 (cert : ResidualCertificate11) : Bool :=
  cert.entries.all ordinaryAngleTreeCheck

def checkResidual11 (cert : ResidualCertificate11) : Bool :=
  structureCheck11 cert && angleAndLinearCheck11 cert

/-- Exact input identity check. This is one finite binding condition only;
    it does not stand in for the residual arithmetic or semantic proof. -/
def bindsActualInput11 (cert : ResidualCertificate11) : Bool :=
  decide (cert = actualResidualCertificate11)

end DiskCovering.N11.Lower.Residual.ResidualCert

