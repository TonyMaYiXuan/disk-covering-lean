module

public import DiskCovering.N11.Root.Stress23MatrixRows
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N11.Root.Stress23
meta import DiskCovering.N11.Root.Stress23
public import DiskCovering.N11.Root.Stress23Data
public import DiskCovering.N11.Lower.Candidate.Response
public import Mathlib.Tactic

@[expose] public section

/-!
Computational interval and matrix definitions for the fixed stress certificate.
Finite gate evaluation and continuous soundness consume these same definitions.
-/
/-! Recompile only the small function tables used by the finite stress gate.
Every body is obtained from its original provider and bound by kernel `rfl`.
Earlier continuous proofs and their checked artifacts remain reusable. -/
namespace DiskCovering.N11.Root.RootStress23Runtime11

def sourceEdges : Lower.Candidate.Edge → Lower.Candidate.Node × Lower.Candidate.Node :=
  compiledBody% DiskCovering.N11.Root.sourceEdges

@[csimp] theorem edges_eq : Lower.Candidate.edges = sourceEdges := rfl

def edgeOrbit : Lower.Candidate.Edge → Fin 23 :=
  compiledBody% DiskCovering.N11.Root.RootStress23.edgeOrbit

@[csimp] theorem edgeOrbit_eq : DiskCovering.N11.Root.RootStress23.edgeOrbit = edgeOrbit := rfl

def rowVertex : Fin 22 → Lower.Candidate.Node :=
  compiledBody% DiskCovering.N11.Root.RootStress23.rowVertex

@[csimp] theorem rowVertex_eq : DiskCovering.N11.Root.RootStress23.rowVertex = rowVertex := rfl

def rowComponent : Fin 22 → Fin 3 :=
  compiledBody% DiskCovering.N11.Root.RootStress23.rowComponent

@[csimp] theorem rowComponent_eq : DiskCovering.N11.Root.RootStress23.rowComponent = rowComponent := rfl

end DiskCovering.N11.Root.RootStress23Runtime11

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace DiskCovering.N11.Root.RootStress23Actual11
open scoped BigOperators
open Lower.Candidate DiskCovering.N11.Root.RootJet11 DiskCovering.N11.Root.RootStress23 DiskCovering.N11.Root.RootFinish11 DiskCovering.N11.Root.RootAdapter11 DiskCovering.N11.Root.RootBalance11
noncomputable section
abbrev B := Exact.Interval.Bounds

def bconst (q : ℚ) : B := ⟨q,q⟩

def badd (a b : B) : B := ⟨a.lo+b.lo,a.hi+b.hi⟩

def bneg (a : B) : B := ⟨-a.hi,-a.lo⟩

def bsub (a b : B) : B := badd a (bneg b)

def bmin4 (a b c d : ℚ) : ℚ := min a (min b (min c d))

def bmax4 (a b c d : ℚ) : ℚ := max a (max b (max c d))

def bmul (a b : B) : B :=
  ⟨bmin4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi),
   bmax4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)⟩

def binv (a : B) : B := ⟨a.hi⁻¹,a.lo⁻¹⟩

def bdiv (a b : B) : B := bmul a (binv b)

def sqrtCheck (a c : B) : Prop := Exact.Interval.CheckSqrt a c

instance (a c : B) : Decidable (sqrtCheck a c) := by
  unfold sqrtCheck
  infer_instance

structure PBox where
  x : B
  y : B

def pconst (x y : ℚ) : PBox := ⟨bconst x,bconst y⟩

def padd (p q : PBox) : PBox := ⟨badd p.x q.x,badd p.y q.y⟩

def pneg (p : PBox) : PBox := ⟨bneg p.x,bneg p.y⟩

def psub (p q : PBox) : PBox := ⟨bsub p.x q.x,bsub p.y q.y⟩

def pscale (a : B) (p : PBox) : PBox := ⟨bmul a p.x,bmul a p.y⟩

def pdot (p q : PBox) : B := badd (bmul p.x q.x) (bmul p.y q.y)

def pmirror (p : PBox) : PBox := ⟨p.x,bneg p.y⟩

def pturn (p : PBox) : PBox := ⟨bneg p.y,p.x⟩

def pcircleDen (r : B) (q u : PBox) : B :=
  bsub (badd (bmul r r) (bconst 1)) (bmul (bconst 2) (pdot q u))

def potherCircle (r : B) (q u : PBox) (den : B) : PBox :=
  psub (pscale (bmul (bsub (bmul r r) (bconst 1)) (binv den)) (psub q u)) u

def PContains (p : PBox) (z : DiskCovering.Point) : Prop :=
  Exact.Interval.Contains p.x z.1 ∧
  Exact.Interval.Contains p.y z.2

def zeroB : B := bconst 0

def shapeX : B := DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.getD 0 zeroB

def shapeB : B := DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.getD 1 zeroB

def shapeR : B := DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.getD 2 zeroB

def yBox : B := DiskCovering.N11.Root.RootStress23Data11.actualYBounds

def eBox : B := DiskCovering.N11.Root.RootStress23Data11.actualEBounds

def fBox : B := DiskCovering.N11.Root.RootStress23Data11.actualFBounds

def oneB : B := bconst 1

def twoB : B := bconst 2

def yInputBox : B := bsub oneB (bmul shapeX shapeX)

def fInputBox : B := bsub oneB (bmul eBox eBox)

def eNumeratorBox : B := bsub (bsub (bmul shapeR shapeR)
    (bmul shapeB shapeB)) oneB

def eDenominatorBox : B := bmul twoB shapeB

def eComputedBox : B := bmul eNumeratorBox (binv eDenominatorBox)

def xShapeContained : Prop :=
  Exact.Interval.Contains shapeX candidateParameters.x

def bShapeContained : Prop :=
  Exact.Interval.Contains shapeB candidateParameters.b

def rShapeContained : Prop :=
  Exact.Interval.Contains shapeR candidateParameters.R

def xNumeratorLoQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.numeratorLower DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds : ℚ)

def xNumeratorHiQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.numeratorUpper DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds : ℚ)

def bNumeratorLoQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.numeratorLower DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds : ℚ)

def bNumeratorHiQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.numeratorUpper DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds : ℚ)

def xDenominatorLoQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.denominatorLower DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701 : ℚ)

def xDenominatorHiQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.denominatorUpper DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701 : ℚ)

def bDenominatorLoQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.denominatorLower DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105 : ℚ)

def bDenominatorHiQ : ℚ :=
  (DiskCovering.N11.Root.RootCertificate11.denominatorUpper DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105 : ℚ)

def xShapeRatioDataCheck : Bool :=
  decide (shapeX.lo ≤ xNumeratorLoQ/xDenominatorHiQ ∧
    xNumeratorHiQ/xDenominatorLoQ ≤ shapeX.hi)

def bShapeRatioDataCheck : Bool :=
  decide (shapeB.lo ≤ bNumeratorLoQ/bDenominatorHiQ ∧
    bNumeratorHiQ/bDenominatorLoQ ≤ shapeB.hi)

def rShapeRatioDataCheck : Bool :=
  decide (shapeR.lo ≤ (DiskCovering.N11.Root.RootCertificate11.actual.lower : ℚ) /
      (DiskCovering.N11.Root.RootCertificate11.actual.denominator : ℚ) ∧
    (DiskCovering.N11.Root.RootCertificate11.actual.upper : ℚ) /
      (DiskCovering.N11.Root.RootCertificate11.actual.denominator : ℚ) ≤ shapeR.hi)

def pShape : PBox := ⟨shapeX,shapeB⟩

def uMinusBox : PBox := ⟨shapeX,bneg yBox⟩

def uPlusBox : PBox := ⟨shapeX,yBox⟩

def q0Box : PBox := ⟨badd shapeB eBox,fBox⟩

def c3Box : PBox := psub q0Box uMinusBox

def q0DenBox : B := pcircleDen shapeR q0Box uMinusBox

def q1Box : PBox := potherCircle shapeR q0Box uMinusBox q0DenBox

def hBox : B := bsub c3Box.x q1Box.x

def dBox : B := bsub q1Box.y c3Box.y

def uLastBox : PBox := ⟨hBox,dBox⟩

def c5Box : PBox := psub q1Box uPlusBox

def q1DenBox : B := pcircleDen shapeR q1Box uPlusBox

def q2Box : PBox := potherCircle shapeR q1Box uPlusBox q1DenBox

def c7Box : PBox := psub q2Box uLastBox

def q2DenBox : B := pcircleDen shapeR q2Box uLastBox

def q3Box : PBox := potherCircle shapeR q2Box uLastBox q2DenBox

def aBox : B := bsub shapeB (bmul twoB shapeX)

def cBox : B := bsub aBox (bmul twoB hBox)

def leftBox : B := bsub cBox oneB

def gBox : B := bmul (bsub leftBox shapeR) (binv twoB)

def vBox : B := bneg (bmul (bmul gBox (badd q3Box.x shapeR))
  (binv q3Box.y))

def c0Box : PBox := ⟨aBox,bconst 0⟩

def c1Box : PBox := ⟨shapeB,bconst 0⟩

def c2Box : PBox := ⟨cBox,bconst 0⟩

def c9Box : PBox := ⟨gBox,vBox⟩

def p0Box : PBox := ⟨badd aBox shapeX,yBox⟩

def p2Box : PBox := ⟨bsub aBox hBox,dBox⟩

def p4Box : PBox := ⟨badd aBox eBox,fBox⟩

def p6Box : PBox := ⟨badd cBox eBox,fBox⟩

def p8Box : PBox := ⟨leftBox,bconst 0⟩

def sourceNodeBoxes : Fin 29 → PBox :=
  (fun (i : Fin 29) => match i.val with | 0 => q0Box | 1 => q1Box | 2 => q2Box | 3 => q3Box | 4 => ⟨bneg shapeR,bconst 0⟩ | 5 => pmirror q3Box | 6 => pmirror q2Box | 7 => pmirror q1Box | 8 => pmirror q0Box | 9 => c0Box | 10 => c1Box | 11 => c2Box | 12 => c3Box | 13 => pmirror c3Box | 14 => c5Box | 15 => pmirror c5Box | 16 => c7Box | 17 => pmirror c7Box | 18 => c9Box | 19 => pmirror c9Box | 20 => p0Box | 21 => pmirror p0Box | 22 => p2Box | 23 => pmirror p2Box | 24 => p4Box | 25 => pmirror p4Box | 26 => p6Box | 27 => pmirror p6Box | _ => p8Box)

def normalizedNodeBoxes (v : Node) : PBox :=
  if v = 4 then pconst (-1) 0 else pscale (binv shapeR) (sourceNodeBoxes v)

def normalizedTableNode (v : Node) : PBox :=
  let row := DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals.getD v.val #[zeroB,zeroB]
  ⟨row.getD 0 zeroB,row.getD 1 zeroB⟩

def normalizedTableCheck : Prop :=
  ∀ v : Node,
    Exact.Interval.CheckSubset (normalizedNodeBoxes v).x
      (normalizedTableNode v).x ∧
    Exact.Interval.CheckSubset (normalizedNodeBoxes v).y
      (normalizedTableNode v).y

def bsum {ι : Type*} [Fintype ι] (f : ι → B) : B :=
  ⟨∑ i, (f i).lo,∑ i,(f i).hi⟩

def psum {ι : Type*} [Fintype ι] (f : ι → PBox) : PBox :=
  ⟨bsum (fun i => (f i).x),bsum (fun i => (f i).y)⟩

def zeroP : PBox := ⟨zeroB,zeroB⟩

def edgeBasisForceBox (k : Fin 23) (e : Edge) : PBox :=
  if DiskCovering.N11.Root.RootStress23.edgeOrbit e = k then
    psub (normalizedTableNode (Lower.Candidate.edges e).1)
      (normalizedTableNode (Lower.Candidate.edges e).2)
  else zeroP

def forceBox (k : Fin 23) (v : Node) : PBox :=
  psub
    (psum (fun e : Edge =>
      if (Lower.Candidate.edges e).1 = v then edgeBasisForceBox k e else zeroP)
      )
    (psum (fun e : Edge =>
      if (Lower.Candidate.edges e).2 = v then edgeBasisForceBox k e else zeroP))

def forceRowBox (row : Fin 22) (k : Fin 23) : B :=
  let v := DiskCovering.N11.Root.RootStress23.rowVertex row
  let F := forceBox k v
  if _h : DiskCovering.N11.Root.RootStress23.rowComponent row = 0 then F.x else
  if _h : DiskCovering.N11.Root.RootStress23.rowComponent row = 1 then F.y else
    pdot F (pturn (normalizedTableNode v))

def orbitMultiplicity (k : Fin 23) : ℕ :=
  ∑ e : Edge, if DiskCovering.N11.Root.RootStress23.edgeOrbit e = k then 1 else 0

def matrixEntryBox (i k : Fin 23) : B :=
  if h : i.val < 22 then forceRowBox ⟨i.val,h⟩ k else
    ⟨orbitMultiplicity k,orbitMultiplicity k⟩

/-!
The fixed graph has only a few incident edges at each node. These tables are
the sparse form of the actual 45-edge `Candidate.edges`; the two binding
theorems below are checked against that source, then the finite matrix gate
sums over the small incident sets instead of scanning all 45 edges per cell.
-/
def outgoingEdgeSet (v : Node) : Finset Edge :=
  match v.val with
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}
  | 3 => {6, 7}
  | 4 => {8, 9}
  | 5 => {10, 11}
  | 6 => {12, 13}
  | 7 => {14, 15}
  | 8 => {16, 17}
  | 20 => {18, 19, 20}
  | 21 => {21, 22, 23}
  | 22 => {24, 25, 26}
  | 23 => {27, 28, 29}
  | 24 => {30, 31, 32}
  | 25 => {33, 34, 35}
  | 26 => {36, 37, 38}
  | 27 => {39, 40, 41}
  | 28 => {42, 43, 44}
  | _ => ∅

def incomingEdgeSet (v : Node) : Finset Edge :=
  match v.val with
  | 9 => {18, 21, 24, 27, 30, 33}
  | 10 => {0, 17, 19, 22}
  | 11 => {25, 28, 36, 39, 42}
  | 12 => {1, 2, 20, 31}
  | 13 => {15, 16, 23, 34}
  | 14 => {3, 4, 26, 32, 37}
  | 15 => {13, 14, 29, 35, 40}
  | 16 => {5, 6, 38}
  | 17 => {11, 12, 41}
  | 18 => {7, 8, 43}
  | 19 => {9, 10, 44}
  | _ => ∅

theorem outgoingEdgeSet_correct (v : Node) :
    outgoingEdgeSet v =
      Finset.univ.filter (fun e : Edge => (Lower.Candidate.edges e).1 = v) := by
  fin_cases v <;> decide +kernel

theorem incomingEdgeSet_correct (v : Node) :
    incomingEdgeSet v =
      Finset.univ.filter (fun e : Edge => (Lower.Candidate.edges e).2 = v) := by
  fin_cases v <;> decide +kernel

def bsumOnEdges (s : Finset Edge) (f : Edge → B) : B :=
  ⟨s.sum (fun e => (f e).lo),s.sum (fun e => (f e).hi)⟩

def psumOnEdges (s : Finset Edge) (f : Edge → PBox) : PBox :=
  ⟨bsumOnEdges s (fun e => (f e).x),bsumOnEdges s (fun e => (f e).y)⟩

private theorem bsum_if_filter (p : Edge → Prop) [DecidablePred p]
    (f : Edge → B) :
    bsum (fun e => if p e then f e else zeroB) =
      bsumOnEdges (Finset.univ.filter p) f := by
  dsimp [bsum, bsumOnEdges]
  apply congrArg₂ Exact.Interval.Bounds.mk
  · have hfun :
        (fun e : Edge => (if p e then f e else zeroB).lo) =
          (fun e => if p e then (f e).lo else 0) := by
      funext e
      by_cases hp : p e <;> simp [hp, zeroB, bconst]
    rw [hfun]
    change Finset.univ.sum (fun e => if p e then (f e).lo else 0) = _
    rw [← Finset.sum_filter]
  · have hfun :
        (fun e : Edge => (if p e then f e else zeroB).hi) =
          (fun e => if p e then (f e).hi else 0) := by
      funext e
      by_cases hp : p e <;> simp [hp, zeroB, bconst]
    rw [hfun]
    change Finset.univ.sum (fun e => if p e then (f e).hi else 0) = _
    rw [← Finset.sum_filter]

private theorem psum_if_filter (p : Edge → Prop) [DecidablePred p]
    (f : Edge → PBox) :
    psum (fun e => if p e then f e else zeroP) =
      psumOnEdges (Finset.univ.filter p) f := by
  dsimp [psum, psumOnEdges]
  apply congrArg₂ PBox.mk
  · have hfun :
        (fun e : Edge => (if p e then f e else zeroP).x) =
          (fun e => if p e then (f e).x else zeroB) := by
      funext e
      by_cases hp : p e <;> simp [hp, zeroP]
    rw [hfun]
    exact bsum_if_filter p (fun e => (f e).x)
  · have hfun :
        (fun e : Edge => (if p e then f e else zeroP).y) =
          (fun e => if p e then (f e).y else zeroB) := by
      funext e
      by_cases hp : p e <;> simp [hp, zeroP]
    rw [hfun]
    exact bsum_if_filter p (fun e => (f e).y)

def forceBoxSparse (k : Fin 23) (v : Node) : PBox :=
  psub
    (psumOnEdges (outgoingEdgeSet v) (edgeBasisForceBox k))
    (psumOnEdges (incomingEdgeSet v) (edgeBasisForceBox k))

theorem forceBox_eq_sparse (k : Fin 23) (v : Node) :
    forceBox k v = forceBoxSparse k v := by
  unfold forceBox forceBoxSparse
  rw [psum_if_filter (p := fun e : Edge => (Lower.Candidate.edges e).1 = v)
    (f := edgeBasisForceBox k)]
  rw [psum_if_filter (p := fun e : Edge => (Lower.Candidate.edges e).2 = v)
    (f := edgeBasisForceBox k)]
  rw [outgoingEdgeSet_correct,incomingEdgeSet_correct]

def forceRowBoxSparse (row : Fin 22) (k : Fin 23) : B :=
  let v := DiskCovering.N11.Root.RootStress23.rowVertex row
  let F := forceBoxSparse k v
  if _h : DiskCovering.N11.Root.RootStress23.rowComponent row = 0 then F.x else
  if _h : DiskCovering.N11.Root.RootStress23.rowComponent row = 1 then F.y else
    pdot F (pturn (normalizedTableNode v))

theorem forceRowBox_eq_sparse (row : Fin 22) (k : Fin 23) :
    forceRowBox row k = forceRowBoxSparse row k := by
  simp only [forceRowBox, forceRowBoxSparse, forceBox_eq_sparse]

def matrixEntryBoxSparse (i k : Fin 23) : B :=
  if h : i.val < 22 then forceRowBoxSparse ⟨i.val,h⟩ k else
    ⟨orbitMultiplicity k,orbitMultiplicity k⟩

theorem matrixEntryBox_eq_sparse (i k : Fin 23) :
    matrixEntryBox i k = matrixEntryBoxSparse i k := by
  by_cases h : i.val < 22
  · simp only [matrixEntryBox,matrixEntryBoxSparse,dite_eq_left h]
    exact forceRowBox_eq_sparse ⟨i.val,h⟩ k
  · simp only [matrixEntryBox,matrixEntryBoxSparse,dite_eq_right h]

def matrixCenterQ (i k : Fin 23) : ℚ :=
  (DiskCovering.N11.Root.RootStress23Data11.matrixCenter[i.val]!)[k.val]!

def preconditionerQ (i k : Fin 23) : ℚ :=
  (DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner[i.val]!)[k.val]!

def proposalQ (k : Fin 23) : ℚ := DiskCovering.N11.Root.RootStress23Data11.untrustedWeightProposal[k.val]!

def rhsQ (i : Fin 23) : ℚ := DiskCovering.N11.Root.RootStress23Data11.rhs[i.val]!

def responseWeightQ (e : Edge) : ℚ :=
  (Lower.Candidate.CandidateWitness11.weights e : ℚ) / (Lower.Candidate.CandidateWitness11.scale : ℚ)

def responseProposalLimitQ : ℚ := DiskCovering.N11.Root.RootStress23Data11.responseWeightErrorLimit

def matrixPerturbationCheck : Prop :=
  ∀ i k : Fin 23,
    matrixCenterQ i k - DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit ≤
      (matrixEntryBox i k).lo ∧
    (matrixEntryBox i k).hi ≤
      matrixCenterQ i k + DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit

def matrixPerturbationCheckSparse : Prop :=
  ∀ i k : Fin 23,
    matrixCenterQ i k - DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit ≤
      (matrixEntryBoxSparse i k).lo ∧
    (matrixEntryBoxSparse i k).hi ≤
      matrixCenterQ i k + DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit

instance : Decidable matrixPerturbationCheckSparse := by
  unfold matrixPerturbationCheckSparse
  infer_instance

theorem matrixPerturbationCheckSparse_iff :
    matrixPerturbationCheckSparse ↔ matrixPerturbationCheck := by
  constructor
  · intro h i k
    simpa only [matrixEntryBox_eq_sparse i k] using h i k
  · intro h i k
    simpa only [matrixEntryBox_eq_sparse i k] using h i k

def preconditionerRowNormQ (i : Fin 23) : ℚ :=
  ∑ k : Fin 23, |preconditionerQ i k|

def inverseResidualEntryQ (i j : Fin 23) : ℚ :=
  (if i = j then 1 else 0) -
    ∑ k : Fin 23, preconditionerQ i k * matrixCenterQ k j

def inverseResidualRowNormQ (i : Fin 23) : ℚ :=
  ∑ j : Fin 23, |inverseResidualEntryQ i j|

def proposalResidualQ (i : Fin 23) : ℚ :=
  |(∑ k : Fin 23, matrixCenterQ i k * proposalQ k) -
    (DiskCovering.N11.Root.RootStress23Data11.rhs[i.val]!)|

def responseProposalErrorCheck : Prop :=
  ∀ e : Edge,
    |proposalQ (DiskCovering.N11.Root.RootStress23.edgeOrbit e) - responseWeightQ e| <
      responseProposalLimitQ

def proposalPositivityCheck : Prop :=
  ∀ k : Fin 23, DiskCovering.N11.Root.RootStress23Data11.edgeWeightLowerLimit < proposalQ k

def stressRationalChecks : Prop :=
  (∀ i : Fin 23, preconditionerRowNormQ i < DiskCovering.N11.Root.RootStress23Data11.preconditionerNormLimit) ∧
  (∀ i : Fin 23, inverseResidualRowNormQ i < DiskCovering.N11.Root.RootStress23Data11.inverseResidualLimit) ∧
  (∀ i : Fin 23, proposalResidualQ i < DiskCovering.N11.Root.RootStress23Data11.proposalResidualLimit) ∧
  proposalPositivityCheck ∧ responseProposalErrorCheck

end
end DiskCovering.N11.Root.RootStress23Actual11
