module

public import DiskCovering.N11.Lower.Candidate.Semantics
public import DiskCovering.Energy.Harmonic.HarmonicRawPolynomial
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-!
Actual N11 finite checker for c=1/6, kappa=2.

SixthSound11 supplies a proof-body adapter from checkSixth11 to the patched
ProposalDomainBounds. No such continuous property
is a field here. The default raw binding uses exact integer common
denominators, with the rational version retained as a semantic reference.

The raw binding is deliberately explicit and may be optimized for runtime
after correctness is established. All rational coefficients are computed
from the existing actual Witness11 via CandidateSemantics11. No caller
supplies a different graph, radius, weight or response object.
-/

namespace DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11

open scoped BigOperators
open DiskCovering.N11.Lower.Candidate.CandidateSemantics11
open Exact.Interval

abbrev Mode := Fin 703
abbrev RodMode := Fin 37
abbrev PairSlot := Fin 45
abbrev TrigSlot := Fin 23
abbrev Raw := Energy.Harmonic.HarmonicFourier.RawMode 9

structure Certificate where
  frequency : Vector (Vector ℤ 9) 703
  coefficient : Vector ℚ 703
  rawMap : Vector Mode 6642
  rodMode : Vector Mode 37
  rodCoefficient : Vector (Vector ℚ 45) 37
  rodPairMap : Vector RodMode 81
  radianArgument : Vector ℚ 23
  cosineRadian : Vector Bounds 23
  sineRadian : Vector Bounds 23
  trigRef : Vector TrigSlot 703
  radiusClass : Vector (Fin 3) 703
  centerShift : Vector (Fin 3) 703
  vertexCode : Vector (Vector ℚ 9) 703
  pairRef : Vector (Vector PairSlot 9) 9
  modeLowerNumerator : Vector (Vector ℤ 703) 45
  gramLower : Vector (Vector (Vector ℚ 8) 8) 45
  gramPivot : Vector (Vector ℚ 8) 45
  rodUpper : Vector (Vector ℚ 45) 9

def frequency (cert : Certificate) (m : Mode) (i : Anchor) : ℤ :=
  (cert.frequency.get m).get i

def pairIndex (p : Anchor × Anchor) : Fin 81 :=
  ⟨p.1.val*9+p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩

def rawIndex : Raw → Fin 6642
  | Sum.inl p => ⟨p.1.val*9+p.2.val,
      by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩
  | Sum.inr p => ⟨81+(p.1.1.val*9+p.1.2.val)*81+p.2.1.val*9+p.2.2.val,
      by
        have h1 := p.1.1.isLt; have h2 := p.1.2.isLt
        have h3 := p.2.1.isLt; have h4 := p.2.2.isLt
        omega⟩

def rawCoefficient : Raw → ℚ
  | Sum.inl p => (2/3) * ∑ e : Edge,
      proposalWeights e*proposalDifference e p.1*proposalDifference e p.2
  | Sum.inr p => ((1/6)/proposalSquaredRadius) * ∑ e : Edge,
      proposalWeights e*proposalDifference e p.1.1*proposalDifference e p.1.2*
        proposalDifference e p.2.1*proposalDifference e p.2.2

def rodPairCoefficient (e : Edge) (p : Anchor × Anchor) : ℚ :=
  proposalDifference e p.1*proposalDifference e p.2

def rawMode (cert : Certificate) (r : Raw) : Mode := cert.rawMap.get (rawIndex r)

def rodPairMode (cert : Certificate) (p : Anchor × Anchor) : RodMode :=
  cert.rodPairMap.get (pairIndex p)

def checkRawBinding (cert : Certificate) : Bool :=
  decide (∀ r : Raw,
    frequency cert (rawMode cert r) = Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) &&
  decide (∀ m : Mode, cert.coefficient.get m =
    ∑ r : Raw, if rawMode cert r = m then rawCoefficient r else 0) &&
  decide (∀ p : Anchor × Anchor,
    frequency cert (cert.rodMode.get (rodPairMode cert p)) =
      Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2)) &&
  decide (∀ m : RodMode, ∀ e : Edge, (cert.rodCoefficient.get m).get e =
    ∑ p : Anchor × Anchor, if rodPairMode cert p = m then rodPairCoefficient e p else 0)

/-- Actual response numerators, including the anchor rows at the same
scale as the free rows. These definitions read Witness11 through the
existing CandidateResponse11.actual; no new response is supplied. -/
def integerResponse (v : Node) (j : Anchor) : ℤ :=
  Fin.addCases (m := 9) (n := 20)
    (fun i => if i = j then DiskCovering.N11.Lower.Candidate.CandidateResponse11.q else 0)
    (fun i => DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.response i j) v

def integerDifference (e : Edge) (i : Anchor) : ℤ :=
  integerResponse (edges e).1 i-integerResponse (edges e).2 i

def rawDenominator : ℤ :=
  6*DiskCovering.N11.Lower.Candidate.CandidateWitness11.target*DiskCovering.N11.Lower.Candidate.CandidateResponse11.q^4

def rodDenominator : ℤ := DiskCovering.N11.Lower.Candidate.CandidateResponse11.q^2

def rawNumerator : Raw → ℤ
  | Sum.inl p => 4*DiskCovering.N11.Lower.Candidate.CandidateWitness11.target*DiskCovering.N11.Lower.Candidate.CandidateResponse11.q *
      ∑ e : Edge, DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights e*
        integerDifference e p.1*integerDifference e p.2
  | Sum.inr p => ∑ e : Edge, DiskCovering.N11.Lower.Candidate.CandidateResponse11.actual.weights e*
      integerDifference e p.1.1*integerDifference e p.1.2*
        integerDifference e p.2.1*integerDifference e p.2.2

def rodPairNumerator (e : Edge) (p : Anchor × Anchor) : ℤ :=
  integerDifference e p.1*integerDifference e p.2

/-- This is the default raw-binding check. All 6642 raw terms are grouped
as integers with one common denominator; only 703 final coefficient
comparisons cross to Q. The rational definition above remains the semantic
specification. SixthRawInteger11 proves the implication to that definition.
-/
def checkRawBindingInt (cert : Certificate) : Bool :=
  decide (∀ r : Raw,
    frequency cert (rawMode cert r) = Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.rawFrequency r)) &&
  decide (∀ m : Mode, cert.coefficient.get m*(rawDenominator : ℚ) =
    ((∑ r : Raw, if rawMode cert r = m then rawNumerator r else 0 : ℤ) : ℚ)) &&
  decide (∀ p : Anchor × Anchor,
    frequency cert (cert.rodMode.get (rodPairMode cert p)) =
      Energy.Harmonic.HarmonicFourier.canonical (Energy.Harmonic.HarmonicFourier.pairFrequency p.1 p.2)) &&
  decide (∀ m : RodMode, ∀ e : Edge,
    (cert.rodCoefficient.get m).get e*(rodDenominator : ℚ) =
      ((∑ p : Anchor × Anchor,
        if rodPairMode cert p = m then rodPairNumerator e p else 0 : ℤ) : ℚ))

def piLower : ℚ := 314159265358979323846 / 10^20
def piUpper : ℚ := 314159265358979323847 / 10^20
def coefficientScale : ℚ := 10^12
def gamma : ℚ := 1/10000
def rodMargin : ℚ := 1/1000

def centerTwice (cert : Certificate) (m : Mode) : ℤ :=
  -((cert.centerShift.get m).val : ℤ)

def paritySign (cert : Certificate) (m : Mode) : ℚ :=
  if (cert.centerShift.get m).val = 1 then -1 else 1

def tail (cert : Certificate) (m : Mode) (i : Anchor) : ℤ :=
  ∑ j : Anchor, if i.val < j.val then frequency cert m j else 0

def residue (cert : Certificate) (m : Mode) : ℚ :=
  DiskCovering.N11.Lower.Candidate.CandidateInput.gapCap *
    ((∑ j : Anchor, (frequency cert m j : ℚ)*(j.val : ℚ)) -
      9*(centerTwice cert m : ℚ)/2)

def radiusBounds (cert : Certificate) (m : Mode) : Bounds :=
  ⟨((cert.radiusClass.get m).val : ℚ)*(9*DiskCovering.N11.Lower.Candidate.CandidateInput.gapCap-2*piUpper)/2,
   ((cert.radiusClass.get m).val : ℚ)*(9*DiskCovering.N11.Lower.Candidate.CandidateInput.gapCap-2*piLower)/2⟩

def cosineBounds (cert : Certificate) (m : Mode) : Bounds :=
  scaleBounds (cert.cosineRadian.get (cert.trigRef.get m)) (paritySign cert m)

def sineBounds (cert : Certificate) (m : Mode) : Bounds :=
  scaleBounds (cert.sineRadian.get (cert.trigRef.get m)) (paritySign cert m)

def code (cert : Certificate) (m : Mode) (i : Anchor) : ℚ :=
  (cert.vertexCode.get m).get i

def checkTrig (cert : Certificate) : Bool :=
  decide (∀ k : TrigSlot,
    Exact.Interval.RationalTrig.checkCosRadian (cert.radianArgument.get k)
      (cert.cosineRadian.get k).lo (cert.cosineRadian.get k).hi = true ∧
    Exact.Interval.RationalTrig.checkSinRadian (cert.radianArgument.get k)
      (cert.sineRadian.get k).lo (cert.sineRadian.get k).hi = true)

/-- The midpoint/radius data need not be produced by a min/max algorithm.
Pointwise tail identities and code bounds are precisely the needed facts. -/
def checkPhase (cert : Certificate) : Bool :=
  decide (∀ m : Mode,
    (∑ i : Anchor, frequency cert m i) = 0 ∧
    residue cert m = cert.radianArgument.get (cert.trigRef.get m) ∧
    0 ≤ (radiusBounds cert m).lo ∧
    ∀ i : Anchor, |code cert m i| ≤ 1 ∧
      ((cert.radiusClass.get m).val : ℚ)*code cert m i =
        (centerTwice cert m : ℚ)-2*(tail cert m i : ℚ))

def quadraticBounds (cert : Certificate) (m : Mode) (i j : Anchor) : Bounds :=
  let R := radiusBounds cert m
  let R2 := nonnegativePowBounds R 2
  let R4 := nonnegativePowBounds R 4
  let z1 := scaleBounds R ((code cert m i+code cert m j)/2)
  let z2 := scaleBounds R2 (code cert m i*code cert m j)
  let even := addBounds (subBounds (pointBounds 1) (scaleBounds R4 (1/192)))
    (mulBounds (addBounds (pointBounds (-1/2)) (scaleBounds R2 (1/24))) z2)
  let odd := mulBounds (subBounds (pointBounds 1) (scaleBounds R2 (1/8))) z1
  subBounds (mulBounds (cosineBounds cert m) even) (mulBounds (sineBounds cert m) odd)

def quadraticError (cert : Certificate) (m : Mode) : ℚ :=
  let R := (radiusBounds cert m).hi
  absUpper (sineBounds cert m)*R^3/24 + absUpper (cosineBounds cert m)*R^4/192 + R^5/120

def modeLower (cert : Certificate) (p : PairSlot) (m : Mode) : ℚ :=
  (((cert.modeLowerNumerator.get p).get m : ℤ) : ℚ)/coefficientScale

/-- Ordered pairs are checked directly; 81 references reuse only 45 rows.
No coverage or multiplicity theorem for unordered pairs is needed. -/
def checkModeLowers (cert : Certificate) : Bool :=
  decide (∀ i j : Anchor, ∀ m : Mode,
    modeLower cert ((cert.pairRef.get i).get j) m ≤
      (scaleBounds (quadraticBounds cert m i j) (-cert.coefficient.get m)).lo -
        |cert.coefficient.get m| * quadraticError cert m)

def lowerMatrix (cert : Certificate) (p : PairSlot) (u v : Fin 8) : ℚ :=
  ∑ m : Mode, modeLower cert p m*(frequency cert m u.succ : ℚ)*(frequency cert m v.succ : ℚ)

def gram (cert : Certificate) (p : PairSlot) : Energy.Graph.GramDomination.Certificate 8 8 where
  factor := fun k u => ((cert.gramLower.get p).get u).get k
  pivot := fun k => (cert.gramPivot.get p).get k

def checkGrams (cert : Certificate) : Bool :=
  decide (∀ p : PairSlot, Energy.Graph.GramDomination.check
    (fun u v => lowerMatrix cert p u v - if u = v then gamma else 0) (gram cert p) = true)

def affineBounds (cert : Certificate) (m : Mode) (i : Anchor) : Bounds :=
  subBounds (cosineBounds cert m)
    (mulBounds (sineBounds cert m) (scaleBounds (radiusBounds cert m) (code cert m i)))

def rodVertexUpper (cert : Certificate) (e : Edge) (i : Anchor) : ℚ :=
  ∑ k : RodMode,
    let m := cert.rodMode.get k
    let a := (cert.rodCoefficient.get k).get e
    (scaleBounds (affineBounds cert m i) a).hi + |a| * (radiusBounds cert m).hi^2/2

def checkRods (cert : Certificate) : Bool :=
  decide (∀ i : Anchor, ∀ e : Edge,
    rodVertexUpper cert e i ≤ (cert.rodUpper.get i).get e ∧
    (cert.rodUpper.get i).get e ≤ 2*proposalSquaredRadius-rodMargin)

def checkParameters : Bool :=
  decide (DiskCovering.N11.Lower.Candidate.CandidateInput.varianceCoefficient = 1/6 ∧
    DiskCovering.N11.Lower.Candidate.CandidateInput.rodSquaredFactor = 2 ∧
    DiskCovering.N11.Lower.Candidate.CandidateInput.gapCap = 19489/25000 ∧
    DiskCovering.N11.Lower.Candidate.CandidateInput.hessianLowerBound = 1/20000 ∧
    (1/8 : ℚ) < proposalSquaredRadius)

def checkSixth11 (cert : Certificate) : Bool :=
  checkParameters && checkRawBindingInt cert && checkTrig cert && checkPhase cert &&
    checkModeLowers cert && checkGrams cert && checkRods cert

end DiskCovering.N11.Lower.Candidate.CandidateSixthSchema11
