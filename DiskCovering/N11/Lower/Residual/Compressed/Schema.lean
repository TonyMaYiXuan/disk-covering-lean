module

public import DiskCovering.N11.Lower.Residual.Geometry
public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.N11.Lower.Energy.CappedPolynomial
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.N11.Lower.Residual.Compressed.FlatPolynomial

@[expose] public section

/-!
Actual finite residual certificate schema. There are 21 ordinary patterns on
Fin 9, 17 ordinary patterns on Fin 10, and one wheel on Fin 10. Every graph
has Fin 31 nodes. No continuous analytic assertion is certificate data.
-/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open scoped BigOperators
open Exact.Interval
open MvPolynomial

abbrev Node := Fin 31
abbrev Poly (B : ℕ) := DiskCovering.N11.Lower.Energy.CappedPolynomial.Poly B

def cap : ℚ := DiskCovering.Energy.Analytic.GapSimplex.gapCap
def target : ℚ := 1443877286317993/10^16
def margin : ℚ := 1/2500
def threshold : ℚ := target+margin

def radiusBounds (B : ℕ) : Bounds :=
  ⟨((B : ℚ)*cap-2*DiskCovering.Energy.Analytic.GapSimplex.piUpper)/2,
   ((B : ℚ)*cap-2*DiskCovering.Energy.Analytic.GapSimplex.piLower)/2⟩

def coordinateCap (B : ℕ) : ℚ :=
  cap/((B : ℚ)*cap-2*DiskCovering.Energy.Analytic.GapSimplex.piUpper)

/-! Each graph is checked over one common integer scale.  The JSON input
stores exact fractions, so the exporter chooses `scale` divisible by every
weight denominator, twice every conductance denominator, and every Gram
product denominator.  The runtime checker then uses integer arithmetic only. -/
structure GraphIntegerData (edgeCount B rank : ℕ) where
  scale : ℕ
  weightNumerator : Fin edgeCount → ℤ
  /-- This is `conductance / 2 * scale`, so no division occurs in the check. -/
  anchorNumerator : Fin B → Fin B → ℤ
  factorNumerator : Fin rank → Node → ℤ
  factorDenominator : Fin rank → ℕ
  pivotNumerator : Fin rank → ℤ
  pivotDenominator : Fin rank → ℕ
  gramScale : Fin rank → ℕ
  /-- Per-node bit arrays for nonzero factor coordinates, checked entrywise
  against `factorNumerator` before they are used by the sparse Gram checker. -/
  factorSupportBits : Node → Array Bool

/-- Conductance is stored only in the strict upper triangle. It is the D
in sum D_ij (1-cos(theta_j-theta_i)), hence the anchor matrix uses D/2. -/
structure GraphCertificate (B : ℕ) where
  edgeCount : ℕ
  edges : Fin edgeCount → Node × Node
  rank : ℕ
  integerData : GraphIntegerData edgeCount B rank

namespace GraphCertificate

def weight {B : ℕ} (g : GraphCertificate B) (e : Fin g.edgeCount) : ℚ :=
  (g.integerData.weightNumerator e : ℚ) / g.integerData.scale

def conductance {B : ℕ} (g : GraphCertificate B) (a b : Fin B) : ℚ :=
  2 * (g.integerData.anchorNumerator a b : ℚ) / g.integerData.scale

def gram {B : ℕ} (g : GraphCertificate B) : DiskCovering.Energy.Graph.GramDomination.Certificate 31 g.rank where
  factor k i := (g.integerData.factorNumerator k i : ℚ) /
    g.integerData.factorDenominator k
  pivot k := (g.integerData.pivotNumerator k : ℚ) /
    g.integerData.pivotDenominator k

end GraphCertificate

/-- The same sparse positive edges may bind to different complete face lists.
This is precisely the sharing used for the thirteen old slots 4 through 16. -/
def checkBinding {B : ℕ} (c : DiskCovering.N11.Lower.Residual.ResidualGeometry.CaseData)
    (g : GraphCertificate B) : Bool :=
  decide (c.boundaryCount = B ∧ DiskCovering.N11.Lower.Residual.ResidualGeometry.nodeCount c = 31) &&
  decide (∀ e, ((g.edges e).1.val,(g.edges e).2.val) ∈
    DiskCovering.N11.Lower.Residual.ResidualGeometry.completeEdges c)

def incidence {B : ℕ} (g : GraphCertificate B)
    (e : Fin g.edgeCount) (i : Node) : ℚ :=
  (if i = (g.edges e).1 then 1 else 0) -
  (if i = (g.edges e).2 then 1 else 0)

def anchorIncidence {B : ℕ} (a b : Fin B) (i : Node) : ℚ :=
  (if i.val = a.val then 1 else 0) - (if i.val = b.val then 1 else 0)

def graphMatrix {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℚ :=
  ∑ e, g.weight e*incidence g e i*incidence g e j

def anchorMatrix {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℚ :=
  ∑ a, ∑ b, (g.conductance a b/2)*anchorIncidence a b i*anchorIncidence a b j

def integerIncidence {B : ℕ} (g : GraphCertificate B)
    (e : Fin g.edgeCount) (i : Node) : ℤ :=
  (if i = (g.edges e).1 then 1 else 0) -
  (if i = (g.edges e).2 then 1 else 0)

def integerAnchorIncidence {B : ℕ} (a b : Fin B) (i : Node) : ℤ :=
  (if i.val = a.val then 1 else 0) - (if i.val = b.val then 1 else 0)

def scaledGraphMatrix {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℚ :=
  ∑ e, (g.integerData.weightNumerator e : ℚ) *
    (integerIncidence g e i : ℚ) * (integerIncidence g e j : ℚ)

def scaledAnchorMatrix {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℚ :=
  ∑ a, ∑ b, (g.integerData.anchorNumerator a b : ℚ) *
    (integerAnchorIncidence a b i : ℚ) * (integerAnchorIncidence a b j : ℚ)

def scaledGramMatrix {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℚ :=
  ∑ k, (g.integerData.pivotNumerator k : ℚ) *
    (g.integerData.factorNumerator k i : ℚ) *
    (g.integerData.factorNumerator k j : ℚ) * (g.integerData.gramScale k : ℚ)

def scaledGraphMatrixInt {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℤ :=
  ∑ e, g.integerData.weightNumerator e * integerIncidence g e i * integerIncidence g e j

def scaledAnchorMatrixInt {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℤ :=
  ∑ a, ∑ b, g.integerData.anchorNumerator a b *
    integerAnchorIncidence a b i * integerAnchorIncidence a b j

def scaledGramMatrixInt {B : ℕ} (g : GraphCertificate B) (i j : Node) : ℤ :=
  ∑ k, g.integerData.pivotNumerator k * g.integerData.factorNumerator k i *
    g.integerData.factorNumerator k j * (g.integerData.gramScale k : ℤ)

/-- A support bit is read in constant time from the row's compact array. -/
def factorSupportBit {B : ℕ} (g : GraphCertificate B)
    (i : Node) (k : Fin g.rank) : Bool :=
  (g.integerData.factorSupportBits i).getD k.val false

/-- The expected per-node support is computed directly from the dense integer
factor data. -/
def expectedFactorSupportBits {B : ℕ} (g : GraphCertificate B)
    (i : Node) : Array Bool :=
  Array.ofFn fun k : Fin g.rank => g.integerData.factorNumerator k i != 0

/-- Sparse Gram evaluation skips the expensive products whenever either
factor coordinate vanishes. -/
def scaledSparseGramMatrixInt {B : ℕ} (g : GraphCertificate B)
    (i j : Node) : ℤ :=
  ∑ k, if factorSupportBit g i k && factorSupportBit g j k then
    g.integerData.pivotNumerator k * g.integerData.factorNumerator k i *
      g.integerData.factorNumerator k j * (g.integerData.gramScale k : ℤ)
  else 0

/-- The finite matrix identity is evaluated over a dense 31-by-31 array.
The generated integer vectors use constant-time array indexing, so native
evaluation does not repeatedly traverse list-backed `Fin` functions. -/
def scaledMatrixResidualArray {B : ℕ} (g : GraphCertificate B) : Array (Array ℤ) :=
  Array.ofFn fun i : Node => Array.ofFn fun j : Node =>
    scaledGraphMatrixInt g i j - scaledAnchorMatrixInt g i j -
      scaledSparseGramMatrixInt g i j

def zeroMatrixArray : Array (Array ℤ) :=
  Array.replicate 31 (Array.replicate 31 0)

def checkScaledMatrixFast {B : ℕ} (g : GraphCertificate B) : Bool :=
  decide (scaledMatrixResidualArray g = zeroMatrixArray)

theorem scaledSparseGramMatrixInt_eq {B : ℕ} (g : GraphCertificate B)
    (hSupport : ∀ i, g.integerData.factorSupportBits i = expectedFactorSupportBits g i)
    (i j : Node) :
    scaledSparseGramMatrixInt g i j = scaledGramMatrixInt g i j := by
  classical
  unfold scaledSparseGramMatrixInt scaledGramMatrixInt
  apply Finset.sum_congr rfl
  intro k hk
  have hsi : factorSupportBit g i k = (g.integerData.factorNumerator k i != 0) := by
    simp [factorSupportBit, hSupport i, expectedFactorSupportBits, k.isLt]
  have hsj : factorSupportBit g j k = (g.integerData.factorNumerator k j != 0) := by
    simp [factorSupportBit, hSupport j, expectedFactorSupportBits, k.isLt]
  rw [hsi, hsj]
  by_cases hi : g.integerData.factorNumerator k i = 0
  · simp [hi]
  · by_cases hj : g.integerData.factorNumerator k j = 0
    · simp [hj]
    · simp [hi, hj]

theorem checkScaledMatrixFast_sound {B : ℕ} (g : GraphCertificate B)
    (hSupport : ∀ i, g.integerData.factorSupportBits i = expectedFactorSupportBits g i)
    (h : checkScaledMatrixFast g = true) :
    ∀ i j, scaledGraphMatrixInt g i j - scaledAnchorMatrixInt g i j =
      scaledGramMatrixInt g i j := by
  intro i j
  unfold checkScaledMatrixFast at h
  have harrays : scaledMatrixResidualArray g = zeroMatrixArray := of_decide_eq_true h
  have hentry := congrArg (fun a : Array (Array ℤ) =>
      (a.getD i.val (Array.replicate 31 0)).getD j.val 0) harrays
  have hresidual : scaledGraphMatrixInt g i j - scaledAnchorMatrixInt g i j -
      scaledSparseGramMatrixInt g i j = 0 := by
    simpa [scaledMatrixResidualArray, zeroMatrixArray, Array.getD,
      Array.size_ofFn, i.isLt, j.isLt, Array.getElem_ofFn] using hentry
  rw [scaledSparseGramMatrixInt_eq g hSupport i j] at hresidual
  omega

theorem scaledGraphMatrixInt_cast {B : ℕ} (g : GraphCertificate B) (i j : Node) :
    (scaledGraphMatrixInt g i j : ℚ) = scaledGraphMatrix g i j := by
  unfold scaledGraphMatrixInt scaledGraphMatrix
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp [integerIncidence, Int.cast_sub]

theorem scaledAnchorMatrixInt_cast {B : ℕ} (g : GraphCertificate B) (i j : Node) :
    (scaledAnchorMatrixInt g i j : ℚ) = scaledAnchorMatrix g i j := by
  unfold scaledAnchorMatrixInt scaledAnchorMatrix
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp [integerAnchorIncidence, Int.cast_sub]

theorem scaledGramMatrixInt_cast {B : ℕ} (g : GraphCertificate B) (i j : Node) :
    (scaledGramMatrixInt g i j : ℚ) = scaledGramMatrix g i j := by
  unfold scaledGramMatrixInt scaledGramMatrix
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Int.cast_mul]

/-- Input weights and anchor conductances are checked as exact common-scale
integers.  Positivity, normalization, and the strict upper-triangle support
are consequently small integer computations. -/
def checkGraphShape {B : ℕ} (g : GraphCertificate B) : Bool :=
  let d := g.integerData
  decide (0 < d.scale) &&
  decide (∀ e, 0 ≤ d.weightNumerator e) &&
  decide (∑ e, d.weightNumerator e = (d.scale : ℤ)) &&
  decide (∀ a b, 0 ≤ d.anchorNumerator a b ∧
    (¬ a.val < b.val → d.anchorNumerator a b = 0)) &&
  decide (∀ k, 0 ≤ d.pivotNumerator k)

/-- The finite matrix identity is evaluated using integers.  The denominator
relations make the stored Gram products exactly the original rational ones. -/
def checkGraphMatrix {B : ℕ} (g : GraphCertificate B) : Bool :=
  let d := g.integerData
  decide (∀ k, 0 < d.factorDenominator k ∧ 0 < d.pivotDenominator k ∧
    d.pivotDenominator k * d.factorDenominator k ^ 2 * d.gramScale k = d.scale) &&
  decide (∀ i, d.factorSupportBits i = expectedFactorSupportBits g i) &&
  checkScaledMatrixFast g

def checkGraph {B : ℕ} (g : GraphCertificate B) : Bool :=
  checkGraphShape g && checkGraphMatrix g

/-- Rational centers are pi + this quantity. The existing, proved 25-term
radian bounds are used directly, with their fixed 10^-21 outward error. -/
def rationalCenter (B distance : ℕ) : ℚ :=
  ((distance : ℚ)-(B : ℚ)/2)*cap

def cosineBounds (B distance : ℕ) : Bounds :=
  let z := Exact.Interval.RationalTrig.cosRadianBounds (rationalCenter B distance)
  negBounds ⟨z.1,z.2⟩

def sineBounds (B distance : ℕ) : Bounds :=
  let z := Exact.Interval.RationalTrig.sinRadianBounds (rationalCenter B distance)
  negBounds ⟨z.1,z.2⟩

def cosineCoefficient (B degree k : ℕ) : Bounds :=
  let R := radiusBounds B
  if degree = 2 then
    if k = 0 then addBounds (pointBounds 1)
      (scaleBounds (nonnegativePowBounds R 4) (-1/192))
    else if k = 2 then addBounds (pointBounds (-1/2))
      (scaleBounds (nonnegativePowBounds R 2) (1/24))
    else pointBounds 0
  else
    if k = 0 then addBounds (pointBounds 1)
      (scaleBounds (nonnegativePowBounds R 6) (-1/23040))
    else if k = 2 then addBounds (pointBounds (-1/2))
      (scaleBounds (nonnegativePowBounds R 4) (1/1280))
    else if k = 4 then addBounds (pointBounds (1/24))
      (scaleBounds (nonnegativePowBounds R 2) (-1/480))
    else pointBounds 0

def sineCoefficient (B degree k : ℕ) : Bounds :=
  let R := radiusBounds B
  if degree = 2 then
    if k = 1 then addBounds (pointBounds 1)
      (scaleBounds (nonnegativePowBounds R 2) (-1/8))
    else pointBounds 0
  else
    if k = 1 then addBounds (pointBounds 1)
      (scaleBounds (nonnegativePowBounds R 4) (-1/384))
    else if k = 3 then addBounds (pointBounds (-1/6))
      (scaleBounds (nonnegativePowBounds R 2) (1/96))
    else pointBounds 0

/-- Average sign product among k distinct positions of a degree-tuple that
contains `negative` minus signs. Its binomial sum is a finite identity. -/
def signMoment (degree negative k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (k+1), (-1 : ℚ)^j * (Nat.choose negative j : ℚ) *
    (Nat.choose (degree-negative) (k-j) : ℚ)) / (Nat.choose degree k : ℚ)

def polarCoefficientBounds (B degree negative : ℕ)
    (coefficient : ℕ → Bounds) : Bounds :=
  (List.finRange (degree+1)).foldl (fun acc k =>
    addBounds acc (mulBounds (coefficient k.val)
      (scaleBounds (nonnegativePowBounds (radiusBounds B) k.val)
        (signMoment degree negative k.val)))) (pointBounds 0)

def errorUpper (B degree distance : ℕ) : ℚ :=
  let R := (radiusBounds B).hi
  let c := absUpper (cosineBounds B distance)
  let s := absUpper (sineBounds B distance)
  if degree = 2 then s*R^3/24+c*R^4/192+R^5/120
  else c*R^6/23040+s*(R^5/1920+R^7/5040)+R^8/40320

def scalarLower (B degree distance negative : ℕ) : ℚ :=
  let cp := polarCoefficientBounds B degree negative (cosineCoefficient B degree)
  let sp := polarCoefficientBounds B degree negative (sineCoefficient B degree)
  (addBounds (pointBounds 1)
    (addBounds (negBounds (mulBounds (cosineBounds B distance) cp))
      (mulBounds (sineBounds B distance) sp))).lo - errorUpper B degree distance

/-- A single downward rational table, shared by all graphs of the same B
and degree. Checking a one-sided inequality avoids all floor semantics. -/
abbrev ScalarTable (B degree : ℕ) := Fin B → Fin (degree+1) → ℚ

def checkScalarTable {B degree : ℕ} (t : ScalarTable B degree) : Bool :=
  decide (∀ d k, t d k ≤ scalarLower B degree d.val k.val) &&
  decide (0 ≤ (radiusBounds B).lo ∧ (radiusBounds B).hi ≤ 1 ∧
    ∀ d : Fin B, |rationalCenter B d.val| ≤ 7)

def negativeCount {B degree : ℕ} (a b : Fin B) (β : Fin degree → Fin B) :
    Fin (degree+1) :=
  ⟨(Finset.univ.filter (fun k => a.val ≤ (β k).val ∧ (β k).val < b.val)).card,
   by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun k : Fin degree => a.val ≤ (β k).val ∧ (β k).val < b.val) Finset.univ)
    simpa using Nat.lt_succ_of_le h⟩

def tupleCoefficient {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) (β : Fin degree → Fin B) : ℚ :=
  ∑ a, ∑ b, if h : a.val < b.val then
    g.conductance a b * t ⟨b.val-a.val, by omega⟩ (negativeCount a b β)
    else 0

/-- Ordered tuples avoid all permutation/multiplicity coverage obligations.
The polynomial ring combines the 10^4 wheel terms into 715 monomials. -/
noncomputable def lowerPolynomial {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) : Poly B :=
  ∑ β : Fin degree → Fin B, C (tupleCoefficient g t β) * ∏ k, X (β k)

structure PolynomialTerm (B : ℕ) where
  weight : ℚ
  factor : FlatPoly B
  cap : Option (Fin B × Fin B)

structure PolynomialCertificate (B : ℕ) where
  termCount : ℕ
  terms : Fin termCount → PolynomialTerm B

structure OrdinaryCertificate (B : ℕ) where
  graph : GraphCertificate B
  polynomial : PolynomialCertificate B

structure Certificate where
  ordinary9 : Fin 21 → OrdinaryCertificate 9
  ordinary10 : Fin 17 → OrdinaryCertificate 10
  wheelGraph : GraphCertificate 10
  wheelPolynomial : PolynomialCertificate 10
  table9 : ScalarTable 9 2
  table10 : ScalarTable 10 2
  wheelTable : ScalarTable 10 4

/-- New slots 0..50 map to the exact old slots 0,4,..53. -/
def activeOldSlot (k : Fin 51) : Fin 54 :=
  if h : k.val = 0 then 0 else ⟨k.val+3, by omega⟩

/-- The ordinary9 pattern of old slots 4..36: the first thirteen use row 0;
then the twenty rows 1..20 correspond to old slots 17..36. -/
def ordinary9Ref (k : Fin 33) : Fin 21 :=
  if h : k.val < 13 then 0 else ⟨k.val-12, by omega⟩

noncomputable def semanticPolynomialTerm {B : ℕ} (t : PolynomialTerm B) :
    DiskCovering.N11.Lower.Energy.CappedPolynomial.Term B where
  weight := t.weight
  factor := flatToMv t.factor
  cap := t.cap

def checkActualGraphs (cert : Certificate) : Bool :=
  decide (∀ k, checkGraph (cert.ordinary9 k).graph = true) &&
  decide (∀ k, checkGraph (cert.ordinary10 k).graph = true) &&
  checkGraph cert.wheelGraph &&
  decide (∀ k : Fin 33, checkBinding
    (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases ⟨k.val+4, by omega⟩)
    (cert.ordinary9 (ordinary9Ref k)).graph = true) &&
  decide (∀ k : Fin 17, checkBinding
    (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases ⟨k.val+37, by omega⟩)
    (cert.ordinary10 k).graph = true) &&
  checkBinding (DiskCovering.N11.Lower.Residual.ResidualGeometry.actualCases 0) cert.wheelGraph

noncomputable def checkPolynomial {B degree : ℕ} (g : GraphCertificate B)
    (t : ScalarTable B degree) (p : PolynomialCertificate B) : Bool :=
  DiskCovering.N11.Lower.Energy.CappedPolynomial.check (coordinateCap B) threshold degree
    (lowerPolynomial g t) (fun k => semanticPolynomialTerm (p.terms k))

noncomputable def checkActualPolynomials (cert : Certificate) : Bool :=
  checkScalarTable cert.table9 && checkScalarTable cert.table10 &&
  checkScalarTable cert.wheelTable &&
  decide (∀ k, checkPolynomial (cert.ordinary9 k).graph cert.table9
    (cert.ordinary9 k).polynomial = true) &&
  decide (∀ k, checkPolynomial (cert.ordinary10 k).graph cert.table10
    (cert.ordinary10 k).polynomial = true) &&
  checkPolynomial cert.wheelGraph cert.wheelTable cert.wheelPolynomial

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
