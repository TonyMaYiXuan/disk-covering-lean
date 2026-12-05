module

public import DiskCovering.N22.Lower.Candidate.JointSchur
public import DiskCovering.N22.Lower.Candidate.JointGram
public import DiskCovering.Exact.Interval.IntervalArithmetic
import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Basic
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Energy.Graph.GramDomination
meta import DiskCovering.Energy.Graph.GraphEnergy
meta import DiskCovering.Energy.Graph.GraphSchurElimination
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Normalization
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.Projection
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.Geometry.Circle.CircleIntersection
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Rod.MeshCertificate
meta import DiskCovering.Geometry.Rod.Triangulation
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Cells
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.RegularWheelUpper
meta import DiskCovering.N22.Configuration
meta import DiskCovering.N22.Lower.Candidate.BivariatePolynomial
meta import DiskCovering.N22.Lower.Candidate.JointAlgebra
meta import DiskCovering.N22.Lower.Candidate.JointForceCertificate
meta import DiskCovering.N22.Lower.Candidate.JointGram
meta import DiskCovering.N22.Lower.Candidate.JointNetwork
meta import DiskCovering.N22.Lower.Candidate.JointSchur
meta import DiskCovering.N22.Lower.Candidate.JointStress
meta import DiskCovering.N22.Lower.Energy.CosineIntegralRemainder
meta import DiskCovering.N22.Root.Radius
meta import DiskCovering.N22.Upper.Collar
meta import DiskCovering.N22.Upper.Coverage
meta import DiskCovering.N22.Upper.Midpoint
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-!
The missing semantic binding between the actual symbolic network and Gram's
rational conductance input.  The checker performs all 50 Schur pivots on the
actual 64 vertices. Every arithmetic operation has an interval soundness
proof.  Rounding is outward at the rational scale 10^40 and is proved from
floor/ceiling; no external interval computation is trusted.

The checker only bounds the exact response. JointSchur retains that exact
response in the energy constant and in the first derivative.
-/

namespace DiskCovering.N22.Candidate.Joint.Intervals
open scoped BigOperators
open DiskCovering.Interval

def scale : ℚ := 10^40

def rounded (a : Bounds) : Bounds :=
  ⟨(Int.floor (a.lo*scale):ℚ)/scale,(Int.ceil (a.hi*scale):ℚ)/scale⟩

theorem rounded_subset (a : Bounds) : CheckSubset a (rounded a) := by
  have hs : (0:ℚ)<scale := by norm_num [scale]
  constructor
  · exact (div_le_iff₀ hs).mpr (Int.floor_le (a.lo*scale))
  · exact (le_div_iff₀ hs).mpr (Int.le_ceil (a.hi*scale))

theorem rounded_contains {a : Bounds} {y : ℝ} (hy : Contains a y) :
    Contains (rounded a) y := subset (rounded_subset a) hy

def inverse (a : Bounds) : Bounds := ⟨a.hi⁻¹,a.lo⁻¹⟩

theorem inverse_contains {a : Bounds} {y : ℝ} (ha : 0<a.lo) (hy : Contains a y) :
    Contains (inverse a) y⁻¹ :=
  inv ⟨Or.inl ha,le_rfl,le_rfl⟩ hy

def times (a b : Bounds) : Bounds := rounded (mulBounds a b)
def divide (a b : Bounds) : Bounds := rounded (mulBounds a (inverse b))

theorem times_contains {a b : Bounds} {y z : ℝ} (hy : Contains a y) (hz : Contains b z) :
    Contains (times a b) (y*z) := rounded_contains (mulBounds_contains hy hz)

theorem divide_contains {a b : Bounds} {y z : ℝ} (hb : 0<b.lo)
    (hy : Contains a y) (hz : Contains b z) : Contains (divide a b) (y/z) := by
  simpa only [divide,div_eq_mul_inv] using
    rounded_contains (mulBounds_contains hy (inverse_contains hb hz))

def sumBounds {ι : Type*} [Fintype ι] (a : ι → Bounds) : Bounds :=
  ⟨∑ i,(a i).lo,∑ i,(a i).hi⟩

theorem sumBounds_contains {ι : Type*} [Fintype ι]
    (a : ι → Bounds) (y : ι → ℝ) (hy : ∀ i,Contains (a i) (y i)) :
    Contains (sumBounds a) (∑ i,y i) := by
  constructor
  · change ((∑ i,(a i).lo:ℚ):ℝ) ≤ ∑ i,y i
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => (hy i).1)
  · change (∑ i,y i) ≤ ((∑ i,(a i).hi:ℚ):ℝ)
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => (hy i).2)

def cosine : Bounds := ⟨cosineLo,cosineHi⟩
def square : Bounds := mulBounds cosine cosine
def fourX : Bounds := mulBounds (pointBounds 4) square
def twoX : Bounds := mulBounds (pointBounds 2) square
def aBounds : Bounds := inverse fourX
def bBounds : Bounds := subBounds (pointBounds 1) (mulBounds (pointBounds 2) aBounds)
def t₀Bounds : Bounds := mulBounds
  (subBounds fourX (pointBounds 3))
  (subBounds (mulBounds (pointBounds 12) square) (pointBounds 2))
def t₁Bounds : Bounds := subBounds
  (addBounds (mulBounds (pointBounds (-16)) (mulBounds square square))
    (mulBounds (pointBounds 20) square)) (pointBounds 2)
def t₂Bounds : Bounds := mulBounds fourX (subBounds fourX (pointBounds 3))
def mBounds : Bounds := subBounds (pointBounds 2) (inverse twoX)

theorem square_contains : Contains square x := by
  have hc : Contains cosine cosHalf := cosine_bounds
  simpa only [square,x,pow_two] using mulBounds_contains hc hc

theorem fourX_contains : Contains fourX (4*x) :=
  mulBounds_contains (pointBounds_contains 4) square_contains

theorem twoX_contains : Contains twoX (2*x) :=
  mulBounds_contains (pointBounds_contains 2) square_contains

theorem denominator_checks : 0<fourX.lo ∧ 0<twoX.lo := by decide +kernel

theorem a_contains : Contains aBounds a := by
  simpa [a,one_div,aBounds] using inverse_contains denominator_checks.1 fourX_contains

private theorem one_contains : Contains (pointBounds 1) (1 : ℝ) := by
  simpa only [Rat.cast_one] using pointBounds_contains 1

private theorem zero_contains : Contains (pointBounds 0) (0 : ℝ) := by
  simpa only [Rat.cast_zero] using pointBounds_contains 0

theorem b_contains : Contains bBounds b :=
  subBounds_contains one_contains (mulBounds_contains (pointBounds_contains 2) a_contains)

theorem t₀_contains : Contains t₀Bounds t₀ :=
  mulBounds_contains (subBounds_contains fourX_contains (pointBounds_contains 3))
    (subBounds_contains (mulBounds_contains (pointBounds_contains 12) square_contains)
      (pointBounds_contains 2))

theorem t₁_contains : Contains t₁Bounds t₁ := by
  have h := subBounds_contains
    (addBounds_contains (mulBounds_contains (pointBounds_contains (-16))
      (mulBounds_contains square_contains square_contains))
      (mulBounds_contains (pointBounds_contains 20) square_contains))
    (pointBounds_contains 2)
  simpa only [t₁Bounds,t₁,pow_two,Rat.cast_neg,Rat.cast_ofNat] using h

theorem t₂_contains : Contains t₂Bounds t₂ :=
  mulBounds_contains fourX_contains (subBounds_contains fourX_contains (pointBounds_contains 3))

theorem m_contains : Contains mBounds wM := by
  simpa [mBounds,wM,one_div] using subBounds_contains (pointBounds_contains 2)
    (inverse_contains denominator_checks.2 twoX_contains)

def rodBounds : Rod → Bounds
  | Sum.inl (f,k) => rounded (mulBounds
      ((![t₀Bounds,t₁Bounds,t₂Bounds,t₂Bounds] : Fin 4 → Bounds) (faceKind f))
      ((![![bBounds,aBounds,aBounds],![aBounds,bBounds,aBounds],
        ![bBounds,aBounds,aBounds],![bBounds,aBounds,aBounds]] : Fin 4 → Fin 3 → Bounds)
          (faceKind f) k))
  | Sum.inr (e,k) => rounded
      (if e.val%2=0 then (![pointBounds 1,mBounds] : Fin 2 → Bounds) k
       else (![mBounds,pointBounds 1] : Fin 2 → Bounds) k)

theorem rodBounds_contains (e : Rod) : Contains (rodBounds e) (weight e) := by
  rcases e with ⟨f,k⟩ | ⟨e,k⟩
  · have h (q : Fin 4) (k : Fin 3) :
        Contains (mulBounds
          ((![t₀Bounds,t₁Bounds,t₂Bounds,t₂Bounds] : Fin 4 → Bounds) q)
          ((![![bBounds,aBounds,aBounds],![aBounds,bBounds,aBounds],
            ![bBounds,aBounds,aBounds],![bBounds,aBounds,aBounds]] : Fin 4 → Fin 3 → Bounds) q k))
          ((![t₀,t₁,t₂,t₂] : Fin 4 → ℝ) q *
            (![![b,a,a],![a,b,a],![b,a,a],![b,a,a]] : Fin 4 → Fin 3 → ℝ) q k) := by
      fin_cases q <;> fin_cases k <;> first
        | exact mulBounds_contains t₀_contains a_contains
        | exact mulBounds_contains t₀_contains b_contains
        | exact mulBounds_contains t₁_contains a_contains
        | exact mulBounds_contains t₁_contains b_contains
        | exact mulBounds_contains t₂_contains a_contains
        | exact mulBounds_contains t₂_contains b_contains
    exact rounded_contains (h (faceKind f) k)
  · change Contains (rounded _) (anchorWeight e k)
    apply rounded_contains
    unfold anchorWeight
    split_ifs <;> fin_cases k <;> first | exact one_contains | exact m_contains

abbrev Network := Vertex → Vertex → Bounds

def initial : Network := fun i j => sumBounds (fun e : Rod =>
  if (endpoints e).1≠(endpoints e).2 then addBounds
    (if (endpoints e).1=i ∧ (endpoints e).2=j then rodBounds e else pointBounds 0)
    (if (endpoints e).1=j ∧ (endpoints e).2=i then rodBounds e else pointBounds 0)
  else pointBounds 0)

theorem initial_contains (i j : Vertex) : Contains (initial i j) (Schur.network i j) := by
  unfold initial Schur.network edgeNetwork
  apply sumBounds_contains
  intro e
  split_ifs <;> first
    | exact addBounds_contains (rodBounds_contains e) (rodBounds_contains e)
    | exact addBounds_contains (rodBounds_contains e) zero_contains
    | exact addBounds_contains zero_contains (rodBounds_contains e)
    | exact addBounds_contains zero_contains zero_contains
    | exact zero_contains

def enumerate (i : Fin 64) : Vertex :=
  if h : i.val<22 then Sum.inl ⟨i.val,h⟩
  else if h' : i.val<50 then Sum.inr (Sum.inl ⟨i.val-22,by omega⟩)
  else Sum.inr (Sum.inr ⟨i.val-50,by have := i.isLt; omega⟩)

theorem enumerate_number : ∀ v : Vertex,enumerate (Polynomial.vertexNumber v)=v := by
  decide +kernel

def materialize (W : Network) : Network :=
  let rows := Array.ofFn (fun i : Fin 64 => Array.ofFn (fun j : Fin 64 =>
    W (enumerate i) (enumerate j)))
  fun i j =>
    (rows[(Polynomial.vertexNumber i).val]'(by
      simp [rows]))[
        (Polynomial.vertexNumber j).val]'(by
          simp [rows])

theorem materialize_eq (W : Network) : materialize W=W := by
  funext i j
  simp [materialize,enumerate_number]

def total (W : Network) (p : Vertex) : Bounds := sumBounds (W p)

def eliminate (W : Network) (p : Vertex) : Network :=
  let pivotSum := total W p
  materialize (fun i j =>
    if i=p ∨ j=p ∨ i=j then pointBounds 0
    else addBounds (W i j) (divide (times (W i p) (W p j)) pivotSum))

def run (W : Network) : List Vertex → Option Network
  | [] => some W
  | p::ps => if 0<(total W p).lo then run (eliminate W p) ps else none

theorem eliminate_contains (W : Network) (R : Vertex → Vertex → ℝ) (p : Vertex)
    (hW : ∀ i j,Contains (W i j) (R i j)) (hp : 0<(total W p).lo) :
    ∀ i j,Contains (eliminate W p i j) (Energy.schurEliminate R p i j) := by
  intro i j
  rw [eliminate,materialize_eq]
  unfold Energy.schurEliminate
  split_ifs
  · exact zero_contains
  · exact addBounds_contains (hW i j)
      (divide_contains hp (times_contains (hW i p) (hW p j))
        (sumBounds_contains (W p) (R p) (hW p)))

theorem run_contains (ps : List Vertex) (W : Network) (R : Vertex → Vertex → ℝ)
    (output : Network) (hW : ∀ i j,Contains (W i j) (R i j))
    (hrun : run W ps=some output) :
    ∀ i j,Contains (output i j) (Schur.run R ps i j) := by
  induction ps generalizing W R with
  | nil =>
      simp only [run,Option.some.injEq] at hrun
      subst output
      exact hW
  | cons p ps ih =>
      by_cases hp : 0<(total W p).lo
      · have htail : run (eliminate W p) ps=some output := by simpa [run,hp] using hrun
        exact ih _ _ (eliminate_contains W R p hW hp) htail
      · simp [run,hp] at hrun

-- Recompile the existing function vectors with the proved FastFin lookup.
private def conductanceLoAt : Fin 14 → Fin 14 → ℚ := compiledBody% Gram.conductanceLo
@[local csimp] private theorem conductanceLoAt_eq : Gram.conductanceLo = conductanceLoAt := rfl

private def conductanceHiAt : Fin 14 → Fin 14 → ℚ := compiledBody% Gram.conductanceHi
@[local csimp] private theorem conductanceHiAt_eq : Gram.conductanceHi = conductanceHiAt := rfl

def checkOutput : Option Network → Bool
  | none => false
  | some output => (List.finRange 14).all fun i =>
    (List.finRange 14).all fun j =>
      decide (CheckSubset (output (anchorVertex i) (anchorVertex j))
        ⟨Gram.conductanceLo i j,Gram.conductanceHi i j⟩)

def check : Bool := checkOutput (run initial Schur.pivots)

private abbrev Matrix := FiniteTable.FiniteMatrix Bounds 64 64

private def Matrix.network (table : Matrix) : Network :=
  fun i j => table.get (Polynomial.vertexNumber i) (Polynomial.vertexNumber j)

private def tabulate (W : Network) : Matrix :=
  FiniteTable.materialize fun i j => W (enumerate i) (enumerate j)

private theorem tabulate_network (W : Network) : (tabulate W).network = W := by
  funext i j
  simp only [tabulate, Matrix.network, FiniteTable.materialize_get, enumerate_number]

/-- Evaluate each Schur step into a first-order table before the next pivot. -/
private def eliminateMatrix (table : Matrix) (p : Vertex) (degree : Bounds) : Matrix :=
  let W := table.network
  tabulate fun i j =>
    if i = p ∨ j = p ∨ i = j then pointBounds 0
    else addBounds (W i j) (divide (times (W i p) (W p j)) degree)

private theorem eliminateMatrix_network (table : Matrix) (p : Vertex) :
    (eliminateMatrix table p (total table.network p)).network = eliminate table.network p := by
  unfold eliminateMatrix eliminate
  rw [tabulate_network, materialize_eq]

private def runMatrix (table : Matrix) : List Vertex → Option Matrix
  | [] => some table
  | p :: ps =>
      let degree := total table.network p
      if 0 < degree.lo then runMatrix (eliminateMatrix table p degree) ps else none

private theorem runMatrix_network (table : Matrix) (pivots : List Vertex) :
    (runMatrix table pivots).map Matrix.network = run table.network pivots := by
  induction pivots generalizing table with
  | nil => rfl
  | cons p ps ih =>
      simp only [runMatrix, run]
      split_ifs
      · rw [ih, eliminateMatrix_network]
      · rfl

private def rodInfo (e : Rod) : (Vertex × Vertex) × Bounds := (endpoints e, rodBounds e)

private def faceRods : FiniteTable.FiniteMatrix ((Vertex × Vertex) × Bounds) 28 3 :=
  FiniteTable.materialize fun f k => rodInfo (.inl (f,k))

private def anchorRods : FiniteTable.FiniteMatrix ((Vertex × Vertex) × Bounds) 14 2 :=
  FiniteTable.materialize fun e k => rodInfo (.inr (e,k))

private def initialFrom (getRod : Rod → (Vertex × Vertex) × Bounds) : Network := fun i j =>
  sumBounds fun e =>
    let ((src, dst), w) := getRod e
    if src ≠ dst then addBounds
      (if src = i ∧ dst = j then w else pointBounds 0)
      (if src = j ∧ dst = i then w else pointBounds 0)
    else pointBounds 0

-- Compute each rod's endpoints and rounded bounds before assembling the matrix.
private def initialMatrix : Matrix :=
  let faces := faceRods
  let anchors := anchorRods
  tabulate (initialFrom fun
    | .inl (f,k) => faces.get f k
    | .inr (e,k) => anchors.get e k)

private theorem initialMatrix_network : initialMatrix.network = initial := by
  simp only [initialMatrix, tabulate_network, faceRods, anchorRods, FiniteTable.materialize_get]
  have h : (fun
      | Sum.inl (f,k) => rodInfo (.inl (f,k))
      | Sum.inr (e,k) => rodInfo (.inr (e,k))) = rodInfo := by
    funext e
    rcases e with ⟨f,k⟩ | ⟨e,k⟩ <;> rfl
  rw [h]
  rfl

private def checkMatrix : Bool :=
  checkOutput ((runMatrix initialMatrix Schur.pivots).map Matrix.network)

@[local csimp] private theorem check_eq_matrix : check = checkMatrix := by
  simp only [check, checkMatrix, runMatrix_network, initialMatrix_network]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_true : check=true := by native_decide

private theorem checkOutput_sound (output : Network) (hc : checkOutput (some output) = true) :
    ∀ i j : Fin 14, CheckSubset (output (anchorVertex i) (anchorVertex j))
      ⟨Gram.conductanceLo i j,Gram.conductanceHi i j⟩ := by
  intro i j
  rw [checkOutput] at hc
  have hi := List.all_eq_true.mp hc i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_finRange j))

/-- Actual conductance enclosure, with no real-matrix hypothesis. -/
theorem boundary_contains (i j : Fin 14) :
    (Gram.conductanceLo i j:ℝ) ≤ Schur.boundary i j ∧
      Schur.boundary i j ≤ (Gram.conductanceHi i j:ℝ) := by
  have finish (result : Option Network) (hr : run initial Schur.pivots = result)
      (hcheck : checkOutput result = true) :
      (Gram.conductanceLo i j : ℝ) ≤ Schur.boundary i j ∧
        Schur.boundary i j ≤ (Gram.conductanceHi i j : ℝ) := by
    cases result with
    | none =>
      change false = true at hcheck
      contradiction
    | some output =>
      exact subset (checkOutput_sound output hcheck i j)
        (run_contains Schur.pivots initial Schur.network output initial_contains hr
          (anchorVertex i) (anchorVertex j))
  exact finish (run initial Schur.pivots) rfl check_true

end DiskCovering.N22.Candidate.Joint.Intervals
