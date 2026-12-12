module

public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-!
Compact, exact proposals for the harmonic response of a physical source.

The input is the source's literal rational rod network.  Dense rows are
materialized after each elimination step so that evaluation does not build
an exponentially nested matrix-valued function.  The supplied order is
only an execution proposal: zero pivots are skipped and malformed orders
are allowed to produce a rejected proposal.  No invertibility, pivot sign,
spectral claim, or correctness of this algorithm is assumed.

Every use below goes through the existing rational harmonic checker.  It
checks the original normalization, the complete equation A*T+F=0, and the
entire boundary Gram matrix.  Its proved continuous soundness therefore
applies even if the proposal algorithm were changed.  In particular an
isolated zero-price vertex does not force an artificial inverse premise.

-/
namespace DiskCovering.Energy.Harmonic.Exact.HarmonicReplay
open DiskCovering.Energy.Graph (weightedEnergy)

open scoped BigOperators Matrix

abbrev Table := Array (Array ℚ)

def cell (t : Table) (i j : ℕ) : ℚ :=
  ((t[i]?.getD #[])[j]?).getD 0

/-- One exact Gauss--Jordan proposal step. All entries are rational. -/
def pivot (rows cols k : ℕ) (t : Table) : Table :=
  let d := cell t k k
  if d = 0 then t else
  let normalized : Array ℚ := Array.ofFn (n := cols) (fun j => cell t k j.val / d)
  Array.ofFn (n := rows) fun i =>
    if i.val = k then normalized else
    let multiplier := cell t i.val k
    if multiplier = 0 then t[i.val]?.getD #[] else
    Array.ofFn (n := cols) fun j =>
      cell t i.val j.val - multiplier * (normalized[j.val]?.getD 0)

def eliminate (rows cols : ℕ) (order : List ℕ) (t : Table) : Table :=
  order.foldl (fun current k => pivot rows cols k current) t

/-- Row exchange for a general rational minor. Invalid indices merely
produce a proposal that still has to pass its eventual checker. -/
def exchangeRows (rows i j : ℕ) (t : Table) : Table :=
  Array.ofFn (n := rows) fun k =>
    if k.val = i then t[j]?.getD #[] else
    if k.val = j then t[i]?.getD #[] else t[k.val]?.getD #[]

def pivotWithRowChoice (rows cols k : ℕ) (t : Table) : Table :=
  match (List.range rows).find? (fun i => decide (k ≤ i ∧ cell t i k ≠ 0)) with
  | none => t
  | some i => pivot rows cols k (exchangeRows rows k i t)

/-- General indexed square-minor replay, also used by the LP proposal
decoder. This has no convergence or nonsingularity premise. -/
def eliminateWithRowChoice (rows cols : ℕ) (t : Table) : Table :=
  (List.range rows).foldl (fun current k => pivotWithRowChoice rows cols k current) t

/-- A choice of order, useful when faces follow the original centers in
the free indexing. This is not a mathematical assertion about the graph. -/
def faceFirstOrder (centers free : ℕ) : List ℕ :=
  (List.range free).drop centers ++ (List.range free).take centers

def initial {a f e : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ) : Table :=
  let A := DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges weights
  let F := DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges weights
  Array.ofFn (n := f) fun i => Array.ofFn (n := f+a) fun j =>
    Fin.addCases (fun k => A i k) (fun k => -F i k) j

/-- The exact proposed response. Returning zero at an absent array entry
does not discharge a proof obligation: `check` still verifies every row. -/
def response {a f e : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (order : List ℕ) : Matrix (Fin f) (Fin a) ℚ :=
  let result := eliminate f (f+a) order (initial edges weights)
  fun i j => cell result i.val (f+j.val)

def proposedGram {a f e : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (order : List ℕ) : Matrix (Fin a) (Fin a) ℚ :=
  DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram edges weights
    (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse (response edges weights order))

/-- Reuse an exact response supplied in any finite representation. Its
balance and the complete boundary energy are still checked independently. -/
def fromResponse {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (T : Matrix (Fin f) (Fin a) ℚ) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k :=
  let G : Table := Array.ofFn (n := a) fun i => Array.ofFn (n := a) fun j =>
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram edges weights
      (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse T) i j
  { edges := edges
    weights := weights
    response := T
    pairs := pairs
    coefficients := fun p => -cell G (pairs p).1.val (pairs p).2.val }

/-- The finite pair list may include zero coefficients. Completeness is
checked by the full Gram equality, independently of the proposal method. -/
def propose {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k :=
  fromResponse edges weights pairs (response edges weights order)

def check {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ) : Bool :=
  DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check (propose edges weights pairs order)

/-- A successful replay yields the literal exact harmonic equation.
No assertion about the elimination program is used in this proof. -/
theorem checked_balance {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ)
    (h : check edges weights pairs order = true) :
    DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges weights * response edges weights order +
      DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges weights = 0 := by
  have hc := h
  simp only [check, DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  ext i j
  exact hc.2.2.1 (i,j)

/-- Continuous energy soundness of a checked proposal, on one physical
placement of the original vertices and one common vector of anchor angles. -/
theorem check_sound {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ)
    (h : check edges weights pairs order = true)
    (θ : Fin a → ℝ) (z : Fin (a+f) → Point) (squaredRadius : ℝ)
    (hboundary : ∀ i, z (Fin.castAdd f i) = (Real.cos (θ i), Real.sin (θ i)))
    (hrods : ∀ e, sqDist (z (edges e).1) (z (edges e).2) ≤ squaredRadius) :
    weightedEnergy pairs
      (fun p => ((propose edges weights pairs order).coefficients p : ℝ))
      (fun i => (Real.cos (θ i), Real.sin (θ i))) ≤ squaredRadius := by
  exact DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.sound (propose edges weights pairs order)
    h θ z squaredRadius hboundary hrods


@[noinline] def proposeCached {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate a f e k :=
  let edgeTable := Vector.ofFn edges
  let weightTable := Vector.ofFn weights
  let pairTable := Vector.ofFn pairs
  let table := eliminate f (f+a) order (initial edgeTable.get weightTable.get)
  DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.cacheCertificate
    (fromResponse edgeTable.get weightTable.get pairTable.get
      (fun i j => cell table i.val (f+j.val)))

theorem proposeCached_eq {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ) :
    proposeCached edges weights pairs order =
      DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.cacheCertificate (propose edges weights pairs order) := by
  simp only [proposeCached, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]
  rfl

theorem proposeCached_eq_propose {a f e k : ℕ}
    (edges : Fin e → Fin (a+f) × Fin (a+f)) (weights : Fin e → ℚ)
    (pairs : Fin k → Fin a × Fin a) (order : List ℕ) :
    proposeCached edges weights pairs order = propose edges weights pairs order :=
  (proposeCached_eq edges weights pairs order).trans
    (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.cacheCertificate_eq _)

@[csimp] theorem propose_eq_cached : @propose = @proposeCached := by
  funext a f e k edges weights pairs order
  exact (proposeCached_eq_propose edges weights pairs order).symm

end DiskCovering.Energy.Harmonic.Exact.HarmonicReplay
