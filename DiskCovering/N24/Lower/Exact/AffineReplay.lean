module

public import DiskCovering.Exact.Interval.AffineBound
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-!
Compact reconstruction of the original source library's LP proposals.
An indexed square minor proposes prices from the midpoint of the current
interval gradient. Negative proposals are clipped to zero. The complete
residual is then paid on all four corners of every actual coordinate box.

The affine checker always accepts this payment, independently of whether
the minor is singular or the proposed prices are useful. A strict energy
certificate still has to prove that the resulting lower bound exceeds its
target. In particular no LP optimality or exact gradient recovery is used.
-/
namespace DiskCovering.N24.Lower.Exact.AffineReplay
open scoped BigOperators
open DiskCovering.Exact.Interval.AffineBound

inductive PriceCode (n m : ℕ) where
  | explicit (prices : Fin m → ℚ)
  | minor (size : ℕ) (row : Fin size → Fin m) (coordinate : Fin size → Fin n)

def midpoint (g : DiskCovering.Exact.Interval.Bounds) : ℚ := (g.lo+g.hi)/2

def prices {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds) :
    PriceCode n m → Fin m → ℚ
  | .explicit p => p
  | .minor size row coordinate =>
    let initial : Energy.Harmonic.Exact.HarmonicReplay.Table := Array.ofFn (n := size) fun i =>
      Array.ofFn (n := size+1) fun j =>
        if h : j.val < size then S.A (row ⟨j.val,h⟩) (coordinate i)
        else midpoint (g (coordinate i))
    let result := Energy.Harmonic.Exact.HarmonicReplay.eliminateWithRowChoice size (size+1) initial
    fun j => ∑ i : Fin size, if row i = j then Energy.Harmonic.Exact.HarmonicReplay.cell result i.val size else 0

def fourMin (a b c d : ℚ) : ℚ := min (min a b) (min c d)

def payment {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (price : Fin m → ℚ) (i : Fin n) : ℚ :=
  let p := ∑ j, price j*S.A j i
  fourMin (((g i).lo-p)*(S.box i).lo) (((g i).lo-p)*(S.box i).hi)
    (((g i).hi-p)*(S.box i).lo) (((g i).hi-p)*(S.box i).hi)

def propose {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (code : PriceCode n m) : Certificate n m :=
  let proposed := prices S g code
  let price := fun j => max 0 (proposed j)
  { price := price
    payment := payment S g price }

/-- Sharing the proposed price vector does not change the certificate. -/
theorem propose_eq_unshared {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (code : PriceCode n m) : propose S g code =
      (let price := fun j => max 0 (prices S g code j)
       { price := price, payment := payment S g price }) := by
  rfl

theorem fourMin_bounds (a b c d : ℚ) :
    fourMin a b c d ≤ a ∧ fourMin a b c d ≤ b ∧
      fourMin a b c d ≤ c ∧ fourMin a b c d ≤ d := by
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- All finite price nonnegativity and residual inequalities are proved
for the reconstruction itself; no external successful check is assumed. -/
theorem propose_check {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (code : PriceCode n m) : DiskCovering.Exact.Interval.AffineBound.check S g (propose S g code) = true := by
  simp only [DiskCovering.Exact.Interval.AffineBound.check, decide_eq_true_eq]
  constructor
  · intro j
    exact le_max_left 0 _
  · intro i
    exact fourMin_bounds _ _ _ _

theorem propose_sound {n m : ℕ} (S : System n m) (g : Fin n → DiskCovering.Exact.Interval.Bounds)
    (code : PriceCode n m) (actualGradient x : Fin n → ℝ)
    (hg : ∀ i, DiskCovering.Exact.Interval.Contains (g i) (actualGradient i)) (hx : S.Holds x) :
    (DiskCovering.Exact.Interval.AffineBound.value S (propose S g code) : ℝ) ≤ DiskCovering.Exact.Interval.AffineBound.dot actualGradient x :=
  DiskCovering.Exact.Interval.AffineBound.check_sound S g (propose S g code) (propose_check S g code)
    actualGradient x hg hx

theorem empty_of_positive {n m : ℕ} (S : System n m) (code : PriceCode n m)
    (h : 0 < DiskCovering.Exact.Interval.AffineBound.value S (propose S (fun _ => DiskCovering.Exact.Interval.pointBounds 0) code)) :
    ¬ ∃ x, S.Holds x :=
  DiskCovering.Exact.Interval.AffineBound.empty_of_check S (propose S (fun _ => DiskCovering.Exact.Interval.pointBounds 0) code)
    (propose_check S (fun _ => DiskCovering.Exact.Interval.pointBounds 0) code) h


@[noinline] def cachedVector {α : Type} {n : ℕ} (v : Fin n → α) : Vector α n :=
  Vector.ofFn v

theorem cachedVector_get {α : Type} {n : ℕ} (v : Fin n → α) :
    (cachedVector v).get = v := DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn v

@[noinline] def cachedSystem {n m : ℕ} (S : System n m) : System n m :=
  let A := DiskCovering.Exact.Certificate.FiniteTable.materialize S.A
  let rhs := cachedVector S.rhs
  let box := cachedVector S.box
  { A := A.get, rhs := rhs.get, box := box.get }

theorem cachedSystem_eq {n m : ℕ} (S : System n m) :
    cachedSystem S = S := by
  cases S with
  | mk A rhs box =>
    simp only [cachedSystem, DiskCovering.Exact.Certificate.FiniteTable.materialize_get, cachedVector_get]

@[noinline] def minorPrices {n m size : ℕ} (S : System n m)
    (g : Fin n → DiskCovering.Exact.Interval.Bounds) (row : Fin size → Fin m) (coordinate : Fin size → Fin n) :
    Vector ℚ m :=
  let initial : Energy.Harmonic.Exact.HarmonicReplay.Table := Array.ofFn (n := size) fun i =>
    Array.ofFn (n := size+1) fun j =>
      if h : j.val < size then S.A (row ⟨j.val, h⟩) (coordinate i)
      else midpoint (g (coordinate i))
  let result := Energy.Harmonic.Exact.HarmonicReplay.eliminateWithRowChoice size (size+1) initial
  let col := Vector.ofFn (fun i : Fin size => Energy.Harmonic.Exact.HarmonicReplay.cell result i.val size)
  let rowV := Vector.ofFn row
  Vector.ofFn (fun j : Fin m => ∑ i : Fin size, if rowV.get i = j then col.get i else 0)

private theorem minorPrices_get {n m size : ℕ} (S : System n m)
    (g : Fin n → DiskCovering.Exact.Interval.Bounds) (row : Fin size → Fin m) (coordinate : Fin size → Fin n) :
    (minorPrices S g row coordinate).get = prices S g (.minor size row coordinate) := by
  simp only [minorPrices, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]
  rfl

@[noinline] def proposeCached {n m : ℕ} (S : System n m)
    (g : Fin n → DiskCovering.Exact.Interval.Bounds) (code : PriceCode n m) : Certificate n m :=
  let S' := cachedSystem S
  let g' := cachedVector g
  let proposed := match code with
    | .explicit p => cachedVector p
    | .minor _ row coordinate => minorPrices S' g'.get row coordinate
  let price := cachedVector (fun j => max 0 (proposed.get j))
  let payment := cachedVector (AffineReplay.payment S' g'.get price.get)
  { price := price.get, payment := payment.get }

theorem proposeCached_eq {n m : ℕ} (S : System n m)
    (g : Fin n → DiskCovering.Exact.Interval.Bounds) (code : PriceCode n m) :
    proposeCached S g code = propose S g code := by
  cases code with
  | explicit p =>
    simp only [proposeCached, cachedSystem_eq, cachedVector_get, propose, prices]
  | minor size row coordinate =>
    simp only [proposeCached, cachedSystem_eq, cachedVector_get, minorPrices_get, propose]

@[csimp] theorem propose_eq_cached : @propose = @proposeCached := by
  funext n m S g code
  exact (proposeCached_eq S g code).symm

end DiskCovering.N24.Lower.Exact.AffineReplay
