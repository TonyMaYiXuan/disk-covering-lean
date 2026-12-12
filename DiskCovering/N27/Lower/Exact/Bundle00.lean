module

public import DiskCovering.Exact.Interval.AffineBound
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Energy.Graph.CyclicAngleTransport
public import DiskCovering.Energy.Graph.GramDomination
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Basic
public import DiskCovering.Exact.Matrix.RationalLDL
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import DiskCovering.Exact.Certificate.FiniteBitset

@[expose] public section

section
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
namespace DiskCovering.N27.Lower.Exact.AffineReplay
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

@[noinline] private def minorPrices {n m size : ℕ} (S : System n m)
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

@[noinline, no_expose] def proposeCached {n m : ℕ} (S : System n m)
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

end DiskCovering.N27.Lower.Exact.AffineReplay
end

section
/-! A change of coordinates on two finite cycles.  This transport carries
only finite permutations and their exact cyclic/angle identities.  It has
no graph-classification, face-existence, or energy premise.  Concrete uses
construct its identities by checking their literal dihedral formulas. -/
namespace DiskCovering.N27.Lower.Exact

structure BoundaryCycleRelabel (b k : ℕ) where
  owner : Fin b ≃ Fin b
  shell : Fin k ≃ Fin k
  edge : Fin k ≃ Fin k
  frame : Energy.Graph.Exact.CyclicAngleTransport.Data b
  frame_valid : frame.Valid
  owner_edge : ∀ i,
    (owner i=frame.anchor i ∧
      owner (finRotate b i)=finRotate b (frame.anchor i)) ∨
    (owner i=finRotate b (frame.anchor i) ∧
      owner (finRotate b i)=frame.anchor i)
  shell_edge : ∀ j,
    (shell j=edge j ∧ shell (finRotate k j)=finRotate k (edge j)) ∨
    (shell j=finRotate k (edge j) ∧ shell (finRotate k j)=edge j)

end DiskCovering.N27.Lower.Exact
end

section
/-!
Exact quadratic dual certificates on a capped simplex.  Every priced row
is a polynomial known to be nonnegative on the *whole* closed domain.
Equality prices use the exact common mass one.  All residual coefficients
are paid on their complete coordinate bounds; numerical residuals are never
silently set to zero.  The certificate is entirely rational finite data.
-/
namespace DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic
open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

structure Poly (n : ℕ) where
  constant : ℚ
  linear : Vec n
  matrix : Mat n

namespace Poly
def zero {n : ℕ} : Poly n := ⟨0,fun _ => 0,fun _ _ => 0⟩
def add {n : ℕ} (p q : Poly n) : Poly n :=
  ⟨p.constant+q.constant,fun i => p.linear i+q.linear i,fun i j => p.matrix i j+q.matrix i j⟩
def sub {n : ℕ} (p q : Poly n) : Poly n :=
  ⟨p.constant-q.constant,fun i => p.linear i-q.linear i,fun i j => p.matrix i j-q.matrix i j⟩
def scale {n : ℕ} (a : ℚ) (p : Poly n) : Poly n :=
  ⟨a*p.constant,fun i => a*p.linear i,fun i j => a*p.matrix i j⟩
def quadratic {n : ℕ} (A : Mat n) : Poly n := ⟨0,fun _ => 0,A⟩
noncomputable def eval {n : ℕ} (p : Poly n) (y : Fin n → ℝ) : ℝ :=
  (p.constant : ℝ)+(∑ i,(p.linear i : ℝ)*y i)+
    ∑ i,∑ j,(p.matrix i j : ℝ)*y i*y j

theorem eval_zero {n : ℕ} (y : Fin n → ℝ) : (zero : Poly n).eval y=0 := by
  simp [eval,zero]
theorem eval_add {n : ℕ} (p q : Poly n) (y : Fin n → ℝ) :
    (p.add q).eval y=p.eval y+q.eval y := by
  simp only [eval,add,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  ring
theorem eval_sub {n : ℕ} (p q : Poly n) (y : Fin n → ℝ) :
    (p.sub q).eval y=p.eval y-q.eval y := by
  simp only [eval,sub,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring
theorem eval_scale {n : ℕ} (a : ℚ) (p : Poly n) (y : Fin n → ℝ) :
    (p.scale a).eval y=(a : ℝ)*p.eval y := by
  simp only [eval,scale,Rat.cast_mul,mul_add,Finset.mul_sum,mul_assoc]

def lower {n : ℕ} (p : Poly n) (H : ℚ) : ℚ :=
  p.constant+(∑ i,min 0 (p.linear i*H))+
    ∑ i,∑ j,min 0 (p.matrix i j*H^2)

private theorem payment {a t h : ℝ} (ht0 : 0≤t) (hth : t≤h) : min 0 (a*h)≤a*t := by
  by_cases ha : 0≤a
  · exact (min_le_left _ _).trans (mul_nonneg ha ht0)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hth (le_of_not_ge ha))

theorem lower_le {n : ℕ} (p : Poly n) (H : ℚ) (y : Fin n → ℝ)
    (hH : 0≤H) (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) : (p.lower H : ℝ)≤p.eval y := by
  have hl (i : Fin n) : ((min 0 (p.linear i*H) : ℚ) : ℝ)≤(p.linear i : ℝ)*y i := by
    push_cast
    exact payment (hy i).1 (hy i).2
  have hq (i j : Fin n) : ((min 0 (p.matrix i j*H^2) : ℚ) : ℝ)≤
      (p.matrix i j : ℝ)*y i*y j := by
    have hupper : y i*y j≤(H : ℝ)^2 := by
      have hHR : (0 : ℝ)≤H := by exact_mod_cast hH
      simpa only [pow_two] using mul_le_mul (hy i).2 (hy j).2 (hy j).1 hHR
    have h := payment (a:=(p.matrix i j : ℝ)) (mul_nonneg (hy i).1 (hy j).1) hupper
    simpa only [Rat.cast_min,Rat.cast_zero,Rat.cast_mul,Rat.cast_pow,mul_assoc] using h
  have h := add_le_add
    (add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)) (p.constant : ℝ))
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq i j)))
  simpa only [lower,eval,Rat.cast_add,Rat.cast_sum] using h
end Poly

inductive Row (n : ℕ) where
  | lower (i : Fin n)
  | upper (i : Fin n)
  | product (i j : Fin n)
  | leftProduct (i j : Fin n)
  | rightProduct (i j : Fin n)
  | boxProduct (i j : Fin n)
  | square (constant : ℚ) (linear : Vec n)

def delta {n : ℕ} (i a : Fin n) : ℚ := if a=i then 1 else 0
def matrixUnit {n : ℕ} (i j a b : Fin n) : ℚ :=
  (if a=i ∧ b=j then 1/2 else 0)+(if a=j ∧ b=i then 1/2 else 0)

def Row.poly {n : ℕ} (H : ℚ) : Row n → Poly n
  | .lower i => ⟨0,delta i,fun _ _ => 0⟩
  | .upper i => ⟨H,fun a => -delta i a,fun _ _ => 0⟩
  | .product i j => ⟨0,fun _ => 0,matrixUnit i j⟩
  | .leftProduct i j => ⟨0,fun a => H*delta i a,fun a b => -matrixUnit i j a b⟩
  | .rightProduct i j => ⟨0,fun a => H*delta j a,fun a b => -matrixUnit i j a b⟩
  | .boxProduct i j =>
      ⟨H^2,fun a => -H*(delta i a+delta j a),matrixUnit i j⟩
  | .square c v => ⟨c^2,fun i => 2*c*v i,fun i j => v i*v j⟩

private theorem double_product {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i,∑ j,u i*v j)=(∑ i,u i)*(∑ j,v j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem delta_sum {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    (∑ a, (delta i a : ℝ) * y a) = y i := by
  simp [delta, apply_ite, ite_mul, Finset.sum_ite_eq']

private theorem matrixUnit_sum {n : ℕ} (i j : Fin n) (y : Fin n → ℝ) :
    (∑ a, ∑ b, (matrixUnit i j a b : ℝ) * y a * y b) = y i * y j := by
  have half (i j : Fin n) :
      (∑ a, ∑ b, ((if a = i ∧ b = j then (1 / 2 : ℚ) else 0) : ℝ) * y a * y b) =
        (1 / 2 : ℝ) * y i * y j := by
    calc
      _ = ∑ a, ∑ b, if a = i then (if b = j then (1 / 2 : ℝ) * y a * y b else 0)
          else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]
      _ = ∑ a, if a = i then (1 / 2 : ℝ) * y a * y j else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a = i <;> simp [ha, Finset.sum_ite_eq']
      _ = _ := by simp [Finset.sum_ite_eq']
  simp only [matrixUnit, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  simp only [apply_ite, Rat.cast_zero, half]
  ring

theorem Row.nonnegative {n : ℕ} (row : Row n) (H : ℚ) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) : 0≤(row.poly H).eval y := by
  cases row with
  | lower i => simpa [Row.poly, Poly.eval, delta_sum] using (hy i).1
  | upper i =>
    simpa [Row.poly, Poly.eval, delta_sum, Finset.sum_neg_distrib, sub_eq_add_neg]
      using sub_nonneg.mpr (hy i).2
  | product i j =>
    simpa [Row.poly, Poly.eval, matrixUnit_sum] using mul_nonneg (hy i).1 (hy j).1
  | leftProduct i j =>
    calc
      0 ≤ y i * ((H : ℝ) - y j) := mul_nonneg (hy i).1 (sub_nonneg.mpr (hy j).2)
      _ = _ := by
        simp [Row.poly, Poly.eval, delta_sum,
          Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
        simp only [← mul_assoc, matrixUnit_sum]
        ring
  | rightProduct i j =>
    calc
      0 ≤ ((H : ℝ) - y i) * y j := mul_nonneg (sub_nonneg.mpr (hy i).2) (hy j).1
      _ = _ := by
        simp [Row.poly, Poly.eval, delta_sum,
          Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
        simp only [← mul_assoc, matrixUnit_sum]
        ring
  | boxProduct i j =>
    calc
      0 ≤ ((H : ℝ) - y i) * ((H : ℝ) - y j) :=
        mul_nonneg (sub_nonneg.mpr (hy i).2) (sub_nonneg.mpr (hy j).2)
      _ = _ := by
        simp [Row.poly, Poly.eval, delta_sum, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        simp only [← mul_assoc, matrixUnit_sum]
        ring
  | square c v =>
    have he : ((Row.square c v).poly H).eval y=
        ((c : ℝ)+∑ i,(v i : ℝ)*y i)^2 := by
      have hquad : (∑ i,∑ j,((v i : ℝ)*(v j : ℝ))*y i*y j)=
          (∑ i,(v i : ℝ)*y i)^2 := by
        calc
          _ = ∑ i,∑ j,((v i : ℝ)*y i)*((v j : ℝ)*y j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [double_product,pow_two]
      simp only [Row.poly,Poly.eval,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat]
      rw [hquad]
      rw [show (∑ i,2*(c : ℝ)*(v i : ℝ)*y i)=
        2*(c : ℝ)*(∑ i,(v i : ℝ)*y i) by simp [Finset.mul_sum,mul_assoc]]
      ring
    rw [he]
    exact sq_nonneg _

def rowSum {n : ℕ} (H : ℚ) : List (ℚ × Row n) → Poly n
  | [] => Poly.zero
  | (a,row)::tail => ((row.poly H).scale a).add (rowSum H tail)

theorem rowSum_nonnegative {n : ℕ} (H : ℚ) (terms : List (ℚ × Row n))
    (hp : ∀ term∈terms,0≤term.1) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) : 0≤(rowSum H terms).eval y := by
  induction terms with
  | nil => simp [rowSum,Poly.eval_zero]
  | cons term tail ih =>
    rw [rowSum,Poly.eval_add,Poly.eval_scale]
    exact add_nonneg
      (mul_nonneg (by exact_mod_cast hp term (by simp)) (term.2.nonnegative H y hy))
      (ih (fun term ht => hp term (by simp [ht])))

/-- Arbitrary prices for sum(y)=1 and y_i*(sum(y)-1)=0. -/
def equalityPoly {n : ℕ} (a : ℚ) (b : Vec n) : Poly n :=
  ⟨-a,fun i => a-b i,fun i j => (b i+b j)/2⟩

theorem equalityPoly_zero {n : ℕ} (a : ℚ) (b : Vec n) (y : Fin n → ℝ)
    (hm : ∑ i,y i=1) : (equalityPoly a b).eval y=0 := by
  have hrow : (∑ i,∑ j,(b i : ℝ)*y i*y j)=∑ i,(b i : ℝ)*y i := by
    simp only [← Finset.mul_sum,hm,mul_one]
  have hcol : (∑ i,∑ j,(b j : ℝ)*y i*y j)=∑ i,(b i : ℝ)*y i := by
    rw [Finset.sum_comm]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hrow
  have hquad : (∑ i,∑ j,(((b i+b j)/2 : ℚ) : ℝ)*y i*y j)=
      ∑ i,(b i : ℝ)*y i := by
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,add_div,add_mul,
      Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div,hrow,hcol]
    ring
  simp only [equalityPoly,Poly.eval,Rat.cast_neg,Rat.cast_sub,sub_mul,
    Finset.sum_sub_distrib,hquad]
  rw [← Finset.mul_sum,hm]
  ring

structure Certificate (n : ℕ) where
  terms : List (ℚ × Row n)
  massPrice : ℚ
  fiberPrice : Vec n

namespace Certificate
def paid {n : ℕ} (c : Certificate n) (H : ℚ) : Poly n :=
  (rowSum H c.terms).add (equalityPoly c.massPrice c.fiberPrice)
def residual {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) : Poly n :=
  (DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.quadratic A).sub (c.paid H)
def check {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) : Bool := decide (
  0≤H ∧ (∀ term∈c.terms,0≤term.1) ∧ 0<(c.residual A H).lower H)

theorem sound {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ)
    (checked : c.check A H=true) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) (hm : ∑ i,y i=1) :
    0<Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) y := by
  have h : 0≤H ∧ (∀ term∈c.terms,0≤term.1) ∧ 0<(c.residual A H).lower H :=
    of_decide_eq_true checked
  have hpaid : 0≤(c.paid H).eval y := by
    rw [paid,DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.eval_add,equalityPoly_zero _ _ _ hm,add_zero]
    exact rowSum_nonnegative H c.terms h.2.1 y hy
  have hl := (c.residual A H).lower_le H y h.1 hy
  have hp : (0 : ℝ)<(c.residual A H).lower H := by exact_mod_cast h.2.2
  change (0 : ℝ) < (((DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.quadratic A).sub (c.paid H)).lower H : ℝ) at hp
  rw [residual,DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.eval_sub] at hl
  have he : (DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.quadratic A).eval y=Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) y := by
    simp [DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.eval,DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Poly.quadratic,Energy.Graph.GramDomination.quad]
  rw [he] at hl
  linarith
end Certificate


structure PolyData (n : ℕ) where
  constant : ℚ
  linear : Vector ℚ n
  matrix : DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix ℚ n n

def PolyData.toPoly {n : ℕ} (d : PolyData n) : Poly n :=
  ⟨d.constant, d.linear.get, d.matrix.get⟩

@[noinline] def PolyData.ofPoly {n : ℕ} (p : Poly n) : PolyData n :=
  ⟨p.constant, Vector.ofFn p.linear, DiskCovering.Exact.Certificate.FiniteTable.materialize p.matrix⟩

theorem PolyData.ofPoly_toPoly {n : ℕ} (p : Poly n) :
    (PolyData.ofPoly p).toPoly = p := by
  cases p with
  | mk constant linear matrix =>
    simp only [PolyData.ofPoly, PolyData.toPoly, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
      DiskCovering.Exact.Certificate.FiniteTable.materialize_get]

@[noinline] def rowPolyData {n : ℕ} (H : ℚ) : Row n → PolyData n
  | .square c v =>
    let v' := Vector.ofFn v
    PolyData.ofPoly ⟨c^2, fun i => 2 * c * v'.get i, fun i j => v'.get i * v'.get j⟩
  | r => PolyData.ofPoly (r.poly H)

theorem rowPolyData_toPoly {n : ℕ} (H : ℚ) (r : Row n) :
    (rowPolyData H r).toPoly = r.poly H := by
  cases r <;> simp only [rowPolyData, PolyData.ofPoly_toPoly, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, Row.poly]

def rowSumData {n : ℕ} (H : ℚ) : List (ℚ × Row n) → PolyData n
  | [] => PolyData.ofPoly Poly.zero
  | (a, r) :: tail =>
    let rD := (rowPolyData H r).toPoly
    let tD := (rowSumData H tail).toPoly
    PolyData.ofPoly ((rD.scale a).add tD)

theorem rowSumData_toPoly {n : ℕ} (H : ℚ) (terms : List (ℚ × Row n)) :
    (rowSumData H terms).toPoly = rowSum H terms := by
  induction terms with
  | nil => simp [rowSumData, rowSum, PolyData.ofPoly_toPoly]
  | cons head tail ih =>
    rcases head with ⟨a, r⟩
    simp only [rowSumData, rowSum, PolyData.ofPoly_toPoly, rowPolyData_toPoly, ih]

def Certificate.checkFast {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) : Bool :=
  let AM := DiskCovering.Exact.Certificate.FiniteTable.materialize A
  let fiber := Vector.ofFn c.fiberPrice
  let rowsD := rowSumData H c.terms
  let eqD := PolyData.ofPoly (equalityPoly c.massPrice fiber.get)
  let paidD := PolyData.ofPoly (rowsD.toPoly.add eqD.toPoly)
  let resD := PolyData.ofPoly ((Poly.quadratic AM.get).sub paidD.toPoly)
  decide (0 ≤ H ∧ (∀ term ∈ c.terms, 0 ≤ term.1) ∧ 0 < resD.toPoly.lower H)

theorem Certificate.checkFast_eq {n : ℕ} (c : Certificate n) (A : Mat n) (H : ℚ) :
    c.checkFast A H = c.check A H := by
  unfold Certificate.checkFast Certificate.check Certificate.residual Certificate.paid
  dsimp only
  rw [DiskCovering.Exact.Certificate.FiniteTable.materialize_get, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, PolyData.ofPoly_toPoly,
    PolyData.ofPoly_toPoly, PolyData.ofPoly_toPoly, rowSumData_toPoly]

@[csimp] theorem Certificate.check_eq_fast : @Certificate.check = @Certificate.checkFast := by
  funext n c A H
  exact (Certificate.checkFast_eq c A H).symm

end DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic
end

section
/-! Enumerate all pairwise-compatible subsets of a finite input list.
The input need not be duplicate-free, and compatibility need not be
symmetric or reflexive. Each new distinct pair is checked in both
directions. Completeness is for the original full finite subset domain,
not a presumed graph grammar or a sampled list of successful cases. -/
namespace DiskCovering.N27.Lower.Exact.CompatibleSubsets

variable {α : Type*} [DecidableEq α]

def Pairwise (compatible : α → α → Bool) (S : Finset α) : Prop :=
  ∀ a∈S,∀ b∈S,a≠b → compatible a b=true

def canInsert (compatible : α → α → Bool) (a : α) (S : Finset α) : Bool :=
  @decide (∀ b ∈ S, a = b ∨ (compatible a b = true ∧ compatible b a = true))
    (Finset.decidableDforallFinset (s := S))

def enumerate (compatible : α → α → Bool) : List α → List (Finset α)
  | [] => [∅]
  | a::xs =>
      let rest := enumerate compatible xs
      rest ++ (rest.filter (canInsert compatible a)).map (insert a)

theorem canInsert_iff (compatible : α → α → Bool) (a : α) (S : Finset α) :
    canInsert compatible a S=true ↔
      ∀ b∈S,a=b ∨ (compatible a b=true ∧ compatible b a=true) := by
  rw [canInsert, decide_eq_true_eq]

theorem sound (compatible : α → α → Bool) (xs : List α) (S : Finset α)
    (h : S∈enumerate compatible xs) : S⊆xs.toFinset ∧ Pairwise compatible S := by
  induction xs generalizing S with
  | nil =>
      have hS : S=∅ := by simpa only [enumerate,List.mem_singleton] using h
      subst S
      simp [Pairwise]
  | cons a xs ih =>
      change S∈enumerate compatible xs ++
        ((enumerate compatible xs).filter (canInsert compatible a)).map (insert a) at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨hsub,hpair⟩ := ih S h
        refine ⟨?_,hpair⟩
        intro x hx
        simp only [List.mem_toFinset,List.mem_cons]
        exact Or.inr (List.mem_toFinset.mp (hsub hx))
      · obtain ⟨T,hT,rfl⟩ := List.mem_map.mp h
        obtain ⟨hT,hcan⟩ := List.mem_filter.mp hT
        obtain ⟨hsub,hpair⟩ := ih T hT
        have hc := (canInsert_iff compatible a T).mp hcan
        constructor
        · intro x hx
          simp only [List.mem_toFinset,List.mem_cons]
          rcases Finset.mem_insert.mp hx with he|hx
          · exact Or.inl he
          · exact Or.inr (List.mem_toFinset.mp (hsub hx))
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hx | hx
          · subst x
            rcases Finset.mem_insert.mp hy with hy | hy
            · exact False.elim (hxy hy.symm)
            · exact ((hc y hy).resolve_left hxy).1
          · rcases Finset.mem_insert.mp hy with hy | hy
            · subst y
              exact ((hc x hx).resolve_left hxy.symm).2
            · exact hpair x hx y hy hxy

theorem complete (compatible : α → α → Bool) (xs : List α) (S : Finset α)
    (hsub : S⊆xs.toFinset) (hpair : Pairwise compatible S) :
    S∈enumerate compatible xs := by
  induction xs generalizing S with
  | nil =>
      have hS : S=∅ := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          simpa using hsub hx
        · simp
      subst S
      simp [enumerate]
  | cons a xs ih =>
      change S∈enumerate compatible xs ++
        ((enumerate compatible xs).filter (canInsert compatible a)).map (insert a)
      by_cases ha : a∈S
      · have ht : S.erase a⊆xs.toFinset := by
          intro x hx
          have hm := List.mem_toFinset.mp (hsub (Finset.mem_of_mem_erase hx))
          rcases List.mem_cons.mp hm with he|hm
          · exact False.elim ((Finset.mem_erase.mp hx).1 he)
          · exact List.mem_toFinset.mpr hm
        have hp : Pairwise compatible (S.erase a) := by
          intro x hx y hy hxy
          exact hpair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        have hm := ih (S.erase a) ht hp
        have hc : canInsert compatible a (S.erase a)=true := by
          apply (canInsert_iff compatible a (S.erase a)).mpr
          intro b hb
          have hbS := Finset.mem_of_mem_erase hb
          have hba := (Finset.mem_erase.mp hb).1
          exact Or.inr ⟨hpair a ha b hbS hba.symm,hpair b hbS a ha hba⟩
        apply List.mem_append.mpr
        right
        have hmap : insert a (S.erase a)∈
            ((enumerate compatible xs).filter (canInsert compatible a)).map (insert a) :=
          List.mem_map.mpr ⟨S.erase a,List.mem_filter.mpr ⟨hm,hc⟩,rfl⟩
        simpa only [Finset.insert_erase ha] using hmap
      · apply List.mem_append.mpr
        left
        apply ih S ?_ hpair
        intro x hx
        have hm := List.mem_toFinset.mp (hsub hx)
        rcases List.mem_cons.mp hm with he|hm
        · exact False.elim (ha (he ▸ hx))
        · exact List.mem_toFinset.mpr hm

theorem mem_iff (compatible : α → α → Bool) (xs : List α) (S : Finset α) :
    S∈enumerate compatible xs ↔ S⊆xs.toFinset ∧ Pairwise compatible S :=
  ⟨sound compatible xs S,fun h => complete compatible xs S h.1 h.2⟩


end DiskCovering.N27.Lower.Exact.CompatibleSubsets
end

section
/-! A compact producer for rectangular Gram proposals. No correctness of
the producer is assumed: every resulting factor is rechecked by the
existing GramDomination.check inside the full continuous source checker. -/
namespace DiskCovering.N27.Lower.Exact.GramReplay
open scoped BigOperators
open DiskCovering.Exact.Certificate.FiniteTable

def propose {n r : ℕ} (A : Fin n → Fin n → ℚ) (keep : Fin r → Fin n)
    (lift : Fin r → Fin n → ℚ) : Energy.Graph.GramDomination.Certificate n r :=
  let state := DiskCovering.Exact.Matrix.RationalLDL.final (fun i j => A (keep i) (keep j))
  { factor := fun k i => ∑ j, state.lower j k*lift j i
    pivot := state.pivots }

@[noinline] def proposeCached {n r : ℕ} (A : Fin n → Fin n → ℚ) (keep : Fin r → Fin n)
    (lift : Fin r → Fin n → ℚ) : Energy.Graph.GramDomination.Certificate n r :=
  let AM := materialize A
  let keepV := Vector.ofFn keep
  let liftM := materialize lift
  let state := DiskCovering.Exact.Matrix.RationalLDL.finalCached (fun i j => AM.get (keepV.get i) (keepV.get j))
  let factorM := materialize (fun k i => ∑ j, state.lower j k * liftM.get j i)
  { factor := factorM.get
    pivot := state.pivots }

theorem proposeCached_eq {n r : ℕ} (A : Fin n → Fin n → ℚ) (keep : Fin r → Fin n)
    (lift : Fin r → Fin n → ℚ) : proposeCached A keep lift = propose A keep lift := by
  unfold proposeCached propose
  dsimp only
  simp only [materialize_get, vector_get_ofFn]
  have hs : DiskCovering.Exact.Matrix.RationalLDL.finalCached (fun i j => A (keep i) (keep j)) =
      DiskCovering.Exact.Matrix.RationalLDL.final (fun i j => A (keep i) (keep j)) :=
    DiskCovering.Exact.Matrix.RationalLDL.finalCached_eq _
  rw [hs]

@[csimp] theorem propose_eq_cached : @propose = @proposeCached := by
  funext n r A keep lift
  exact (proposeCached_eq A keep lift).symm

end DiskCovering.N27.Lower.Exact.GramReplay
end

section
/-! A pure, proved memo table. Search is only an optimization. The returned
entry's exact key is checked; a missing key computes the original value.
Thus neither sortedness nor successful search is a logical assumption.
Every stored value is computed from its input once, by the sole provider.
-/
namespace DiskCovering.N27.Lower.Exact.MemoTable

def seek (keys : Array Nat) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
      if lo<hi then
        let middle := (lo+hi)/2
        if h : middle<keys.size then
          if keys[middle]'h=key then some middle
          else if keys[middle]'h<key then seek keys key fuel (middle+1) hi
          else seek keys key fuel lo middle
        else none
      else none

structure Table {α : Type} (compute : Nat → α) where
  keys : Array Nat
  values : Array α
  size_eq : values.size=keys.size
  correct : ∀ i : Fin keys.size, values[i.val]'(by rw [size_eq]; exact i.isLt)=compute keys[i.val]

def build {α : Type} (keys : Array Nat) (compute : Nat → α) : Table compute where
  keys := keys
  values := keys.map compute
  size_eq := by simp only [Array.size_map]
  correct := by intro i; simp only [Array.getElem_map]

/-- The mask dictionary is sorted once, independently of all word DAGs. -/
def prepared {α : Type} (keys : Array Nat) (compute : Nat → α) : Table compute :=
  build ((keys.toList.mergeSort (fun a b => decide (a≤b))).toArray) compute

def Table.lookup {α : Type} {compute : Nat → α} (t : Table compute) (key : Nat) : α :=
  match seek t.keys key (t.keys.size+1) 0 t.keys.size with
  | none => compute key
  | some i =>
      if hi : i<t.keys.size then
        if hk : t.keys[i]'hi=key then
          t.values[i]'(by rw [t.size_eq]; exact hi)
        else compute key
      else compute key

theorem Table.lookup_eq {α : Type} {compute : Nat → α} (t : Table compute) (key : Nat) :
    t.lookup key=compute key := by
  unfold Table.lookup
  split
  · rfl
  · rename_i i hs
    split
    next hi =>
      split
      next hk => simpa only [hk] using t.correct ⟨i,hi⟩
      next hk => rfl
    next hi => rfl

end DiskCovering.N27.Lower.Exact.MemoTable
end

section
/-! One closed rational difference constraint on cyclic phases. -/
namespace DiskCovering.N27.Lower.Exact.PhaseDifference

structure Difference (n : ℕ) where
  left : Fin n
  right : Fin n
  upper : ℚ
  deriving DecidableEq, Repr

namespace Difference

def Holds {n : ℕ} (c : Difference n) (θ : Fin n → ℝ) : Prop :=
  θ c.right - θ c.left ≤ (c.upper : ℝ)

end Difference
end DiskCovering.N27.Lower.Exact.PhaseDifference
end

section
/-! A complete finite Cartesian-product dispatcher, shared by all parents.

A node stores a subset of every factor. A branch changes one factor;
its children cover every selected option of that factor. Children have
smaller indices, so arbitrary sharing forms a finite DAG with a kernel
induction proof. A leaf is accepted only by the caller's pure leaf check.

The theorem produces an actual checked leaf containing the SAME complete
choice. It never replaces coverage of a Cartesian product by counts,
samples, hashes, or a postulated selector on the full product.
-/
namespace DiskCovering.N27.Lower.Exact.ProductDispatch

inductive Action where
  | leaf (key : Nat)
  | split (factor : Nat) (children : List Nat)
  deriving DecidableEq, Repr

structure Node where
  selections : Array Nat
  action : Action
  deriving DecidableEq, Repr

def emptyNode : Node := ⟨#[],.leaf 0⟩
def node (nodes : Array Node) (i : Nat) : Node := nodes[i]?.getD emptyNode
def mask (q : Node) (j : Nat) : Nat := q.selections[j]?.getD 0

abbrev Choice (arity : Array Nat) := Fin arity.size → Nat

def Allowed (arity : Array Nat) (q : Node) (choice : Choice arity) : Prop :=
  ∀ j, choice j < arity[j.val] ∧ (mask q j.val).testBit (choice j)=true

def Node.Valid (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node) : Prop :=
  match q.action with
  | .leaf e => leaf q.selections e=true
  | .split factor children =>
      factor < arity.size ∧
      (∀ c ∈ children, c < i ∧
        ∀ j : Fin arity.size, j.val ≠ factor →
          mask (node nodes c) j.val=mask q j.val) ∧
      (∀ v : Fin (arity[factor]?.getD 0),
        (mask q factor).testBit v.val=true →
          ∃ c ∈ children, (mask (node nodes c) factor).testBit v.val=true)

instance (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node) :
    Decidable (q.Valid arity leaf nodes i) := by
  unfold Node.Valid
  split <;> infer_instance

def check (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) : Bool :=
  (List.finRange nodes.size).all fun i =>
    decide ((node nodes i.val).Valid arity leaf nodes i.val)

theorem node_valid (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (h : check arity leaf nodes=true)
    (i : Nat) (hi : i < nodes.size) :
    (node nodes i).Valid arity leaf nodes i := by
  exact of_decide_eq_true
    (List.all_eq_true.mp h ⟨i,hi⟩ (List.mem_finRange ⟨i,hi⟩))

theorem descend (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (checked : check arity leaf nodes=true)
    (choice : Choice arity) (root : Nat) (hroot : root<nodes.size)
    (hchoice : Allowed arity (node nodes root) choice) :
    ∃ i e, i<nodes.size ∧ (node nodes i).action=.leaf e ∧
      leaf (node nodes i).selections e=true ∧
      Allowed arity (node nodes i) choice := by
  have visit : ∀ i : Nat, i<nodes.size → Allowed arity (node nodes i) choice →
      ∃ j e, j<nodes.size ∧ (node nodes j).action=.leaf e ∧
        leaf (node nodes j).selections e=true ∧ Allowed arity (node nodes j) choice := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hc
      have hv := node_valid arity leaf nodes checked i hi
      cases ha : (node nodes i).action with
      | leaf e =>
          exact ⟨i,e,hi,ha,by simpa only [Node.Valid,ha] using hv,hc⟩
      | split factor children =>
          have hb : factor < arity.size ∧
              (∀ c ∈ children, c < i ∧ ∀ j : Fin arity.size, j.val ≠ factor →
                mask (node nodes c) j.val=mask (node nodes i) j.val) ∧
              (∀ v : Fin (arity[factor]?.getD 0),
                (mask (node nodes i) factor).testBit v.val=true →
                  ∃ c ∈ children, (mask (node nodes c) factor).testBit v.val=true) := by
            simpa only [Node.Valid,ha] using hv
          let f : Fin arity.size := ⟨factor,hb.1⟩
          have hvf : choice f < arity[factor]?.getD 0 := by
            simpa only [Array.getElem?_eq_getElem hb.1,Option.getD_some,f] using (hc f).1
          obtain ⟨c,hcchildren,hbit⟩ := hb.2.2 ⟨choice f,hvf⟩ (hc f).2
          have hci := (hb.2.1 c hcchildren).1
          apply ih c hci (lt_trans hci hi)
          intro j
          refine ⟨(hc j).1,?_⟩
          by_cases hj : j.val=factor
          · have hjf : j=f := Fin.ext hj
            subst j
            exact hbit
          · rw [(hb.2.1 c hcchildren).2 j hj]
            exact (hc j).2
  exact visit root hroot hchoice

def checkRoot (arity : Array Nat) (nodes : Array Node) (root : Nat) : Bool :=
  decide (root<nodes.size ∧ ∀ j : Fin arity.size, ∀ v : Fin (arity[j.val]),
    (mask (node nodes root) j.val).testBit v.val=true)

theorem complete (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (checked : check arity leaf nodes=true)
    (root : Nat) (hr : checkRoot arity nodes root=true)
    (choice : Choice arity) (hchoice : ∀ j, choice j < arity[j.val]) :
    ∃ i e, i<nodes.size ∧ (node nodes i).action=.leaf e ∧
      leaf (node nodes i).selections e=true ∧
      Allowed arity (node nodes i) choice := by
  have h := of_decide_eq_true hr
  exact descend arity leaf nodes checked choice root h.1
    (fun j => ⟨hchoice j,h.2 j ⟨choice j,hchoice j⟩⟩)

/-- Whole-mask branch coverage is evaluated once per node. It proves the
same bounded-option proposition as Node.Valid without scanning the entire
core catalogue at every split. Extra high bits cannot weaken the check. -/
def fastNodeCheck (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node) : Bool :=
  match q.action with
  | .leaf e => leaf q.selections e
  | .split factor children =>
      decide (factor<arity.size ∧ ∀ c ∈ children, c< i ∧
        ∀ j : Fin arity.size, j.val≠factor →
          mask (node nodes c) j.val=mask q j.val) &&
      decide (mask q factor &&& DiskCovering.Exact.Certificate.FiniteBitset.union
        (children.map fun c => mask (node nodes c) factor) = mask q factor)

theorem fastNodeCheck_sound (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (i : Nat) (q : Node)
    (hc : fastNodeCheck arity leaf nodes i q=true) : q.Valid arity leaf nodes i := by
  cases ha : q.action with
  | leaf e => simpa only [Node.Valid,fastNodeCheck,ha] using hc
  | split factor children =>
      have hh : (decide (factor<arity.size ∧ ∀ c ∈ children, c< i ∧
          ∀ j : Fin arity.size, j.val≠factor →
            mask (node nodes c) j.val=mask q j.val) &&
        decide (mask q factor &&& DiskCovering.Exact.Certificate.FiniteBitset.union
          (children.map fun c => mask (node nodes c) factor)=mask q factor))=true := by
        simpa only [fastNodeCheck,ha] using hc
      have h := Bool.and_eq_true_iff.mp hh
      have hs := of_decide_eq_true h.1
      have he := of_decide_eq_true h.2
      rw [Node.Valid,ha]
      refine ⟨hs.1,hs.2,?_⟩
      intro v hv
      have hb := congrArg (fun m : Nat => m.testBit v.val) he
      rw [Nat.testBit_and,hv] at hb
      have hu : DiskCovering.Exact.Certificate.FiniteBitset.mem (DiskCovering.Exact.Certificate.FiniteBitset.union
          (children.map fun c => mask (node nodes c) factor)) v.val=true := by
        simpa only [Bool.true_and,DiskCovering.Exact.Certificate.FiniteBitset.mem] using hb
      obtain ⟨m,hm,hmv⟩ := (DiskCovering.Exact.Certificate.FiniteBitset.mem_union _ v.val).mp hu
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
      exact ⟨c,hc,hmv⟩

def fastCheck (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) : Bool :=
  (List.finRange nodes.size).all fun i => fastNodeCheck arity leaf nodes i.val (node nodes i.val)

theorem fastCheck_sound (arity : Array Nat) (leaf : Array Nat → Nat → Bool)
    (nodes : Array Node) (hc : fastCheck arity leaf nodes=true) :
    check arity leaf nodes=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact decide_eq_true (fastNodeCheck_sound arity leaf nodes i.val (node nodes i.val)
    (List.all_eq_true.mp hc i hi))





end DiskCovering.N27.Lower.Exact.ProductDispatch
end

section
/-! Additional *proved* linear inequalities on a capped simplex. The
certificate may price each inequality itself, its product with y_i, and
its product with H-y_i. Soundness explicitly consumes those linear
inequalities, so a short-path domain cannot become an ordinary full-box
claim. All coefficients and all residual corrections remain exact. -/
namespace DiskCovering.N27.Lower.Exact.CappedSimplexLinear
open DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic
open scoped BigOperators

private theorem delta_cast {n : ℕ} (i j : Fin n) :
    (delta i j : ℝ) = if j=i then 1 else 0 := by
  by_cases h : j=i <;> simp [delta,h]

structure Constraint (n : ℕ) where
  coefficients : Vec n
  lower : ℚ

namespace Constraint
noncomputable def value {n : ℕ} (c : Constraint n) (y : Fin n → ℝ) : ℝ :=
  (∑ i,(c.coefficients i : ℝ)*y i)-(c.lower : ℝ)
def poly {n : ℕ} (c : Constraint n) : Poly n :=
  ⟨-c.lower,c.coefficients,fun _ _ => 0⟩
def coordinatePoly {n : ℕ} (c : Constraint n) (i : Fin n) : Poly n :=
  ⟨0,fun a => -c.lower*delta i a,
    fun a b => (c.coefficients a*delta i b+delta i a*c.coefficients b)/2⟩
theorem eval_poly {n : ℕ} (c : Constraint n) (y : Fin n → ℝ) :
    c.poly.eval y=c.value y := by
  simp [poly,CappedSimplexQuadratic.Poly.eval,value]
  ring
theorem eval_coordinatePoly {n : ℕ} (c : Constraint n) (i : Fin n) (y : Fin n → ℝ) :
    (c.coordinatePoly i).eval y=y i*c.value y := by
  have hrow : (∑ a,∑ b,(c.coefficients a : ℝ)*(delta i b : ℝ)*y a*y b)=
      y i*(∑ a,(c.coefficients a : ℝ)*y a) := by
    simp [delta_cast,Finset.mul_sum,mul_comm,mul_left_comm]
  have hcol : (∑ a,∑ b,(delta i a : ℝ)*(c.coefficients b : ℝ)*y a*y b)=
      y i*(∑ a,(c.coefficients a : ℝ)*y a) := by
    simp [delta_cast,Finset.mul_sum,mul_comm,mul_left_comm]
  simp only [coordinatePoly,CappedSimplexQuadratic.Poly.eval,Rat.cast_zero,zero_add,Rat.cast_mul,
    Rat.cast_neg,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,add_div,add_mul,
    Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div,hrow,hcol]
  simp [delta_cast,value,Finset.mul_sum]
  ring_nf
  rw [Finset.mul_sum]
  simp only [mul_assoc]
end Constraint

inductive Multiplier (n : ℕ) where
  | one
  | lower (i : Fin n)
  | upper (i : Fin n)

def Multiplier.poly {n : ℕ} (m : Multiplier n) (c : Constraint n) (H : ℚ) : Poly n :=
  match m with
  | .one => c.poly
  | .lower i => c.coordinatePoly i
  | .upper i => (c.poly.scale H).sub (c.coordinatePoly i)

theorem Multiplier.nonnegative {n : ℕ} (m : Multiplier n) (c : Constraint n)
    (H : ℚ) (y : Fin n → ℝ) (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ))
    (hc : 0≤c.value y) : 0≤(m.poly c H).eval y := by
  cases m with
  | one => simpa only [Multiplier.poly,Constraint.eval_poly] using hc
  | lower i =>
    simpa only [Multiplier.poly,Constraint.eval_coordinatePoly] using mul_nonneg (hy i).1 hc
  | upper i =>
    rw [Multiplier.poly,CappedSimplexQuadratic.Poly.eval_sub,CappedSimplexQuadratic.Poly.eval_scale,Constraint.eval_poly,
      Constraint.eval_coordinatePoly,← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hy i).2) hc

structure Term (n m : ℕ) where
  price : ℚ
  index : Fin m
  multiplier : Multiplier n

def extraSum {n m : ℕ} (constraints : Fin m → Constraint n) (H : ℚ) : List (Term n m) → Poly n
  | [] => CappedSimplexQuadratic.Poly.zero
  | term::tail => ((term.multiplier.poly (constraints term.index) H).scale term.price).add
      (extraSum constraints H tail)

theorem extraSum_nonnegative {n m : ℕ} (constraints : Fin m → Constraint n)
    (H : ℚ) (terms : List (Term n m)) (hp : ∀ term∈terms,0≤term.price)
    (y : Fin n → ℝ) (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ))
    (hc : ∀ i,0≤(constraints i).value y) : 0≤(extraSum constraints H terms).eval y := by
  induction terms with
  | nil => simp [extraSum,CappedSimplexQuadratic.Poly.eval_zero]
  | cons term tail ih =>
    rw [extraSum,CappedSimplexQuadratic.Poly.eval_add,CappedSimplexQuadratic.Poly.eval_scale]
    exact add_nonneg
      (mul_nonneg (by exact_mod_cast hp term (by simp))
        (term.multiplier.nonnegative _ H y hy (hc term.index)))
      (ih (fun term ht => hp term (by simp [ht])))

structure Certificate (n m : ℕ) where
  ordinary : DiskCovering.N27.Lower.Exact.CappedSimplexQuadratic.Certificate n
  constraints : Fin m → Constraint n
  terms : List (Term n m)

namespace Certificate
def paid {n m : ℕ} (c : Certificate n m) (H : ℚ) : Poly n :=
  (c.ordinary.paid H).add (extraSum c.constraints H c.terms)
def residual {n m : ℕ} (c : Certificate n m) (A : Mat n) (H : ℚ) : Poly n :=
  (CappedSimplexQuadratic.Poly.quadratic A).sub (c.paid H)
def check {n m : ℕ} (c : Certificate n m) (A : Mat n) (H : ℚ) : Bool := decide (
  0≤H ∧ (∀ term∈c.ordinary.terms,0≤term.1) ∧
    (∀ term∈c.terms,0≤term.price) ∧ 0<(c.residual A H).lower H)

theorem sound {n m : ℕ} (c : Certificate n m) (A : Mat n) (H : ℚ)
    (checked : c.check A H=true) (y : Fin n → ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤(H : ℝ)) (hm : ∑ i,y i=1)
    (hc : ∀ i,0≤(c.constraints i).value y) :
    0<Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) y := by
  obtain ⟨hH,hordinary,hterms,hpositive⟩ := of_decide_eq_true checked
  have hpaid : 0≤(c.paid H).eval y := by
    rw [paid,CappedSimplexQuadratic.Poly.eval_add,CappedSimplexQuadratic.Certificate.paid,
      CappedSimplexQuadratic.Poly.eval_add,equalityPoly_zero _ _ _ hm,add_zero]
    exact add_nonneg (rowSum_nonnegative H c.ordinary.terms hordinary y hy)
      (extraSum_nonnegative c.constraints H c.terms hterms y hy hc)
  have hl := (c.residual A H).lower_le H y hH hy
  have hp : (0 : ℝ)<(c.residual A H).lower H := by exact_mod_cast hpositive
  dsimp only [residual] at hp
  rw [residual,CappedSimplexQuadratic.Poly.eval_sub] at hl
  have he : (CappedSimplexQuadratic.Poly.quadratic A).eval y=Energy.Graph.GramDomination.quad (fun i j => (A i j : ℝ)) y := by
    simp [CappedSimplexQuadratic.Poly.eval,CappedSimplexQuadratic.Poly.quadratic,Energy.Graph.GramDomination.quad]
  rw [he] at hl
  linarith
end Certificate

end DiskCovering.N27.Lower.Exact.CappedSimplexLinear
end
