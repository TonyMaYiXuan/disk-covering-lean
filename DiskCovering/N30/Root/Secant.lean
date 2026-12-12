module

public import DiskCovering.Basic
public import DiskCovering.Exact.Root.BoxContraction
public import DiskCovering.Exact.Matrix.HarmonicResponse
public import DiskCovering.Energy.Graph.IntervalMatrixPositive
public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Tactic
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Root
open Exact.Interval
open scoped BigOperators

abbrev Coord := Fin 27
abbrev VectorR := Coord → ℝ

structure Monomial where
  coeff : Int
  factors : List Coord

def readCoord : Exact.Certificate.CompactStream.Reader Coord := fun cur => do
  let (i, cur) ← Exact.Certificate.CompactStream.readNat cur
  if h : i < 27 then return (⟨i, h⟩, cur) else none

def readMonomial : Exact.Certificate.CompactStream.Reader Monomial := fun cur => do
  let (c, cur) ← Exact.Certificate.CompactStream.readInt cur
  let (is, cur) ← Exact.Certificate.CompactStream.readList readCoord cur
  return (⟨c, is⟩, cur)

def product {K : Type*} [CommRing K] (x : Coord → K) : List Coord → K
  | [] => 1
  | a :: as => x a * product x as

def evalPoly {K : Type*} [CommRing K] (x : Coord → K) : List Monomial → K
  | [] => 0
  | m :: ms => (m.coeff : K) * product x m.factors + evalPoly x ms

theorem cast_product (x : Coord → ℚ) (fs : List Coord) :
    product (fun i => (x i : ℝ)) fs = (product (K := ℚ) x fs : ℝ) := by
  induction fs with
  | nil => simp [product]
  | cons a as ih => simp only [product, ih, Rat.cast_mul]

theorem cast_evalPoly (x : Coord → ℚ) (ms : List Monomial) :
    evalPoly (fun i => (x i : ℝ)) ms = (evalPoly (K := ℚ) x ms : ℝ) := by
  induction ms with
  | nil => simp [evalPoly]
  | cons m ms ih => simp only [evalPoly, cast_product, ih, Rat.cast_add,
      Rat.cast_mul, Rat.cast_intCast]

/- The finite difference of a product is linear in x-y with mixed
prefix/suffix products for its coefficients. This is an identity on the
whole box, including coincident endpoints. -/
noncomputable def mixed (x y : VectorR) (j : Coord) : List Coord → ℝ
  | [] => 0
  | a :: as => (if a = j then product y as else 0) + x a * mixed x y j as

theorem product_difference (x y : VectorR) (fs : List Coord) :
    product x fs - product y fs = ∑ j, mixed x y j fs * (x j - y j) := by
  induction fs with
  | nil => simp [product, mixed]
  | cons a as ih =>
    simp only [product, mixed, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, ← ih, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring

noncomputable def secant (x y : VectorR) (j : Coord) : List Monomial → ℝ
  | [] => 0
  | m :: ms => (m.coeff : ℝ) * mixed x y j m.factors + secant x y j ms

theorem poly_difference (x y : VectorR) (ms : List Monomial) :
    evalPoly x ms - evalPoly y ms = ∑ j, secant x y j ms * (x j - y j) := by
  induction ms with
  | nil => simp [evalPoly, secant]
  | cons m ms ih =>
    simp only [evalPoly, secant, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, ← ih, ← product_difference]
    ring

def productBox (b : Coord → Bounds) : List Coord → Bounds
  | [] => pointBounds 1
  | a :: as => mulBounds (b a) (productBox b as)

def mixedBox (b : Coord → Bounds) (j : Coord) : List Coord → Bounds
  | [] => pointBounds 0
  | a :: as => addBounds (if a = j then productBox b as else pointBounds 0)
      (mulBounds (b a) (mixedBox b j as))

theorem mixed_eq_zero {x y : VectorR} {j : Coord} {fs : List Coord}
    (h : j ∉ fs) : mixed x y j fs = 0 := by
  induction fs with
  | nil => rfl
  | cons a as ih =>
    have ha : a ≠ j := fun he => h (by simp [he])
    have ht : j ∉ as := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [mixed, ite_eq_right ha, ih ht, mul_zero, add_zero]

def contributingBox (b : Coord → Bounds) (j : Coord) (fs : List Coord) : Bounds :=
  if j ∈ fs then mixedBox b j fs else pointBounds 0

def secantBox (b : Coord → Bounds) (j : Coord) : List Monomial → Bounds
  | [] => pointBounds 0
  | m :: ms => addBounds (mulBounds (pointBounds (m.coeff : ℚ))
      (contributingBox b j m.factors)) (secantBox b j ms)

theorem productBox_contains {x : VectorR} {b : Coord → Bounds}
    (hx : ∀ i, Contains (b i) (x i)) (fs : List Coord) :
    Contains (productBox b fs) (product x fs) := by
  induction fs with
  | nil => simpa [productBox, product] using pointBounds_contains 1
  | cons a as ih => exact mulBounds_contains (hx a) ih

theorem mixedBox_contains {x y : VectorR} {b : Coord → Bounds}
    (hx : ∀ i, Contains (b i) (x i)) (hy : ∀ i, Contains (b i) (y i))
    (j : Coord) (fs : List Coord) : Contains (mixedBox b j fs) (mixed x y j fs) := by
  induction fs with
  | nil => simpa [mixedBox, mixed] using pointBounds_contains 0
  | cons a as ih =>
    apply addBounds_contains _ (mulBounds_contains (hx a) ih)
    by_cases h : a = j
    · simpa only [ite_eq_left h] using productBox_contains hy as
    · simpa only [ite_eq_right h, Rat.cast_zero] using pointBounds_contains 0

theorem secantBox_contains {x y : VectorR} {b : Coord → Bounds}
    (hx : ∀ i, Contains (b i) (x i)) (hy : ∀ i, Contains (b i) (y i))
    (j : Coord) (ms : List Monomial) : Contains (secantBox b j ms) (secant x y j ms) := by
  induction ms with
  | nil => simpa [secantBox, secant] using pointBounds_contains 0
  | cons m ms ih =>
    apply addBounds_contains _ ih
    apply mulBounds_contains
    · simpa only [Rat.cast_intCast] using pointBounds_contains (m.coeff : ℚ)
    · unfold contributingBox
      split
      · exact mixedBox_contains hx hy j m.factors
      · rename_i h
        simpa only [mixed_eq_zero h, Rat.cast_zero] using pointBounds_contains 0

def residualBox (a b : Coord → Coord → Bounds) (i j : Coord) : Bounds :=
  subBounds (pointBounds (if i = j then 1 else 0))
    (Energy.Graph.IntervalMatrixPositive.productBounds a b i j)

theorem residual_contains {a b : Coord → Coord → Bounds} {X Y : Matrix Coord Coord ℝ}
    (hX : ∀ i j, Contains (a i j) (X i j)) (hY : ∀ i j, Contains (b i j) (Y i j))
    (i j : Coord) : Contains (residualBox a b i j) ((1-X*Y) i j) := by
  apply subBounds_contains _ (Energy.Graph.IntervalMatrixPositive.productBounds_contains hX hY i j)
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pointBounds, Contains]

theorem residual_norm {a b : Coord → Coord → Bounds} {X Y : Matrix Coord Coord ℝ}
    (hX : ∀ i j, Contains (a i j) (X i j)) (hY : ∀ i j, Contains (b i j) (Y i j))
    {q : ℚ} (hq : 0 ≤ q)
    (h : ∀ i, ∑ j, absUpper (residualBox a b i j) ≤ q) :
    Exact.Matrix.HarmonicResponse.rowNorm (1-X*Y) ≤ (q : ℝ) := by
  apply Exact.Matrix.HarmonicResponse.rowNorm_le _ (by exact_mod_cast hq)
  intro i
  calc
    ∑ j, |(1-X*Y) i j| ≤ ∑ j, (absUpper (residualBox a b i j) : ℝ) :=
      Finset.sum_le_sum fun j _ => absUpper_sound (residual_contains hX hY i j)
    _ ≤ (q : ℝ) := by exact_mod_cast h i

end DiskCovering.N30.Root
