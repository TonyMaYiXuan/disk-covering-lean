module

public import DiskCovering.N20.Root.IntegerArithmetic
public import DiskCovering.N20.Root.Data
public import DiskCovering.Exact.Matrix.SparseAccum

@[expose] public section

/-! Integer representation for testing a sparse 20-disc root row.  All arrays
are materialized from the one retained polynomial table and original root
data.  Equivalence with Checker.check is a separate proof obligation. -/
namespace DiskCovering.N20.Root.IntegerRuntime

open Quadratic IntegerArithmetic

def qx : ℤ := 10^90
def qy : ℤ := 10^80

structure Prepared where
  center : Array ℤ
  inverse : Array (Array ℤ)
  rows : Array (Polynomial 198)
  values : Array ℤ
  masses : Array ℤ

def zeroPolynomial : Polynomial 198 := ⟨0, [], []⟩

def prepare : Prepared :=
  let center := Data.midpointNumerators
  let rows := Array.ofFn PolynomialData.polynomials
  let x := fun i : Fin 198 => center.getD i.val 0
  let values := Array.ofFn fun i : Fin 198 => valueNumerator (rows.getD i.val zeroPolynomial) x qx
  let masses := Array.ofFn fun i : Fin 198 => curvatureNumerator (rows.getD i.val zeroPolynomial)
  ⟨center, Data.inverseNumerators, rows, values, masses⟩

/-- The three unscaled integer quantities U, V and W for a single row. -/
def Prepared.components (p : Prepared) (i : Fin 198) : ℤ × ℤ × ℤ :=
  let y := p.inverse.getD i.val #[]
  let x := fun j : Fin 198 => p.center.getD j.val 0
  let jac := (List.finRange 198).foldl (fun a k =>
    Exact.Matrix.SparseAccum.sparseFold a (derivativeTerms (p.rows.getD k.val zeroPolynomial) x qx (y.getD k.val 0)))
    (Array.replicate 198 0)
  let u := (List.finRange 198).foldl (fun acc j =>
    acc + |(if i = j then qy * qx else 0) - jac.getD j.val 0|) 0
  let v := |(List.finRange 198).foldl (fun acc k =>
    acc + y.getD k.val 0 * p.values.getD k.val 0) 0|
  let w := (List.finRange 198).foldl (fun acc k =>
    acc + |y.getD k.val 0| * p.masses.getD k.val 0) 0
  (u, v, w)

/-- Exploration predicate for the correction and contraction thresholds
at radii 10⁻⁸⁰ and 10⁻⁶⁰; equivalence with the rational checker is pending. -/
def Prepared.rowBounds (p : Prepared) (i : Fin 198) : Bool :=
  let (u, v, w) := p.components i
  decide (2 * 10^80 * v ≤ qy * qx^2) &&
    decide (2 * 10^60 * u + 2 * qx * w ≤ 10^60 * qy * qx)

end DiskCovering.N20.Root.IntegerRuntime
