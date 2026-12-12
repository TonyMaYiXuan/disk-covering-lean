module

public import DiskCovering.N30.Lower.Classification.UnifiedKernels.HermitianBudget

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms
open Geometry.Basic (cross dot sqDist_eq sqNorm)

open Energy.Schur.Exact.HermitianSchur DiskCovering.N30.Lower.Classification.UnifiedKernels.HermitianBudget

variable {n : ℕ}

/-- One coefficient of the Hermitian block in the supplied order of its physical points. -/
structure Entry (n : ℕ) where
  a : Fin n
  b : Fin n
  re : ℚ
  im : ℚ

def Entry.terms (e : Entry n) : Terms n :=
  if e.a = e.b then [(e.re, .norm e.a)]
  else [(e.re, .norm e.a), (e.re, .norm e.b), (-e.re, .rod e.a e.b),
    (-2*e.im, .cross e.a e.b)]

noncomputable def Entry.value (e : Entry n) (z : Fin n → Point) : ℝ :=
  if e.a = e.b then (e.re : ℝ) * sqNorm (z e.a)
  else 2 * ((e.re : ℝ) * dot (z e.a) (z e.b) - (e.im : ℝ) * cross (z e.a) (z e.b))

theorem Entry.eval_terms (e : Entry n) (z : Fin n → Point) :
    eval z e.terms = e.value z := by
  by_cases h : e.a = e.b
  · simp [Entry.terms, Entry.value, h, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval]
  · simp [Entry.terms, Entry.value, h, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, sqDist_eq]
    ring

def blockTerms : List (Entry n) → Terms n
  | [] => []
  | e :: es => e.terms ++ blockTerms es

theorem eval_block (entries : List (Entry n)) (z : Fin n → Point) :
    eval z (blockTerms entries) = (entries.map (fun e => e.value z)).sum := by
  induction entries with
  | nil => simp [blockTerms, eval]
  | cons e es ih => simp [blockTerms, eval_append, Entry.eval_terms, ih]

/-- The physical upper bound can be supplied directly at the common covering upper radius.
An equality row with zero budget also admits a negative multiplier. -/
def blockRow (entries : List (Entry n)) (price budget : ℚ) (tight : Bool) : Row n :=
  ⟨blockTerms entries, price, 0, budget, tight⟩

theorem block_realizes (entries : List (Entry n)) (price budget U : ℚ) (tight : Bool)
    (z : Fin n → Point)
    (upper : (entries.map (fun e => e.value z)).sum ≤ (budget : ℝ) * (U : ℝ)^2)
    (exactRow : tight = true → (entries.map (fun e => e.value z)).sum = (budget : ℝ) * (U : ℝ)^2) :
    Realizes U z (blockRow entries price budget tight) := by
  simpa [Realizes, blockRow, HermitianBudget.Row.ceiling, eval_block] using And.intro upper exactRow

/-- Directed adjacent actual pins, in their physical positive polygon orientation. -/
def polygon (chord : ℚ) : List (Fin n × Fin n) → Terms n
  | [] => []
  | (a,b) :: es => (1/2, .cross a b) :: (chord/4, .rod a b) :: polygon chord es

theorem eval_polygon (chord : ℚ) (edges : List (Fin n × Fin n)) (z : Fin n → Point) :
    eval z (polygon chord edges) =
      (edges.map (fun e => cross (z e.1) (z e.2) / 2 + (chord : ℝ)/4 * sqDist (z e.1) (z e.2))).sum := by
  induction edges with
  | nil => simp [polygon, eval]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp [polygon, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, ih]
    ring

end DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms
