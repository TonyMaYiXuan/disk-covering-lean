module

public import DiskCovering.Exact.Root.RationalCover

@[expose] public section

/-!
Pure representation of ALL original radial/linked staircase input rows.
The source row index, anchor, majorant choice and radius endpoints are kept.
The check here proves only complete radial-domain coverage.  Analytic point
bounds and the geometry-to-capacity formulas are separate obligations.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircaseInput

open Exact.Root.RationalCover

inductive Family where
  | b12k7 | b13k5 | b12k6
  deriving DecidableEq

/-- Geometric responsibility in a capacity bound; source keys are adapted separately. -/
inductive CapacityRole where
  | ordinaryEdge | blockEndpoint | linkedEndpoint | markedEndpoint
  deriving DecidableEq

structure Cell where
  sourceIndex : ℕ
  anchor : ℚ
  majorant : Bool
  range : Interval

structure Tail where
  sourceIndex : ℕ
  anchor : ℚ
  majorant : Bool
  «from» : ℚ

structure Group where
  family : Family
  role : CapacityRole
  cells : List Cell
  tail : Tail

def Group.check (g : Group) : Bool :=
  chainCheck Cell.range (3 / 5) g.tail.from g.cells

/-- Every real radius from 3/5 onward belongs to an original finite row
or to the original tail.  No floating point partition is used. -/
theorem Group.coverage (g : Group) (hc : g.check = true)
    {d : ℝ} (hd : (3 / 5 : ℝ) ≤ d) :
    (∃ row ∈ g.cells, row.range.Contains d) ∨ (g.tail.from : ℝ) ≤ d := by
  by_cases htail : (g.tail.from : ℝ) ≤ d
  · exact Or.inr htail
  · exact Or.inl (chain_sound Cell.range g.cells (3 / 5) g.tail.from hc
      ⟨by simpa using hd, (lt_of_not_ge htail).le⟩)

inductive LinkedKind where
  | EG | M | N
  deriving DecidableEq

structure RectangleRow where
  sourceIndex : ℕ
  anchor : ℚ
  kind : LinkedKind
  range : Rectangle

def linkedRoot : Rectangle :=
  ⟨⟨3 / 5, 33 / 20⟩, ⟨3 / 5, 33 / 20⟩⟩

end DiskCovering.N19.Lower.Energy.Scalar.StaircaseInput
