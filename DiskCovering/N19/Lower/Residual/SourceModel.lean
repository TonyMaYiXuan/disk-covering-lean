module

public import DiskCovering.N19.Lower.Residual.HalfInput
public import DiskCovering.N19.Lower.Residual.HalfCapacityData
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
Exact Lean construction of the N19 half-model linear row system from geometric
interval data.  Interval validity for planar realizations is proved in
`HalfGeometryCertificate.geometry_sound`, `HalfRowSemantics` interprets every
row, and `HalfRealization` binds that interpretation to the planar points.
-/
namespace DiskCovering.N19.Lower.Residual.Hexagon.SourceModel

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.GramDual

structure GeometryData where
  coordinateLower : Fin 3 → Fin 2 → ℚ
  coordinateUpper : Fin 3 → Fin 2 → ℚ
  normLower : Fin 3 → ℚ
  normUpper : Fin 3 → ℚ
  uwLower : ℚ
  uwUpper : ℚ
  normal : Fin 2 → ℚ
  cosineLower : ℚ
  projectionLower : ℚ
  projectionUpper : ℚ
  tangentUpper : ℚ
  vNormUpper : ℚ
  rUpper : ℚ
  sUpper : ℚ

def GeometryFacts (g : GeometryData) : Prop :=
  (∀ j axis, g.coordinateLower j axis ≤ g.coordinateUpper j axis) ∧
  (∀ j, 0 ≤ g.normLower j ∧ g.normLower j ≤ g.normUpper j) ∧
  (g.normal 0) ^ 2 + (g.normal 1) ^ 2 = 1 ∧
  0 < g.cosineLower ∧ g.cosineLower ≤ 1 ∧
  g.projectionLower = (3 / 5) * g.cosineLower ∧
  g.projectionLower ≤ g.projectionUpper ∧
  0 ≤ g.tangentUpper ∧
  1 - g.cosineLower ^ 2 ≤ g.tangentUpper ^ 2 * g.cosineLower ^ 2 ∧
  1 ≤ g.vNormUpper ∧ g.normUpper 2 ≤ (g.vNormUpper - 1) ^ 2 ∧
  0 ≤ g.rUpper ∧ 0 ≤ g.sUpper ∧
  (g.rUpper + 1) ^ 2 < 25 ∧ (g.vNormUpper + 1) ^ 2 < 25 ∧
  (g.sUpper + 1) ^ 2 < 25

instance (g : GeometryData) : Decidable (GeometryFacts g) := by
  unfold GeometryFacts
  infer_instance

def checkGeometry (g : GeometryData) : Bool := decide (GeometryFacts g)

theorem geometry_sound (g : GeometryData) (hc : checkGeometry g = true) : GeometryFacts g :=
  of_decide_eq_true hc

/-- The source packed entry g(i,j), interpreted symmetrically. -/
def gram (i j : Fin 9) : Form 9 3 :=
  if i = j then sparseForm [((i, j), 1)] (fun _ => 0)
  else sparseForm [((i, j), 1 / 2), ((j, i), 1 / 2)] (fun _ => 0)

def combination (terms : List GramEntry) : Form 9 3 :=
  terms.foldl (fun a e => a.add ((gram e.1.1 e.1.2).scale e.2)) zeroObjective

def difference (a b : Form 9 3) : Form 9 3 := a.add (b.scale (-1))

def distance (i j : Fin 9) : Form 9 3 :=
  combination [((i, i), 1), ((j, j), 1), ((i, j), -2)]

/-- This pure constructor follows the source row order exactly, including
coordinate equalities, all nine redundant trace bounds and all capacity
lines.  Its equality with the literal actual rows is separately checked. -/
def build (g : GeometryData) (lines : Array CapacityLine) : Rows := Id.run do
  let mut eq : Array Row := #[⟨gram 0 0, 1⟩, ⟨gram 1 1, 1⟩, ⟨gram 0 1, 0⟩]
  let mut le : Array Row := #[]
  for j in List.finRange 3 do
    let node : Fin 9 := ⟨j.val + 2, by omega⟩
    let mut normUpper : Form 9 3 := zeroObjective
    let mut normConstant : ℚ := 0
    for axis in List.finRange 2 do
      let basis : Fin 9 := ⟨axis.val, by omega⟩
      let lo := g.coordinateLower j axis
      let hi := g.coordinateUpper j axis
      if lo = hi then
        eq := eq.push ⟨gram basis node, lo⟩
      else
        le := le.push ⟨gram basis node, hi⟩
        le := le.push ⟨(gram basis node).scale (-1), -lo⟩
      normUpper := normUpper.add ((gram basis node).scale (lo + hi))
      normConstant := normConstant + lo * hi
    le := le.push ⟨difference (gram node node) normUpper, -normConstant⟩
    le := le.push ⟨gram node node, g.normUpper j⟩
    le := le.push ⟨(gram node node).scale (-1), -g.normLower j⟩
  le := le.push ⟨gram 2 3, g.uwUpper⟩
  le := le.push ⟨(gram 2 3).scale (-1), -g.uwLower⟩
  eq := eq.push ⟨distance 4 2, 1⟩
  eq := eq.push ⟨distance 4 3, 1⟩
  for term in ([((4, 5), 1), ((2, 6), 1), ((6, 7), 4),
      ((7, 5), 1), ((5, 8), 1), ((3, 8), 1)] : List GramEntry) do
    le := le.push ⟨distance term.1.1 term.1.2, term.2⟩
  eq := eq.push ⟨combination [((5, 5), 1), ((5, 8), -2),
    ((3, 3), -1), ((3, 8), 2)], 0⟩
  let opposite := combination [((5, 5), 1), ((2, 2), 1), ((3, 3), 1),
    ((4, 4), 1), ((2, 3), 2), ((2, 4), -2), ((3, 4), -2),
    ((2, 5), -2), ((3, 5), -2), ((4, 5), 2)]
  le := le.push ⟨opposite.scale (-1), -1⟩
  le := le.push ⟨(gram 5 5).scale (-1), -(3 / 5 : ℚ) ^ 2⟩
  let projection := combination [((0, 5), g.normal 0), ((1, 5), g.normal 1)]
  let side := combination [((0, 5), -g.normal 1), ((1, 5), g.normal 0)]
  le := le.push ⟨projection.scale (-1), -g.projectionLower⟩
  le := le.push ⟨projection, g.projectionUpper⟩
  le := le.push ⟨difference side (projection.scale g.tangentUpper), 0⟩
  le := le.push ⟨difference (side.scale (-1)) (projection.scale g.tangentUpper), 0⟩
  le := le.push ⟨difference ((gram 5 5).scale (g.cosineLower ^ 2))
    (projection.scale (g.projectionLower + g.projectionUpper)),
    -g.projectionLower * g.projectionUpper⟩
  for i in ([6, 7, 8] : List (Fin 9)) do
    le := le.push ⟨(gram i i).scale (-1), -64 / 25⟩
  let upper : Fin 9 → ℚ := ![1, 1, g.rUpper ^ 2, g.sUpper ^ 2,
    g.normUpper 2, g.vNormUpper ^ 2, (g.rUpper + 1) ^ 2,
    (g.vNormUpper + 1) ^ 2, (g.sUpper + 1) ^ 2]
  for i in List.finRange 9 do
    le := le.push ⟨gram i i, upper i⟩
  return ⟨le ++ capacityRows lines, eq⟩

/-- Equality is decided over every rational coefficient, not over names,
hashes, floating-point residuals, or a reported solver status. -/
def check (g : GeometryData) (lines : Array CapacityLine) (rows : Rows) : Bool :=
  decide (rows = build g lines)

theorem sound (g : GeometryData) (lines : Array CapacityLine) (rows : Rows)
    (hc : check g lines rows = true) : rows = build g lines :=
  of_decide_eq_true hc

/-- The box source coordinates also bind the reconstructed r and s caps. -/
def checkBox (g : GeometryData) (input : Input) : Bool :=
  decide (g.rUpper = input.boxUpper 0 ∧ g.sUpper = input.boxUpper 1 ∧
    g.coordinateLower 0 0 = input.boxLower 0 ∧
    g.coordinateUpper 0 0 = input.boxUpper 0 ∧
    g.coordinateLower 0 1 = 0 ∧ g.coordinateUpper 0 1 = 0 ∧
    g.normLower 0 = (input.boxLower 0) ^ 2 ∧
    g.normUpper 0 = (input.boxUpper 0) ^ 2 ∧
    g.normLower 1 = (input.boxLower 1) ^ 2 ∧
    g.normUpper 1 = (input.boxUpper 1) ^ 2)

end DiskCovering.N19.Lower.Residual.Hexagon.SourceModel

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData

/-- One shared expansion of the original capacity lines into ordered Gram rows. -/
def rows : Array DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Row := DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.capacityRows lines

theorem row_count : rows.size = 135 := by simp [rows, DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.capacityRows, line_count]

end DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData
