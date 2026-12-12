module

public import DiskCovering.N19.Lower.Residual.HalfGeometryCertificate
public import DiskCovering.N19.Lower.Residual.RowSemantics

@[expose] public section

/-!
A single semantic interpreter for every row class of the original half
model.  A finite plan checks every rational coefficient against the
original input rows.  The semantic proof evaluates the forms on the Gram
matrix of the same actual planar points.  A missing, extra, reordered or
altered row is rejected by equality of the complete arrays.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics
open DiskCovering.Geometry.Basic (cross dot dot_comm dot_self sqNorm)

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.SourceModel DiskCovering.N19.Lower.Residual.Hexagon.GramDual DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate
open scoped BigOperators

def node (j : Fin 3) : Fin 9 := ⟨j.val + 2, by omega⟩
def basis (axis : Fin 2) : Fin 9 := ⟨axis.val, by omega⟩
def support (j : Fin 3) : Fin 9 := ⟨6 + j.val, by omega⟩

def rodLeft : Fin 6 → Fin 9 := ![4, 2, 6, 7, 5, 3]
def rodRight : Fin 6 → Fin 9 := ![5, 6, 7, 5, 8, 8]
def rodBound (i : Fin 6) : ℚ := if i = 2 then 4 else 1

def traceUpper (g : GeometryData) : Fin 9 → ℚ :=
  ![1, 1, g.rUpper ^ 2, g.sUpper ^ 2, g.normUpper 2, g.vNormUpper ^ 2,
    (g.rUpper + 1) ^ 2, (g.vNormUpper + 1) ^ 2, (g.sUpper + 1) ^ 2]

def projection (g : GeometryData) : Form 9 3 :=
  combination [((0, 5), g.normal 0), ((1, 5), g.normal 1)]
def side (g : GeometryData) : Form 9 3 :=
  combination [((0, 5), -g.normal 1), ((1, 5), g.normal 0)]
def opposite : Form 9 3 :=
  combination [((5, 5), 1), ((2, 2), 1), ((3, 3), 1), ((4, 4), 1),
    ((2, 3), 2), ((2, 4), -2), ((3, 4), -2), ((2, 5), -2),
    ((3, 5), -2), ((4, 5), 2)]

inductive LeTag where
  | coordinateUpper (j : Fin 3) (axis : Fin 2)
  | coordinateLower (j : Fin 3) (axis : Fin 2)
  | coordinateNorm (j : Fin 3)
  | normUpper (j : Fin 3)
  | normLower (j : Fin 3)
  | uwUpper | uwLower
  | rod (i : Fin 6)
  | opposite | vLower
  | projectionLower | projectionUpper | sideUpper | sideLower | sectorNorm
  | supportLower (j : Fin 3)
  | trace (i : Fin 9)
  | capacity (j : Fin 3) (line : ℕ)
  deriving DecidableEq, Repr

inductive EqTag where
  | basis0 | basis1 | orthogonal
  | coordinate (j : Fin 3) (axis : Fin 2)
  | unitFirst | unitSecond | equalDistance
  deriving DecidableEq, Repr

def LeTag.row (g : GeometryData) (lines : Array CapacityLine) : LeTag → Row
  | .coordinateUpper j axis => ⟨gram (basis axis) (node j), g.coordinateUpper j axis⟩
  | .coordinateLower j axis => ⟨(gram (basis axis) (node j)).scale (-1), -g.coordinateLower j axis⟩
  | .coordinateNorm j =>
      ⟨combination [((node j, node j), 1),
        ((0, node j), -(g.coordinateLower j 0 + g.coordinateUpper j 0)),
        ((1, node j), -(g.coordinateLower j 1 + g.coordinateUpper j 1))],
        -(g.coordinateLower j 0 * g.coordinateUpper j 0 +
          g.coordinateLower j 1 * g.coordinateUpper j 1)⟩
  | .normUpper j => ⟨gram (node j) (node j), g.normUpper j⟩
  | .normLower j => ⟨(gram (node j) (node j)).scale (-1), -g.normLower j⟩
  | .uwUpper => ⟨gram 2 3, g.uwUpper⟩
  | .uwLower => ⟨(gram 2 3).scale (-1), -g.uwLower⟩
  | .rod i => ⟨distance (rodLeft i) (rodRight i), rodBound i⟩
  | .opposite => ⟨HalfRowSemantics.opposite.scale (-1), -1⟩
  | .vLower => ⟨(gram 5 5).scale (-1), -(3 / 5 : ℚ) ^ 2⟩
  | .projectionLower => ⟨(projection g).scale (-1), -g.projectionLower⟩
  | .projectionUpper => ⟨projection g, g.projectionUpper⟩
  | .sideUpper => ⟨difference (side g) ((projection g).scale g.tangentUpper), 0⟩
  | .sideLower => ⟨difference ((side g).scale (-1)) ((projection g).scale g.tangentUpper), 0⟩
  | .sectorNorm => ⟨difference ((gram 5 5).scale (g.cosineLower ^ 2))
      ((projection g).scale (g.projectionLower + g.projectionUpper)),
      -g.projectionLower * g.projectionUpper⟩
  | .supportLower j => ⟨(gram (support j) (support j)).scale (-1), -64 / 25⟩
  | .trace i => ⟨gram i i, traceUpper g i⟩
  | .capacity j line => capacityRow j (lines[line]?.getD ⟨0, 0⟩)

def EqTag.row (g : GeometryData) : EqTag → Row
  | .basis0 => ⟨gram 0 0, 1⟩
  | .basis1 => ⟨gram 1 1, 1⟩
  | .orthogonal => ⟨gram 0 1, 0⟩
  | .coordinate j axis => ⟨gram (basis axis) (node j), g.coordinateLower j axis⟩
  | .unitFirst => ⟨distance 4 2, 1⟩
  | .unitSecond => ⟨distance 4 3, 1⟩
  | .equalDistance => ⟨combination
      [((5, 5), 1), ((5, 8), -2), ((3, 3), -1), ((3, 8), 2)], 0⟩

def LeTag.valid (lines : Array CapacityLine) : LeTag → Bool
  | .capacity _ line => decide (line < lines.size)
  | _ => true

def EqTag.valid (g : GeometryData) : EqTag → Bool
  | .coordinate j axis => decide (g.coordinateLower j axis = g.coordinateUpper j axis)
  | _ => true

structure Plan where
  leTags : Array LeTag
  eqTags : Array EqTag
  deriving DecidableEq, Repr

def check (rows : Rows) (g : GeometryData) (lines : Array CapacityLine) (plan : Plan) : Bool :=
  plan.leTags.all (LeTag.valid lines) && plan.eqTags.all (EqTag.valid g) &&
    decide (rows.leRows = plan.leTags.map (LeTag.row g lines)) &&
    decide (rows.eqRows = plan.eqTags.map (EqTag.row g))

noncomputable section

private theorem cast_ite (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl

theorem gram_eval (i j : Fin 9) (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    (gram i j).eval v cap = dot (v i) (v j) := by
  classical
  unfold gram
  split_ifs with hij
  · subst j
    simp [sparseForm, GramDual.Form.eval, Prod.mk.injEq, ite_and, cast_ite]
  · simp [sparseForm, GramDual.Form.eval, Prod.mk.injEq, ite_and, cast_ite, eq_comm,
      Finset.sum_add_distrib, add_mul, dot_comm]; ring

private theorem fold_eval (terms : List GramEntry) (acc : Form 9 3)
    (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    (terms.foldl (fun a e => a.add ((gram e.1.1 e.1.2).scale e.2)) acc).eval v cap =
      acc.eval v cap + (terms.map (fun e => (e.2 : ℝ) * dot (v e.1.1) (v e.1.2))).sum := by
  induction terms generalizing acc with
  | nil => simp
  | cons e terms ih =>
      simp only [List.foldl_cons, ih, GramDual.Form.eval_add, GramDual.Form.eval_scale, gram_eval,
        List.map_cons, List.sum_cons]
      ring

theorem combination_eval (terms : List GramEntry) (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    (combination terms).eval v cap =
      (terms.map (fun e => (e.2 : ℝ) * dot (v e.1.1) (v e.1.2))).sum := by
  simpa only [combination, zeroObjective_eval, zero_add] using fold_eval terms zeroObjective v cap

theorem difference_eval (a b : Form 9 3) (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    (difference a b).eval v cap = a.eval v cap - b.eval v cap := by
  simp only [difference, GramDual.Form.eval_add, GramDual.Form.eval_scale, Rat.cast_neg, Rat.cast_one]
  ring

theorem distance_eval (i j : Fin 9) (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    (distance i j).eval v cap = sqDist (v i) (v j) := by
  rw [distance, combination_eval]
  norm_num
  nlinarith [DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.distance_row (v i) (v j)]

theorem capacity_eval (j : Fin 3) (line : CapacityLine) (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    (capacityRow j line).form.eval v cap = cap j - (line.slope : ℝ) * sqNorm (v (support j)) := by
  classical
  simp [capacityRow, sparseForm, GramDual.Form.eval, Prod.mk.injEq, ite_and, cast_ite,
    eq_comm, support, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self]; ring

/-- Geometric facts about the actual nine source vectors.  The constructor
in HalfRealization derives them from the true half configuration and the
checked interval geometry; no Gram/PSD realization is assumed. -/
structure GeometricFacts (g : GeometryData) (lines : Array CapacityLine)
    (v : Fin 9 → Point) (cap : Fin 3 → ℝ) : Prop where
  basis0 : v 0 = (1, 0)
  basis1 : v 1 = (0, 1)
  coordinate : ∀ j axis, DiskCovering.Exact.Interval.Contains (coordinateBox g j axis)
    (if axis = 0 then (v (node j)).1 else (v (node j)).2)
  norm : ∀ j, DiskCovering.Exact.Interval.Contains (normBox g j) (sqNorm (v (node j)))
  uw : DiskCovering.Exact.Interval.Contains (uwBox g) (dot (v 2) (v 3))
  unitFirst : sqDist (v 4) (v 2) = 1
  unitSecond : sqDist (v 4) (v 3) = 1
  rod : ∀ i, sqDist (v (rodLeft i)) (v (rodRight i)) ≤ (rodBound i : ℝ)
  equalDistance : sqDist (v 5) (v 8) = sqDist (v 3) (v 8)
  opposite : 1 ≤ sqDist (v 5) ((v 2).1 + (v 3).1 - (v 4).1, (v 2).2 + (v 3).2 - (v 4).2)
  vLower : (3 / 5 : ℝ) ^ 2 ≤ sqNorm (v 5)
  projectionLower : (g.projectionLower : ℝ) ≤ dot (normal g) (v 5)
  projectionUpper : dot (normal g) (v 5) ≤ (g.projectionUpper : ℝ)
  sides : cross (normal g) (v 5) ≤ (g.tangentUpper : ℝ) * dot (normal g) (v 5) ∧
    -cross (normal g) (v 5) ≤ (g.tangentUpper : ℝ) * dot (normal g) (v 5)
  sectorNorm : (g.cosineLower : ℝ) ^ 2 * sqNorm (v 5) -
    ((g.projectionLower : ℝ) + (g.projectionUpper : ℝ)) * dot (normal g) (v 5) ≤
      -(g.projectionLower : ℝ) * (g.projectionUpper : ℝ)
  supportLower : ∀ j, (64 / 25 : ℝ) ≤ sqNorm (v (support j))
  trace : ∀ i, sqNorm (v i) ≤ (traceUpper g i : ℝ)
  capacity : ∀ j line, line ∈ lines →
    cap j ≤ (line.slope : ℝ) * sqNorm (v (support j)) + (line.intercept : ℝ)

theorem basis_dot {g : GeometryData} {lines : Array CapacityLine}
    {v : Fin 9 → Point} {cap : Fin 3 → ℝ} (h : GeometricFacts g lines v cap)
    (axis : Fin 2) (i : Fin 9) :
    dot (v (basis axis)) (v i) = if axis = 0 then (v i).1 else (v i).2 := by
  fin_cases axis <;> simp [basis, h.basis0, h.basis1, dot]

theorem projection_eval {g : GeometryData} {lines : Array CapacityLine}
    {v : Fin 9 → Point} {cap : Fin 3 → ℝ} (h : GeometricFacts g lines v cap) :
    (projection g).eval v cap = dot (normal g) (v 5) := by
  simp [projection, combination_eval, h.basis0, h.basis1, normal, dot]

theorem side_eval {g : GeometryData} {lines : Array CapacityLine}
    {v : Fin 9 → Point} {cap : Fin 3 → ℝ} (h : GeometricFacts g lines v cap) :
    (side g).eval v cap = cross (normal g) (v 5) := by
  simp [side, combination_eval, h.basis0, h.basis1, normal, dot, cross]; ring

theorem opposite_eval (v : Fin 9 → Point) (cap : Fin 3 → ℝ) :
    opposite.eval v cap = sqDist (v 5)
      ((v 2).1 + (v 3).1 - (v 4).1, (v 2).2 + (v 3).2 - (v 4).2) := by
  rw [opposite, combination_eval]
  norm_num
  nlinarith [DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.opposite_center_row (v 2) (v 3) (v 4) (v 5)]

theorem leTag_sound {g : GeometryData} {lines : Array CapacityLine}
    {v : Fin 9 → Point} {cap : Fin 3 → ℝ} (h : GeometricFacts g lines v cap)
    (tag : LeTag) (hc : tag.valid lines = true) :
    (tag.row g lines).form.eval v cap ≤ ((tag.row g lines).rhs : ℝ) := by
  cases tag with
  | coordinateUpper j axis =>
      simpa only [LeTag.row, gram_eval, basis_dot h, coordinateBox] using (h.coordinate j axis).2
  | coordinateLower j axis =>
      have hh := (h.coordinate j axis).1
      dsimp only [coordinateBox] at hh
      simp only [LeTag.row, GramDual.Form.eval_scale, gram_eval, basis_dot h, Rat.cast_neg, Rat.cast_one]
      linarith
  | coordinateNorm j =>
      have hx := h.coordinate j 0
      have hy := h.coordinate j 1
      simp only [↓reduceIte] at hx hy
      have hh := DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.coordinate_norm_row (v (node j)) hx hy
      simp only [LeTag.row, combination_eval, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Rat.cast_one, Rat.cast_neg, Rat.cast_add, Rat.cast_mul]
      rw [h.basis0, h.basis1, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self]
      dsimp [dot] at ⊢
      dsimp [coordinateBox, DiskCovering.Exact.Interval.Contains] at hh
      linarith
  | normUpper j => simpa only [LeTag.row, gram_eval, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self, normBox] using (h.norm j).2
  | normLower j =>
      have hh := (h.norm j).1
      dsimp only [normBox] at hh
      simp only [LeTag.row, GramDual.Form.eval_scale, gram_eval, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self, Rat.cast_neg, Rat.cast_one]
      linarith
  | uwUpper => simpa only [LeTag.row, gram_eval, uwBox] using h.uw.2
  | uwLower =>
      have hh := h.uw.1
      dsimp only [uwBox] at hh
      simp only [LeTag.row, GramDual.Form.eval_scale, gram_eval, Rat.cast_neg, Rat.cast_one]
      linarith
  | rod i => simpa only [LeTag.row, distance_eval] using h.rod i
  | opposite =>
      simp only [LeTag.row, GramDual.Form.eval_scale, opposite_eval, Rat.cast_neg, Rat.cast_one]
      linarith [h.opposite]
  | vLower =>
      simp only [LeTag.row, GramDual.Form.eval_scale, gram_eval, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self,
        Rat.cast_neg, Rat.cast_one, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
      linarith [h.vLower]
  | projectionLower =>
      simp only [LeTag.row, GramDual.Form.eval_scale, projection_eval h, Rat.cast_neg, Rat.cast_one]
      linarith [h.projectionLower]
  | projectionUpper => simpa only [LeTag.row, projection_eval h] using h.projectionUpper
  | sideUpper =>
      simp only [LeTag.row, difference_eval, side_eval h, GramDual.Form.eval_scale, projection_eval h, Rat.cast_zero]
      linarith [h.sides.1]
  | sideLower =>
      simp only [LeTag.row, difference_eval, side_eval h, GramDual.Form.eval_scale, projection_eval h,
        Rat.cast_zero, Rat.cast_neg, Rat.cast_one]
      linarith [h.sides.2]
  | sectorNorm =>
      simpa only [LeTag.row, difference_eval, GramDual.Form.eval_scale, gram_eval,
        DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self, projection_eval h, Rat.cast_pow, Rat.cast_add,
        Rat.cast_neg, Rat.cast_mul] using h.sectorNorm
  | supportLower j =>
      simp only [LeTag.row, GramDual.Form.eval_scale, gram_eval, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self,
        Rat.cast_neg, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
      linarith [h.supportLower j]
  | trace i => simpa only [LeTag.row, gram_eval, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.dot_self] using h.trace i
  | capacity j line =>
      have hi : line < lines.size := of_decide_eq_true hc
      have hm : lines[line]?.getD ⟨0, 0⟩ ∈ lines := by
        simpa only [Array.getElem?_eq_getElem hi, Option.getD_some] using Array.getElem_mem hi
      have hh := h.capacity j _ hm
      change (capacityRow j (lines[line]?.getD ⟨0, 0⟩)).form.eval v cap ≤
        ((lines[line]?.getD ⟨0, 0⟩).intercept : ℝ)
      rw [capacity_eval]
      linarith

theorem eqTag_sound {g : GeometryData} {lines : Array CapacityLine}
    {v : Fin 9 → Point} {cap : Fin 3 → ℝ} (h : GeometricFacts g lines v cap)
    (tag : EqTag) (hc : tag.valid g = true) :
    (tag.row g).form.eval v cap = ((tag.row g).rhs : ℝ) := by
  cases tag with
  | basis0 => simp [EqTag.row, gram_eval, h.basis0, dot]
  | basis1 => simp [EqTag.row, gram_eval, h.basis1, dot]
  | orthogonal => simp [EqTag.row, gram_eval, h.basis0, h.basis1, dot]
  | coordinate j axis =>
      have he : g.coordinateLower j axis = g.coordinateUpper j axis := of_decide_eq_true hc
      have hh := h.coordinate j axis
      simp only [DiskCovering.Exact.Interval.Contains, coordinateBox, ← he] at hh
      simpa only [EqTag.row, gram_eval, basis_dot h] using le_antisymm hh.2 hh.1
  | unitFirst => simpa only [EqTag.row, distance_eval, Rat.cast_one] using h.unitFirst
  | unitSecond => simpa only [EqTag.row, distance_eval, Rat.cast_one] using h.unitSecond
  | equalDistance =>
      have hh := DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.equal_distance_row _ _ _ h.equalDistance
      simp only [EqTag.row, combination_eval, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
        Rat.cast_ofNat]
      linarith

/-- Every actual row is proved.  The plan check compares the complete
original coefficient arrays; it is not a hash or a source-status flag. -/
theorem build_sound {rows : Rows} {g : GeometryData} {lines : Array CapacityLine}
    {plan : Plan} (hc : check rows g lines plan = true)
    {v : Fin 9 → Point} {cap : Fin 3 → ℝ} (h : GeometricFacts g lines v cap)
    (objective : Form 9 3) : Feasible (rows.problem objective) v cap := by
  obtain ⟨h123, heq⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h12, hle⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨hvalidLe, hvalidEq⟩ := Bool.and_eq_true_iff.mp h12
  have hleRows : rows.leRows = plan.leTags.map (LeTag.row g lines) := of_decide_eq_true hle
  have heqRows : rows.eqRows = plan.eqTags.map (EqTag.row g) := of_decide_eq_true heq
  constructor
  · intro i
    have hm : rows.leRows[i.val] ∈ plan.leTags.map (LeTag.row g lines) := by
      rw [← hleRows]
      exact Array.getElem_mem i.isLt
    obtain ⟨tag, htag, he⟩ := Array.mem_map.mp hm
    have ht := leTag_sound h tag (Array.all_eq_true_iff_forall_mem.mp hvalidLe tag htag)
    change (rows.leRows[i.val]).form.eval v cap ≤ ((rows.leRows[i.val]).rhs : ℝ)
    simpa only [he] using ht
  · intro i
    have hm : rows.eqRows[i.val] ∈ plan.eqTags.map (EqTag.row g) := by
      rw [← heqRows]
      exact Array.getElem_mem i.isLt
    obtain ⟨tag, htag, he⟩ := Array.mem_map.mp hm
    have ht := eqTag_sound h tag (Array.all_eq_true_iff_forall_mem.mp hvalidEq tag htag)
    change (rows.eqRows[i.val]).form.eval v cap = ((rows.eqRows[i.val]).rhs : ℝ)
    simpa only [he] using ht

end
end DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics
