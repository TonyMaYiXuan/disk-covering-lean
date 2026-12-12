module

public import DiskCovering.Energy.Graph.IntegerGramSound
public import DiskCovering.Energy.Graph.PhysicalGram
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.Energy.Graph.Physical
open Geometry.Basic (cross sqNorm)

open DiskCovering.Energy.Graph.IntegerGram

noncomputable section

def coords {n : Nat} (z : Fin n → Point) : Fin (n+n) → ℝ :=
  Fin.addCases (fun i => (z i).1) (fun i => (z i).2)

def twiceArea {n : Nat} (edges : List (Edge n)) (z : Fin n → Point) : ℝ :=
  (edges.map fun e => cross (z e.1) (z e.2)).sum

private theorem coords_castAdd {n : Nat} (z : Fin n → Point) (i : Fin n) :
    coords z (Fin.castAdd n i) = (z i).1 := Fin.addCases_left i

private theorem coords_natAdd {n : Nat} (z : Fin n → Point) (i : Fin n) :
    coords z (Fin.natAdd n i) = (z i).2 := Fin.addCases_right i

private theorem rod_value {n : Nat} (r : Rod n) (z : Fin n → Point) :
    value (rod r) (coords z) = 4*(r.2 : ℝ)*sqDist (z r.1.1) (z r.1.2) := by
  simp only [rod, value_scale, value_append, value_outer, linear, dx, dy,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    coords_castAdd, coords_natAdd, sqDist]
  push_cast
  ring

private theorem diagonal_value {n : Nat} (r : Price n) (z : Fin n → Point) :
    value (diagonal r) (coords z) = 4*(r.2 : ℝ)*sqNorm (z r.1) := by
  simp only [diagonal, value_scale, value_append, value_outer, linear, vx, vy,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    coords_castAdd, coords_natAdd, sqNorm]
  push_cast
  ring

private theorem turn_value {n : Nat} (e : Edge n) (z : Fin n → Point) :
    value (turn e) (coords z) = 2*cross (z e.1) (z e.2) := by
  simp only [turn, value_scale, value_append, value_outer, linear, vx, vy,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    coords_castAdd, coords_natAdd, cross]
  push_cast
  ring

private theorem rod_bound {n : Nat} (rs : List (Rod n)) (z : Fin n → Point) (r : ℝ)
    (h : ∀ e ∈ rs, sqDist (z e.1.1) (z e.1.2) ≤ r^2) :
    value (rs.flatMap rod) (coords z) ≤ 4*((rs.map Prod.snd).sum : Nat)*r^2 := by
  induction rs with
  | nil => simp [value]
  | cons a rest ih =>
    rw [List.flatMap_cons, value_append, rod_value]
    have ha := mul_le_mul_of_nonneg_left (h a List.mem_cons_self)
      (show (0 : ℝ) ≤ 4*(a.2 : ℝ) by positivity)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

private theorem diagonal_sum {n : Nat} (ps : List (Price n)) (z : Fin n → Point)
    (h : ∀ e ∈ ps, sqNorm (z e.1) = 1) :
    value (ps.flatMap diagonal) (coords z) = 4*((ps.map Prod.snd).sum : Int) := by
  induction ps with
  | nil => simp [value]
  | cons a rest ih =>
    rw [List.flatMap_cons, value_append, diagonal_value, h a List.mem_cons_self,
      ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    simp [mul_add]

private theorem turn_sum {n : Nat} (es : List (Edge n)) (z : Fin n → Point) :
    value (es.flatMap turn) (coords z) = 2*twiceArea es z := by
  induction es with
  | nil => simp [value, twiceArea]
  | cons a rest ih =>
    rw [List.flatMap_cons, value_append, turn_value, ih]
    simp [twiceArea, mul_add]

/-- All weighted rods, both oriented cycles and every signed unit price use the same position map. -/
theorem budget {n : Nat} (s : System n) (scaleSq : Int) (cols : List (Vector (n+n)))
    (h : check scaleSq s.form cols = true) (z : Fin n → Point) (r : ℝ)
    (hrods : ∀ e ∈ s.rods, sqDist (z e.1.1) (z e.1.2) ≤ r^2)
    (hunit : ∀ e ∈ s.prices, sqNorm (z e.1) = 1) :
    (s.anchorPrice : ℝ)*(twiceArea s.anchors z / 2) ≤
      ((s.rods.map Prod.snd).sum : Nat)*r^2 + ((s.prices.map Prod.snd).sum : Int) +
      (s.shellPrice : ℝ)*(twiceArea s.shell z / 2) := by
  have hv := check_sound scaleSq s.form cols h (coords z)
  simp only [System.form, value_append, value_scale, Int.cast_neg, Int.cast_natCast,
    turn_sum, diagonal_sum _ _ hunit] at hv
  have hr := rod_bound s.rods z r hrods
  linarith

end
end DiskCovering.Energy.Graph.Physical
