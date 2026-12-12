module

public import DiskCovering.N20.Lower.Candidate.GramBounds

@[expose] public section

/-! The fixed-q0 coordinate chart of the actual 52-vertex, 83-rod system.
Every free Cartesian coordinate is retained.  No modulo indexing or geometric
normalization is used to identify two different vertices.
-/

namespace DiskCovering.N20.Lower.Candidate.CoordinateRows
open Geometry.Basic (dot sqNorm vsub)

open scoped BigOperators Matrix

open Exact.Interval

abbrev Vertex := Fin 52
abbrev Coord := Fin 102
abbrev Rod := Fin 83
abbrev Anchor := Fin 12

def coordinateIndex (v : Vertex) (_hv : v.val ≠ 0) (axis : Fin 2) : Coord :=
  ⟨2 * (v.val - 1) + axis.val, by omega⟩

def vertexOfCoordinate (j : Coord) : Vertex := ⟨j.val / 2 + 1, by omega⟩

def basis (v : Vertex) (axis : Fin 2) (j : Coord) : ℚ :=
  if v.val = 0 then 0 else if j.val = 2 * (v.val - 1) + axis.val then 1 else 0

noncomputable def linear (v : Vertex) (axis : Fin 2) (x : Coord → ℝ) : ℝ :=
  ∑ j, (basis v axis j : ℝ) * x j

noncomputable def lift (x : Coord → ℝ) (v : Vertex) : Point :=
  (linear v 0 x, linear v 1 x)

def vectorOf (d : Vertex → Point) (j : Coord) : ℝ :=
  if j.val % 2 = 0 then (d (vertexOfCoordinate j)).1 else (d (vertexOfCoordinate j)).2

def anchor (i : Anchor) : Vertex := ⟨i.val+1, by omega⟩

theorem linear_zero_vertex (x : Coord → ℝ) (axis : Fin 2) : linear 0 axis x = 0 := by
  simp [linear, basis]

theorem linear_eq (v : Vertex) (hv : v.val ≠ 0) (axis : Fin 2) (x : Coord → ℝ) :
    linear v axis x = x (coordinateIndex v hv axis) := by
  have h (j : Coord) : basis v axis j =
      if j = coordinateIndex v hv axis then 1 else 0 := by
    simp [basis, hv, Fin.ext_iff, coordinateIndex]
  have hr (j : Coord) : (basis v axis j : ℝ) =
      if j = coordinateIndex v hv axis then 1 else 0 := by
    rw [h]
    split_ifs <;> norm_num
  simp [linear, hr, ite_mul]

theorem vertexOfCoordinate_index (v : Vertex) (hv : v.val ≠ 0) (axis : Fin 2) :
    vertexOfCoordinate (coordinateIndex v hv axis) = v := by
  apply Fin.ext
  dsimp [vertexOfCoordinate, coordinateIndex]
  omega

theorem lift_vectorOf (d : Vertex → Point) (hd0 : d 0 = (0, 0)) :
    lift (vectorOf d) = d := by
  funext v
  by_cases hv : v.val = 0
  · have hv' : v = 0 := Fin.ext hv
    subst v
    simp [lift, linear_zero_vertex, hd0]
  · apply Prod.ext
    · change linear v 0 (vectorOf d) = (d v).1
      rw [linear_eq v hv]
      have hm : (coordinateIndex v hv 0).val % 2 = 0 := by
        dsimp [coordinateIndex]; omega
      simp [vectorOf, hm, vertexOfCoordinate_index]
    · change linear v 1 (vectorOf d) = (d v).2
      rw [linear_eq v hv]
      have hm : (coordinateIndex v hv 1).val % 2 ≠ 0 := by
        dsimp [coordinateIndex]; omega
      simp [vectorOf, hm, vertexOfCoordinate_index]

theorem vectorOf_ne_zero (d : Vertex → Point) (hd0 : d 0 = (0, 0)) (hd : d ≠ 0) :
    vectorOf d ≠ 0 := by
  intro hx
  have h := lift_vectorOf d hd0
  rw [hx] at h
  have hz : lift (0 : Coord → ℝ) = 0 := by
    funext v
    simp [lift, linear]
  rw [hz] at h
  exact hd h.symm

def rodRow (edges : Rod → Vertex × Vertex) (axis : Fin 2) (e : Rod) (j : Coord) : ℚ :=
  basis (edges e).1 axis j - basis (edges e).2 axis j

def anchorRow (axis : Fin 2) (a : Anchor) (j : Coord) : ℚ := basis (anchor a) axis j

theorem rodRow_action (edges : Rod → Vertex × Vertex) (axis : Fin 2)
    (e : Rod) (x : Coord → ℝ) :
    (∑ j, (rodRow edges axis e j : ℝ) * x j) =
      linear (edges e).1 axis x - linear (edges e).2 axis x := by
  simp only [rodRow, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, linear]

noncomputable def rodJacobian (edges : Rod → Vertex × Vertex) (z : Vertex → Point)
    (e : Rod) (j : Coord) : ℝ :=
  2 * (((z (edges e).1).1 - (z (edges e).2).1) * (rodRow edges 0 e j : ℝ) +
    ((z (edges e).1).2 - (z (edges e).2).2) * (rodRow edges 1 e j : ℝ))

noncomputable def anchorJacobian (z : Vertex → Point) (a : Anchor) (j : Coord) : ℝ :=
  2 * ((z (anchor a)).1 * (anchorRow 0 a j : ℝ) +
    (z (anchor a)).2 * (anchorRow 1 a j : ℝ))

theorem rodJacobian_action (edges : Rod → Vertex × Vertex) (z : Vertex → Point)
    (e : Rod) (x : Coord → ℝ) :
    (∑ j, rodJacobian edges z e j * x j) =
      DiskCovering.N20.Lower.Candidate.AnchorIsolation.rodDerivative (fun e => (edges e).1) (fun e => (edges e).2)
        z (lift x) e := by
  simp only [rodJacobian, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, rodRow_action]
  dsimp [DiskCovering.N20.Lower.Candidate.AnchorIsolation.rodDerivative, dot, vsub, lift]

theorem anchorJacobian_action (z : Vertex → Point) (a : Anchor) (x : Coord → ℝ) :
    (∑ j, anchorJacobian z a j * x j) =
      DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorDerivative anchor z (lift x) a := by
  simp only [anchorJacobian, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  dsimp [DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorDerivative, dot, lift, linear, anchorRow]

noncomputable def matrix (edges : Rod → Vertex × Vertex) (z : Vertex → Point)
    (w : Rod → ℝ) (mu : Anchor → ℝ) : Matrix Coord Coord ℝ :=
  DiskCovering.N20.Lower.Candidate.GramBounds.augmentedMatrix
    (fun e j => (rodRow edges 0 e j : ℝ)) (fun e j => (rodRow edges 1 e j : ℝ))
    (fun a j => (anchorRow 0 a j : ℝ)) (fun a j => (anchorRow 1 a j : ℝ))
    (rodJacobian edges z) (anchorJacobian z) w mu (9/1000) 200 (11/25000)

theorem matrix_represents (edges : Rod → Vertex × Vertex) (z : Vertex → Point)
    (w : Rod → ℝ) (mu : Anchor → ℝ) (x : Coord → ℝ) :
    DiskCovering.N20.Lower.Candidate.IntervalPositive.quadratic (matrix edges z w mu) x =
      DiskCovering.N20.Lower.Candidate.AnchorIsolation.augmentedForm (fun e => (edges e).1) (fun e => (edges e).2)
        anchor z w mu (9/1000) 200 (11/25000) (lift x) := by
  apply DiskCovering.N20.Lower.Candidate.GramBounds.augmentedMatrix_represents
  · intro e; exact rodRow_action edges 0 e x
  · intro e; exact rodRow_action edges 1 e x
  · intro a; rfl
  · intro a; rfl
  · intro e; exact rodJacobian_action edges z e x
  · intro a; exact anchorJacobian_action z a x

theorem positive_augmented_of_matrix (edges : Rod → Vertex × Vertex) (z : Vertex → Point)
    (w : Rod → ℝ) (mu : Anchor → ℝ) (h : DiskCovering.N20.Lower.Candidate.IntervalPositive.Positive (matrix edges z w mu)) :
    ∀ d : Vertex → Point, d 0 = (0, 0) → d ≠ 0 →
      0 < DiskCovering.N20.Lower.Candidate.AnchorIsolation.augmentedForm (fun e => (edges e).1) (fun e => (edges e).2)
        anchor z w mu (9/1000) 200 (11/25000) d := by
  intro d hd0 hd
  have hp := h (vectorOf d) (vectorOf_ne_zero d hd0 hd)
  rw [matrix_represents, lift_vectorOf d hd0] at hp
  exact hp

def rodJacobianBounds (edges : Rod → Vertex × Vertex)
    (z : Vertex → Fin 2 → Bounds) (e : Rod) (j : Coord) : Bounds :=
  scaleBounds
    (addBounds
      (scaleBounds (subBounds (z (edges e).1 0) (z (edges e).2 0)) (rodRow edges 0 e j))
      (scaleBounds (subBounds (z (edges e).1 1) (z (edges e).2 1)) (rodRow edges 1 e j))) 2

def anchorJacobianBounds (z : Vertex → Fin 2 → Bounds) (a : Anchor) (j : Coord) : Bounds :=
  scaleBounds (addBounds
    (scaleBounds (z (anchor a) 0) (anchorRow 0 a j))
    (scaleBounds (z (anchor a) 1) (anchorRow 1 a j))) 2

def matrixBounds (edges : Rod → Vertex × Vertex) (z : Vertex → Fin 2 → Bounds)
    (w : Rod → Bounds) (mu : Anchor → Bounds) : Matrix Coord Coord Bounds :=
  DiskCovering.N20.Lower.Candidate.GramBounds.augmentedBounds
    (fun e j => pointBounds (rodRow edges 0 e j))
    (fun e j => pointBounds (rodRow edges 1 e j))
    (fun a j => pointBounds (anchorRow 0 a j))
    (fun a j => pointBounds (anchorRow 1 a j))
    (rodJacobianBounds edges z) (anchorJacobianBounds z) w mu (9/1000) 200 (11/25000)

theorem matrixBounds_contains (edges : Rod → Vertex × Vertex)
    (zb : Vertex → Fin 2 → Bounds) (wb : Rod → Bounds) (mb : Anchor → Bounds)
    (z : Vertex → Point) (w : Rod → ℝ) (mu : Anchor → ℝ)
    (hzx : ∀ v, Contains (zb v 0) (z v).1)
    (hzy : ∀ v, Contains (zb v 1) (z v).2)
    (hw : ∀ e, Contains (wb e) (w e))
    (hm : ∀ a, Contains (mb a) (mu a)) :
    ∀ i j, Contains (matrixBounds edges zb wb mb i j) (matrix edges z w mu i j) := by
  have hr : ∀ e j, Contains (rodJacobianBounds edges zb e j) (rodJacobian edges z e j) := by
    intro e j
    have h := scaleBounds_contains (addBounds_contains
      (scaleBounds_contains (subBounds_contains (hzx (edges e).1) (hzx (edges e).2))
        (rodRow edges 0 e j))
      (scaleBounds_contains (subBounds_contains (hzy (edges e).1) (hzy (edges e).2))
        (rodRow edges 1 e j))) 2
    simpa only [rodJacobianBounds, rodJacobian, Rat.cast_ofNat, mul_comm] using h
  have ha : ∀ a j, Contains (anchorJacobianBounds zb a j) (anchorJacobian z a j) := by
    intro a j
    have h := scaleBounds_contains (addBounds_contains
      (scaleBounds_contains (hzx (anchor a)) (anchorRow 0 a j))
      (scaleBounds_contains (hzy (anchor a)) (anchorRow 1 a j))) 2
    simpa only [anchorJacobianBounds, anchorJacobian, Rat.cast_ofNat, mul_comm] using h
  have hh := DiskCovering.N20.Lower.Candidate.GramBounds.augmentedBounds_contains
    (fun e j => pointBounds (rodRow edges 0 e j))
    (fun e j => pointBounds (rodRow edges 1 e j))
    (fun a j => pointBounds (anchorRow 0 a j))
    (fun a j => pointBounds (anchorRow 1 a j))
    (rodJacobianBounds edges zb) (anchorJacobianBounds zb) wb mb (9/1000) 200 (11/25000)
    (fun e j => (rodRow edges 0 e j : ℝ)) (fun e j => (rodRow edges 1 e j : ℝ))
    (fun a j => (anchorRow 0 a j : ℝ)) (fun a j => (anchorRow 1 a j : ℝ))
    (rodJacobian edges z) (anchorJacobian z) w mu
    (fun _ _ => pointBounds_contains _) (fun _ _ => pointBounds_contains _)
    (fun _ _ => pointBounds_contains _) (fun _ _ => pointBounds_contains _)
    hr ha hw hm
  simpa only [matrixBounds, matrix, Rat.cast_div, Rat.cast_ofNat] using hh

def certificate (edges : Rod → Vertex × Vertex) (zb : Vertex → Fin 2 → Bounds)
    (wb : Rod → Bounds) (mb : Anchor → Bounds) (R : Matrix Coord Coord ℚ)
    (L : Matrix Coord Coord Bounds) :
    DiskCovering.N20.Lower.Candidate.IntervalPositive.Certificate 102 :=
  ⟨matrixBounds edges zb wb mb, R, L⟩

/-- End-to-end semantic consumer for a candidate isolation certificate.
All finite interval and matrix work is in `check`; the remaining assumptions
are exactly the reference root equations and the competing rod realization. -/
theorem certified_isolation
    (edges : Rod → Vertex × Vertex) (zb : Vertex → Fin 2 → Bounds)
    (wb : Rod → Bounds) (mb : Anchor → Bounds) (R : Matrix Coord Coord ℚ)
    (L : Matrix Coord Coord Bounds)
    (zStar z : Vertex → Point) (w : Rod → ℝ) (mu : Anchor → ℝ) (t : ℝ)
    (hzx : ∀ v, Contains (zb v 0) (zStar v).1)
    (hzy : ∀ v, Contains (zb v 1) (zStar v).2)
    (hwb : ∀ e, Contains (wb e) (w e)) (hmb : ∀ a, Contains (mb a) (mu a))
    (hc : DiskCovering.N20.Lower.Candidate.IntervalPositive.check (certificate edges zb wb mb R L) = true)
    (hcontact : ∀ e, sqDist (zStar (edges e).1) (zStar (edges e).2) = t)
    (hrod : ∀ e, sqDist (z (edges e).1) (z (edges e).2) ≤ t)
    (hunitStar : ∀ a, sqNorm (zStar (anchor a)) = 1)
    (hunit : ∀ a, sqNorm (z (anchor a)) = 1)
    (hfixed : z 0 = zStar 0)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ a, -(9/1000 : ℝ) ≤ mu a)
    (hs : ∀ d : Vertex → Point, d 0 = (0, 0) →
      (∑ e, w e * DiskCovering.N20.Lower.Candidate.AnchorIsolation.rodDerivative
        (fun e => (edges e).1) (fun e => (edges e).2) zStar d e) +
      (∑ a, mu a * DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorDerivative anchor zStar d a) = 0)
    (hball : DiskCovering.N20.Lower.Candidate.AnchorIsolation.anchorSquare anchor (DiskCovering.N20.Lower.Candidate.AnchorIsolation.displacement z zStar)
      ≤ (11/100 : ℝ)^2) : z = zStar := by
  have hmpos : DiskCovering.N20.Lower.Candidate.IntervalPositive.Positive (matrix edges zStar w mu) :=
    DiskCovering.N20.Lower.Candidate.IntervalPositive.check_sound (certificate edges zb wb mb R L) (matrix edges zStar w mu)
      (matrixBounds_contains edges zb wb mb zStar w mu hzx hzy hwb hmb) hc
  exact DiskCovering.N20.Lower.Candidate.AnchorIsolation.realization_eq_of_anchor_ball
    (fun e => (edges e).1) (fun e => (edges e).2) anchor 0 zStar z w mu
    t (9/1000) 200 (11/25000) (11/100)
    hcontact hrod hunitStar hunit hfixed hw hm (by norm_num) (by norm_num) hs
    (positive_augmented_of_matrix edges zStar w mu hmpos) hball
    DiskCovering.N20.Lower.Candidate.AnchorIsolation.isolation_constants20.le

end DiskCovering.N20.Lower.Candidate.CoordinateRows
