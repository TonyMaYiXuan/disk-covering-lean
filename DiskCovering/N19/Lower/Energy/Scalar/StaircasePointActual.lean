module

public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData

@[expose] public section

/-!
Continuous real-domain consequences of all 2846 original finite checks.
The only arguments left below are the actual responsibility angle and
actual radii in the original closed row.  Point values, derivatives and
support-line validity are already discharged by the common checker.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointActual

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles DiskCovering.N19.Lower.Energy.Scalar.StaircaseInput DiskCovering.N19.Lower.Energy.Scalar.StaircasePointProfiles
open DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData

theorem cellDomain_of_physical {role : CapacityRole} {row : Cell} {a d : ℝ}
    (ha : a ∈ domain d) (hd : d ≤ (row.range.upper : ℝ)) :
    a ∈ targetDomain (cellParameters role row) := by
  have hupper : a ∈ domain (row.range.upper : ℝ) := ⟨ha.1, ha.2.trans hd⟩
  cases role <;> cases hm : row.majorant <;>
    simp only [cellParameters, roleKind, hm, targetDomain, ↓reduceIte] <;>
    first | exact hupper | exact ha.1

theorem checked_cell_line {family : Family} {role : CapacityRole}
    {rows : List Cell} {cs : List RowCertificate}
    (hc : checkCells family role rows cs = true) {row : Cell} (hrow : row ∈ rows)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    (coefficient family role : ℝ) * target (cellParameters role row) a +
      (price family role : ℝ) * a + potential family d ≤ (intercept family role : ℝ) := by
  obtain ⟨c, hcheck⟩ := checked_cell hc hrow
  exact cell_sound hcheck (cellDomain_of_physical ha hd.2) hd.1

theorem B12K7.OrdinaryEdge.cell {row : Cell} (hrow : row ∈ StaircaseData.B12K7.ordinaryEdge.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    target (cellParameters .ordinaryEdge row) a + (7 / 2 : ℝ) * a + potential .b12k7 d ≤ 45183 / 100000 := by
  have h := checked_cell_line StaircasePointData.B12K7.OrdinaryEdge.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem B13K5.OrdinaryEdge.cell {row : Cell} (hrow : row ∈ StaircaseData.B13K5.ordinaryEdge.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    target (cellParameters .ordinaryEdge row) a + (17 / 15 : ℝ) * a + potential .b13k5 d ≤ 6393 / 25000 := by
  have h := checked_cell_line StaircasePointData.B13K5.OrdinaryEdge.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem B13K5.BlockEndpoint.cell {row : Cell} (hrow : row ∈ StaircaseData.B13K5.blockEndpoint.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    (2 / 5 : ℝ) * target (cellParameters .blockEndpoint row) a +
      (1 / 3 : ℝ) * a + potential .b13k5 d ≤ 12119 / 100000 := by
  have h := checked_cell_line StaircasePointData.B13K5.BlockEndpoint.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem B13K5.MarkedEndpoint.cell {row : Cell} (hrow : row ∈ StaircaseData.B13K5.markedEndpoint.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    (3 / 5 : ℝ) * target (cellParameters .markedEndpoint row) a +
      (4 / 5 : ℝ) * a + potential .b13k5 d ≤ 10827 / 50000 := by
  have h := checked_cell_line StaircasePointData.B13K5.MarkedEndpoint.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem B12K6.OrdinaryEdge.cell {row : Cell} (hrow : row ∈ StaircaseData.B12K6.ordinaryEdge.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    target (cellParameters .ordinaryEdge row) a + (23093 / 10000 : ℝ) * a + potential .b12k6 d ≤ 34879 / 100000 := by
  have h := checked_cell_line StaircasePointData.B12K6.OrdinaryEdge.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem B12K6.LinkedEndpoint.cell {row : Cell} (hrow : row ∈ StaircaseData.B12K6.linkedEndpoint.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    target (cellParameters .linkedEndpoint row) a + (23093 / 10000 : ℝ) * a + potential .b12k6 d ≤ 4481 / 10000 := by
  have h := checked_cell_line StaircasePointData.B12K6.LinkedEndpoint.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem B12K6.MarkedEndpoint.cell {row : Cell} (hrow : row ∈ StaircaseData.B12K6.markedEndpoint.cells)
    {a d : ℝ} (ha : a ∈ domain d) (hd : row.range.Contains d) :
    target (cellParameters .markedEndpoint row) a + (23093 / 10000 : ℝ) * a + potential .b12k6 d ≤ 4481 / 10000 := by
  have h := checked_cell_line StaircasePointData.B12K6.MarkedEndpoint.cells_checked hrow ha hd
  norm_num [coefficient, price, intercept] at h
  exact h

theorem rectangle_line (i : Fin 1798) {a d z : ℝ}
    (ha : a ∈ linkedDomain d z)
    (hr : (DiskCovering.N19.Lower.Energy.Scalar.StaircaseData.rectangle i).range.Contains d z) :
    target (rectangleParameters (DiskCovering.N19.Lower.Energy.Scalar.StaircaseData.rectangle i)) a +
      (23093 / 10000 : ℝ) * a +
      (potential .b12k6 d + potential .b12k6 z) ≤ 4481 / 10000 := by
  have hmem : DiskCovering.N19.Lower.Energy.Scalar.StaircaseData.rectangle i ∈ DiskCovering.N19.Lower.Energy.Scalar.StaircaseData.rectangleRows.toList := by
    unfold DiskCovering.N19.Lower.Energy.Scalar.StaircaseData.rectangle
    exact Array.getElem_mem_toList _
  obtain ⟨c, hcheck⟩ := checked_rectangle rectangles_checked hmem
  exact rectangle_sound hcheck ⟨ha.1, ha.2.1.trans hr.1.2, ha.2.2.trans hr.2.2⟩ hr.1.1 hr.2.1

theorem B12K7.OrdinaryEdge.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B12K7.ordinaryEdge.tail.from : ℝ) ≤ d) :
    F a + (7 / 2 : ℝ) * a + potential .b12k7 d ≤ 45183 / 100000 := by
  have h := tail_sound StaircasePointData.B12K7.OrdinaryEdge.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

theorem B13K5.OrdinaryEdge.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B13K5.ordinaryEdge.tail.from : ℝ) ≤ d) :
    F a + (17 / 15 : ℝ) * a + potential .b13k5 d ≤ 6393 / 25000 := by
  have h := tail_sound StaircasePointData.B13K5.OrdinaryEdge.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

theorem B13K5.BlockEndpoint.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B13K5.blockEndpoint.tail.from : ℝ) ≤ d) :
    (2 / 5 : ℝ) * G a + (1 / 3 : ℝ) * a + potential .b13k5 d ≤ 12119 / 100000 := by
  have h := tail_sound StaircasePointData.B13K5.BlockEndpoint.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

theorem B13K5.MarkedEndpoint.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B13K5.markedEndpoint.tail.from : ℝ) ≤ d) :
    (3 / 5 : ℝ) * G a + (4 / 5 : ℝ) * a + potential .b13k5 d ≤ 10827 / 50000 := by
  have h := tail_sound StaircasePointData.B13K5.MarkedEndpoint.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

theorem B12K6.OrdinaryEdge.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B12K6.ordinaryEdge.tail.from : ℝ) ≤ d) :
    F a + (23093 / 10000 : ℝ) * a + potential .b12k6 d ≤ 34879 / 100000 := by
  have h := tail_sound StaircasePointData.B12K6.OrdinaryEdge.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

theorem B12K6.LinkedEndpoint.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B12K6.linkedEndpoint.tail.from : ℝ) ≤ d) :
    G a + (23093 / 10000 : ℝ) * a + potential .b12k6 d ≤ 4481 / 10000 := by
  have h := tail_sound StaircasePointData.B12K6.LinkedEndpoint.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

theorem B12K6.MarkedEndpoint.tail {a d : ℝ} (ha : a ∈ Set.Icc 0 A)
    (hd : (StaircaseData.B12K6.markedEndpoint.tail.from : ℝ) ≤ d) :
    G a + (23093 / 10000 : ℝ) * a + potential .b12k6 d ≤ 4481 / 10000 := by
  have h := tail_sound StaircasePointData.B12K6.MarkedEndpoint.tail_checked ha hd
  norm_num [coefficient, price, intercept, tailParameters, target] at h
  exact h

end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointActual
