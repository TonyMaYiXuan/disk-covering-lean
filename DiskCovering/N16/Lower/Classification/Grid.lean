module

public import DiskCovering.Geometry.UnitDiskVoronoi.Cells
public import DiskCovering.N16.Lower.Classification.Geometry
public import DiskCovering.N16.Lower.Classification.Perturb
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! A finite angular mesh turns the strict boundary-cell diameter estimate
into a lower bound on the number of cells meeting the unit circle. -/

namespace DiskCovering.N16.Lower.Classification
open Root (radius)
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular exists_finite_general_position_perturbation length sqNorm strict_cover_perturbation_slack unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell closest_cell_exists irredundant_cell_contains_cap unitBoundaryCells unitBoundaryCells_card_lt)
open Geometry.Circle (CircularCap)

open DiskCovering.N16.Root

def boundaryGridSize : ℕ := 4000
def boundaryGridStep : ℚ := 1 / boundaryGridSize
def boundaryGridDiameter : ℕ := 399

def gridClockwise (i j : Fin boundaryGridSize) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else boundaryGridSize - (i.val - j.val)

def gridDistance (i j : Fin boundaryGridSize) : ℕ :=
  min (gridClockwise i j) (gridClockwise j i)

def GridClockwisePath (k j l : Fin boundaryGridSize) : Prop :=
  gridClockwise k j + gridClockwise j l = gridClockwise k l

def gridSignedOffset (p q : Fin boundaryGridSize) : ℤ :=
  if gridClockwise p q < boundaryGridDiameter then
    (gridClockwise p q : ℤ)
  else -(gridClockwise q p : ℤ)

noncomputable def boundaryGridPoint (i : Fin boundaryGridSize) : Point :=
  boundaryPoint ((i.val : ℝ) / boundaryGridSize)

noncomputable def boundaryGridCell {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Finset (Fin boundaryGridSize) := by
  classical
  exact Finset.univ.filter (fun k => VoronoiCell centers i (boundaryGridPoint k))

noncomputable def boundaryGridSampledCells {n : ℕ} (centers : Fin n → Point) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => (boundaryGridCell centers i).Nonempty)

theorem boundaryGridPoint_sqNorm (i : Fin boundaryGridSize) :
    sqNorm (boundaryGridPoint i) = 1 := by
  simpa [boundaryGridPoint] using
    boundaryPoint_sqNorm ((i.val : ℝ) / boundaryGridSize)

theorem boundaryGridTurn_mem_unit_interval (i : Fin boundaryGridSize) :
    0 ≤ (i.val : ℝ) / boundaryGridSize ∧
      (i.val : ℝ) / boundaryGridSize ≤ 1 := by
  constructor
  · positivity
  · apply (div_le_one (by norm_num [boundaryGridSize] :
      (0 : ℝ) < boundaryGridSize)).2
    exact_mod_cast Nat.le_of_lt i.isLt

theorem gridClockwise_add_reverse (i j : Fin boundaryGridSize) :
    gridClockwise i j + gridClockwise j i =
      if i = j then 0 else boundaryGridSize := by
  simp only [gridClockwise]
  by_cases hij : i.val ≤ j.val
  · by_cases hEq : i = j
    · subst j
      simp
    · have hlt : i.val < j.val := by
        have hne : i.val ≠ j.val := fun h => hEq (Fin.ext h)
        omega
      simp [hij, Nat.not_le_of_gt hlt, ite_eq_right hEq]
      omega
  · have hgt : j.val < i.val := by omega
    by_cases hEq : i = j
    · subst j
      simp at hgt
    · simp [not_le_of_gt hgt, le_of_lt hgt, ite_eq_right hEq]
      omega

theorem gridClockwise_lt (i j : Fin boundaryGridSize) :
    gridClockwise i j < boundaryGridSize := by
  have hi := i.isLt
  have hj := j.isLt
  norm_num [boundaryGridSize] at hi hj
  simp only [gridClockwise]
  split_ifs with h
  · omega
  · omega

theorem gridClockwise_injective_left (p : Fin boundaryGridSize)
    {i j : Fin boundaryGridSize}
    (h : gridClockwise p i = gridClockwise p j) : i = j := by
  apply Fin.ext
  simp only [gridClockwise] at h
  by_cases hpi : p.val ≤ i.val <;>
    by_cases hpj : p.val ≤ j.val <;> simp [hpi, hpj] at h <;> omega

theorem gridClockwise_eq_zero_iff {i j : Fin boundaryGridSize} :
    gridClockwise i j = 0 ↔ i = j := by
  constructor
  · intro h
    have h' : gridClockwise i j = gridClockwise i i := by
      simpa [gridClockwise] using h
    exact (gridClockwise_injective_left i h').symm
  · rintro rfl
    simp [gridClockwise]

theorem gridTurnDistance_eq (i j : Fin boundaryGridSize) :
    min |(i.val : ℝ) / boundaryGridSize -
        (j.val : ℝ) / boundaryGridSize|
        (1 - |(i.val : ℝ) / boundaryGridSize -
          (j.val : ℝ) / boundaryGridSize|) =
      (gridDistance i j : ℝ) / boundaryGridSize := by
  by_cases hij : i.val ≤ j.val
  · by_cases heq : i.val = j.val
    · have heqij : i = j := Fin.ext heq
      subst j
      simp [gridDistance, gridClockwise]
    · have hlt : i.val < j.val := by omega
      have hsub : i.val ≤ j.val := le_of_lt hlt
      have hgap :
          |(i.val : ℝ) / boundaryGridSize -
            (j.val : ℝ) / boundaryGridSize| =
            ((j.val - i.val : ℕ) : ℝ) / boundaryGridSize := by
        rw [abs_of_nonpos]
        · rw [Nat.cast_sub hsub]
          ring
        · apply sub_nonpos.mpr
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast hsub) (by norm_num [boundaryGridSize])
      have hsumNat : (j.val - i.val) + (boundaryGridSize - (j.val - i.val)) =
          boundaryGridSize := by omega
      have hsum : ((j.val - i.val : ℕ) : ℝ) +
          ((boundaryGridSize - (j.val - i.val) : ℕ) : ℝ) =
            (boundaryGridSize : ℝ) := by exact_mod_cast hsumNat
      have hcomp :
          1 - ((j.val - i.val : ℕ) : ℝ) / boundaryGridSize =
            ((boundaryGridSize - (j.val - i.val) : ℕ) : ℝ) /
              boundaryGridSize := by
        field_simp [boundaryGridSize]
        norm_num [boundaryGridSize] at *
        linarith [hsum]
      rw [hgap, hcomp]
      simp [gridDistance, gridClockwise, hij, not_le_of_gt hlt,
        Nat.cast_min, min_div_div_right (by norm_num [boundaryGridSize] :
          (0 : ℝ) ≤ boundaryGridSize)]
  · have hlt : j.val < i.val := by omega
    have hsub : j.val ≤ i.val := le_of_lt hlt
    have hgap :
        |(i.val : ℝ) / boundaryGridSize -
          (j.val : ℝ) / boundaryGridSize| =
          ((i.val - j.val : ℕ) : ℝ) / boundaryGridSize := by
      rw [abs_of_nonneg]
      · rw [Nat.cast_sub hsub]
        ring
      · apply sub_nonneg.mpr
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast hsub) (by norm_num [boundaryGridSize])
    have hsumNat : (i.val - j.val) + (boundaryGridSize - (i.val - j.val)) =
        boundaryGridSize := by omega
    have hsum : ((i.val - j.val : ℕ) : ℝ) +
        ((boundaryGridSize - (i.val - j.val) : ℕ) : ℝ) =
          (boundaryGridSize : ℝ) := by exact_mod_cast hsumNat
    have hcomp :
        1 - ((i.val - j.val : ℕ) : ℝ) / boundaryGridSize =
          ((boundaryGridSize - (i.val - j.val) : ℕ) : ℝ) /
            boundaryGridSize := by
      field_simp [boundaryGridSize]
      norm_num [boundaryGridSize] at *
      linarith [hsum]
    rw [hgap, hcomp]
    simp [gridDistance, gridClockwise, hij, le_of_lt hlt,
      Nat.cast_min, min_div_div_right (by norm_num [boundaryGridSize] :
        (0 : ℝ) ≤ boundaryGridSize)]
    rw [min_comm]

theorem gridClockwise_turn_span_le {k l : Fin boundaryGridSize}
    (hshort : gridClockwise k l < boundaryGridDiameter) :
    (gridClockwise k l : ℝ) / boundaryGridSize ≤ 1/2 := by
  have hnat : gridClockwise k l < 399 := by
    simpa [boundaryGridDiameter] using hshort
  have hreal : (gridClockwise k l : ℝ) < 399 := by exact_mod_cast hnat
  have hratio : (gridClockwise k l : ℝ) / boundaryGridSize <
      (399 : ℝ) / boundaryGridSize :=
    (div_lt_div_iff_of_pos_right (by norm_num [boundaryGridSize] :
      (0 : ℝ) < boundaryGridSize)).2 hreal
  have hcap : (399 : ℝ) / boundaryGridSize < 1/2 := by
    norm_num [boundaryGridSize]
  exact hratio.le.trans hcap.le

theorem gridClockwise_rotate (p q r : Fin boundaryGridSize) :
    gridClockwise q r =
      if gridClockwise p q ≤ gridClockwise p r then
        gridClockwise p r - gridClockwise p q
      else boundaryGridSize - (gridClockwise p q - gridClockwise p r) := by
  simp only [gridClockwise]
  by_cases hpq : p.val ≤ q.val <;> by_cases hpr : p.val ≤ r.val <;>
    simp [hpq, hpr] <;> split_ifs <;> omega

theorem gridSignedOffset_spec {p q : Fin boundaryGridSize}
    (h : gridDistance p q < boundaryGridDiameter) :
    (gridClockwise p q < boundaryGridDiameter ∧
        gridSignedOffset p q = (gridClockwise p q : ℤ)) ∨
    (¬ gridClockwise p q < boundaryGridDiameter ∧
        gridClockwise q p < boundaryGridDiameter ∧
        gridSignedOffset p q = -(gridClockwise q p : ℤ)) := by
  by_cases hcw : gridClockwise p q < boundaryGridDiameter
  · left
    exact ⟨hcw, by simp [gridSignedOffset, hcw]⟩
  · right
    have hrev : gridClockwise q p < boundaryGridDiameter := by
      have hmin : gridClockwise p q < boundaryGridDiameter ∨
          gridClockwise q p < boundaryGridDiameter := by
        simpa [gridDistance, min_lt_iff] using h
      exact hmin.resolve_left hcw
    exact ⟨hcw, hrev, by simp [gridSignedOffset, hcw]⟩

theorem gridSignedOffset_mixed_separation {p q r : Fin boundaryGridSize}
    (hqf : gridClockwise p q < boundaryGridDiameter)
    (hrb : gridClockwise r p < boundaryGridDiameter)
    (hrlarge : ¬ gridClockwise p r < boundaryGridDiameter)
    (hqr : gridDistance q r < boundaryGridDiameter) :
    |gridSignedOffset p q - gridSignedOffset p r| < boundaryGridDiameter := by
  have hprne : p ≠ r := by
    intro heq
    subst r
    norm_num [gridClockwise, boundaryGridDiameter] at hrlarge
  have hprsum := gridClockwise_add_reverse p r
  simp [hprne] at hprsum
  have hprlarge : boundaryGridDiameter ≤ gridClockwise p r := by omega
  have hxle : gridClockwise p q ≤ gridClockwise p r := by omega
  have hqrne : q ≠ r := by
    intro heq
    subst r
    exact hrlarge hqf
  have hrotate := gridClockwise_rotate p q r
  have hcwqr : gridClockwise q r = gridClockwise p r - gridClockwise p q := by
    rw [hrotate, ite_eq_left hxle]
  have hsumcoord : gridClockwise p r + gridClockwise r p = boundaryGridSize := hprsum
  have hcwqr' : gridClockwise q r = boundaryGridSize -
      (gridClockwise p q + gridClockwise r p) := by omega
  have hqrrev := gridClockwise_add_reverse q r
  simp [hqrne, hcwqr'] at hqrrev
  have hcwrrq : gridClockwise r q =
      gridClockwise p q + gridClockwise r p := by omega
  have hsumSmall : gridClockwise p q + gridClockwise r p <
      2 * boundaryGridDiameter := by omega
  have hsmallM : gridClockwise p q + gridClockwise r p <
      boundaryGridSize - (gridClockwise p q + gridClockwise r p) := by
    norm_num [boundaryGridSize, boundaryGridDiameter] at hsumSmall ⊢
    omega
  have hmin : gridDistance q r =
      gridClockwise p q + gridClockwise r p := by
    simp [gridDistance, hcwqr', hcwrrq, min_eq_right (le_of_lt hsmallM)]
  have hsumLt : gridClockwise p q + gridClockwise r p <
      boundaryGridDiameter := by
    rw [hmin] at hqr
    exact hqr
  rw [gridSignedOffset, ite_eq_left hqf, gridSignedOffset, ite_eq_right hrlarge]
  have hcast : (gridClockwise p q : ℤ) -
      -(gridClockwise r p : ℤ) =
      ((gridClockwise p q + gridClockwise r p : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, abs_of_nonneg (by positivity)]
  exact_mod_cast hsumLt

theorem gridSignedOffset_pair_separation {p q r : Fin boundaryGridSize}
    (hpq : gridDistance p q < boundaryGridDiameter)
    (hpr : gridDistance p r < boundaryGridDiameter)
    (hqr : gridDistance q r < boundaryGridDiameter) :
    |gridSignedOffset p q - gridSignedOffset p r| < boundaryGridDiameter := by
  rcases gridSignedOffset_spec hpq with ⟨hqf, hq⟩ | ⟨hqlarge, hqb, hq⟩
  · rcases gridSignedOffset_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · rw [hq, hr]
      have hx : (gridClockwise p q : ℤ) < boundaryGridDiameter := by exact_mod_cast hqf
      have hy : (gridClockwise p r : ℤ) < boundaryGridDiameter := by exact_mod_cast hrf
      rw [abs_lt]
      constructor <;> omega
    · exact gridSignedOffset_mixed_separation hqf hrb hrlarge hqr
  · rcases gridSignedOffset_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have hswap := gridSignedOffset_mixed_separation hrf hqb hqlarge
        (by simpa [gridDistance, Nat.min_comm] using hqr)
      simpa [abs_sub_comm] using hswap
    · rw [hq, hr]
      have hx : (gridClockwise q p : ℤ) < boundaryGridDiameter := by exact_mod_cast hqb
      have hy : (gridClockwise r p : ℤ) < boundaryGridDiameter := by exact_mod_cast hrb
      rw [abs_lt]
      constructor <;> omega

theorem gridClockwise_backward_coordinate {p q : Fin boundaryGridSize}
    (hlarge : ¬ gridClockwise p q < boundaryGridDiameter)
    (hback : gridClockwise q p < boundaryGridDiameter) :
    gridClockwise p q = boundaryGridSize - gridClockwise q p := by
  have hne : p ≠ q := by
    intro he
    subst q
    norm_num [gridClockwise, boundaryGridDiameter] at hlarge
  have hsum := gridClockwise_add_reverse p q
  simp [hne] at hsum
  omega

theorem gridClockwise_eq_signed_offset_difference {p q r : Fin boundaryGridSize}
    (hpq : gridDistance p q < boundaryGridDiameter)
    (hpr : gridDistance p r < boundaryGridDiameter)
    (horder : gridSignedOffset p q ≤ gridSignedOffset p r) :
    (gridClockwise q r : ℤ) =
      gridSignedOffset p r-gridSignedOffset p q := by
  rcases gridSignedOffset_spec hpq with ⟨hqf, hq⟩ | ⟨hqlarge, hqb, hq⟩
  · rcases gridSignedOffset_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have horder' := horder
      rw [hq, hr] at horder'
      have hxle : gridClockwise p q ≤ gridClockwise p r := by exact_mod_cast horder'
      have hrotate := gridClockwise_rotate p q r
      have hcw : gridClockwise q r =
          gridClockwise p r-gridClockwise p q := by
        rw [hrotate, ite_eq_left hxle]
      have hcwZ : (gridClockwise q r : ℤ) =
          (gridClockwise p r : ℤ)-(gridClockwise p q : ℤ) := by
        rw [← Nat.cast_sub hxle]
        exact_mod_cast hcw
      rw [hcwZ, hr, hq]
    · have hlarge' : ¬ gridClockwise p r < boundaryGridDiameter := hrlarge
      have hbackPos : 0 < gridClockwise r p := by
        by_contra! hzero
        have hz : gridClockwise r p = 0 := by omega
        have hrp : r = p := gridClockwise_eq_zero_iff.mp hz
        subst r
        exact hlarge' (by norm_num [gridClockwise, boundaryGridDiameter])
      have horder' := horder
      rw [hq, hr] at horder'
      have hfalse : False := by
        have hqnonneg : 0 ≤ (gridClockwise p q : ℤ) := Int.natCast_nonneg _
        have hrpos : (gridClockwise r p : ℤ) > 0 := by exact_mod_cast hbackPos
        have hrneg : -(gridClockwise r p : ℤ) < 0 := neg_lt_zero.mpr hrpos
        omega
      exact hfalse.elim
  · rcases gridSignedOffset_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have hqbackCoord := gridClockwise_backward_coordinate hqlarge hqb
      have horder' := horder
      rw [hq, hr] at horder'
      have hsumSmall : gridClockwise q p + gridClockwise p r <
          2*boundaryGridDiameter := by omega
      have hxgt : gridClockwise p r < gridClockwise p q := by omega
      have hrotate := gridClockwise_rotate p q r
      have hcw : gridClockwise q r =
          boundaryGridSize-(gridClockwise p q-gridClockwise p r) := by
        rw [hrotate, ite_eq_right (by omega)]
      have hcw' : gridClockwise q r =
          gridClockwise q p+gridClockwise p r := by
        omega
      rw [hcw', hq, hr]
      push_cast
      ring
    · have hqbPos : 0 < gridClockwise q p := by
        by_contra! hzero
        have hz : gridClockwise q p = 0 := by omega
        have hqp : q = p := gridClockwise_eq_zero_iff.mp hz
        subst q
        exact hqlarge (by norm_num [gridClockwise, boundaryGridDiameter])
      have hrpPos : 0 < gridClockwise r p := by
        by_contra! hzero
        have hz : gridClockwise r p = 0 := by omega
        have hrp : r = p := gridClockwise_eq_zero_iff.mp hz
        subst r
        exact hrlarge (by norm_num [gridClockwise, boundaryGridDiameter])
      have horder' := horder
      rw [hq, hr] at horder'
      have hbrleZ : (gridClockwise r p : ℤ) ≤
          (gridClockwise q p : ℤ) := by omega
      have hbrle : gridClockwise r p ≤ gridClockwise q p := by exact_mod_cast hbrleZ
      have hxle : gridClockwise p q ≤ gridClockwise p r := by
        rw [gridClockwise_backward_coordinate hqlarge hqb,
          gridClockwise_backward_coordinate hrlarge hrb]
        omega
      have hrotate := gridClockwise_rotate p q r
      have hcw : gridClockwise q r =
          gridClockwise p r-gridClockwise p q := by
        rw [hrotate, ite_eq_left hxle]
      have hcwZ : (gridClockwise q r : ℤ) =
          (gridClockwise p r : ℤ)-(gridClockwise p q : ℤ) := by
        rw [← Nat.cast_sub hxle]
        exact_mod_cast hcw
      have hcoordqZ : (gridClockwise p q : ℤ) =
          (boundaryGridSize : ℤ)-(gridClockwise q p : ℤ) := by
        rw [← Nat.cast_sub (Nat.le_of_lt (gridClockwise_lt q p))]
        exact_mod_cast gridClockwise_backward_coordinate hqlarge hqb
      have hcoordrZ : (gridClockwise p r : ℤ) =
          (boundaryGridSize : ℤ)-(gridClockwise r p : ℤ) := by
        rw [← Nat.cast_sub (Nat.le_of_lt (gridClockwise_lt r p))]
        exact_mod_cast gridClockwise_backward_coordinate hrlarge hrb
      rw [hcwZ, hcoordqZ, hcoordrZ, hq, hr]
      ring

theorem gridClockwisePath_of_signed_order {p q j l : Fin boundaryGridSize}
    (hpq : gridDistance p q < boundaryGridDiameter)
    (hpj : gridDistance p j < boundaryGridDiameter)
    (hpl : gridDistance p l < boundaryGridDiameter)
    (hql : gridDistance q l < boundaryGridDiameter)
    (hqj : gridSignedOffset p q ≤ gridSignedOffset p j)
    (hjl : gridSignedOffset p j ≤ gridSignedOffset p l) :
    GridClockwisePath q j l ∧
      gridClockwise q l < boundaryGridDiameter := by
  have hqjEq := gridClockwise_eq_signed_offset_difference hpq hpj hqj
  have hjlEq := gridClockwise_eq_signed_offset_difference hpj hpl hjl
  have hqlEq := gridClockwise_eq_signed_offset_difference hpq hpl
    (hqj.trans hjl)
  have hpathZ : (gridClockwise q j : ℤ) +
      (gridClockwise j l : ℤ) = (gridClockwise q l : ℤ) := by
    rw [hqjEq, hjlEq, hqlEq]
    ring
  have hpathNat : gridClockwise q j+gridClockwise j l=
      gridClockwise q l := by exact_mod_cast hpathZ
  have hsep := gridSignedOffset_pair_separation hpq hpl hql
  have hsep' : |gridSignedOffset p l-gridSignedOffset p q| <
      boundaryGridDiameter := by simpa [abs_sub_comm] using hsep
  have hnonneg : 0 ≤ gridSignedOffset p l-gridSignedOffset p q :=
    sub_nonneg.mpr (hqj.trans hjl)
  rw [abs_of_nonneg hnonneg] at hsep'
  have hshortZ : (gridClockwise q l : ℤ) < boundaryGridDiameter := by
    rw [hqlEq]
    exact hsep'
  have hshortNat : gridClockwise q l < boundaryGridDiameter := by exact_mod_cast hshortZ
  exact ⟨hpathNat, hshortNat⟩

theorem gridSignedOffset_injective_on {p q r : Fin boundaryGridSize}
    (hpq : gridDistance p q < boundaryGridDiameter)
    (hpr : gridDistance p r < boundaryGridDiameter)
    (heq : gridSignedOffset p q = gridSignedOffset p r) : q = r := by
  rcases gridSignedOffset_spec hpq with ⟨hqf, hq⟩ | ⟨hqlarge, hqb, hq⟩
  · rcases gridSignedOffset_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · have hnat : gridClockwise p q = gridClockwise p r := by
        exact_mod_cast (hq.symm.trans (heq.trans hr))
      exact gridClockwise_injective_left p hnat
    · rw [hq, hr] at heq
      have hq0 : 0 ≤ (gridClockwise p q : ℤ) := Int.natCast_nonneg _
      have hr0 : 0 ≤ (gridClockwise r p : ℤ) := Int.natCast_nonneg _
      have hsum : (gridClockwise p q : ℤ) +
          (gridClockwise r p : ℤ) = 0 := by omega
      have hqzero : gridClockwise p q = 0 := by exact_mod_cast (by omega :
        (gridClockwise p q : ℤ) = 0)
      have hrzero : gridClockwise r p = 0 := by exact_mod_cast (by omega :
        (gridClockwise r p : ℤ) = 0)
      have hpq' : p = q := gridClockwise_eq_zero_iff.mp hqzero
      have hpr' : r = p := gridClockwise_eq_zero_iff.mp hrzero
      exact hpq'.symm.trans hpr'.symm
  · rcases gridSignedOffset_spec hpr with ⟨hrf, hr⟩ | ⟨hrlarge, hrb, hr⟩
    · rw [hq, hr] at heq
      have hq0 : 0 ≤ (gridClockwise q p : ℤ) := Int.natCast_nonneg _
      have hr0 : 0 ≤ (gridClockwise p r : ℤ) := Int.natCast_nonneg _
      have hsum : (gridClockwise q p : ℤ) +
          (gridClockwise p r : ℤ) = 0 := by omega
      have hqzero : gridClockwise q p = 0 := by exact_mod_cast (by omega :
        (gridClockwise q p : ℤ) = 0)
      have hrzero : gridClockwise p r = 0 := by exact_mod_cast (by omega :
        (gridClockwise p r : ℤ) = 0)
      have hpq' : q = p := gridClockwise_eq_zero_iff.mp hqzero
      have hpr' : p = r := gridClockwise_eq_zero_iff.mp hrzero
      exact hpq'.trans hpr'
    · have hnat : gridClockwise q p = gridClockwise r p := by
        have hneg : -(gridClockwise q p : ℤ) =
            -(gridClockwise r p : ℤ) := hq.symm.trans (heq.trans hr)
        exact_mod_cast (neg_inj.mp hneg)
      have hqpne : p ≠ q := by
        intro he
        subst q
        exact hqlarge (by norm_num [gridClockwise, boundaryGridDiameter])
      have hrpne : p ≠ r := by
        intro he
        subst r
        exact hrlarge (by norm_num [gridClockwise, boundaryGridDiameter])
      have hsumq := gridClockwise_add_reverse p q
      have hsumr := gridClockwise_add_reverse p r
      simp [hqpne, hrpne] at hsumq hsumr
      have hcw : gridClockwise p q = gridClockwise p r := by omega
      exact gridClockwise_injective_left p hcw

theorem finite_grid_diameter_card_le (A : Finset (Fin boundaryGridSize))
    (hdiam : ∀ i ∈ A, ∀ j ∈ A,
      gridDistance i j < boundaryGridDiameter) : A.card ≤ boundaryGridDiameter := by
  classical
  by_cases hA : A.Nonempty
  · let p : Fin boundaryGridSize := A.min' hA
    have hp : p ∈ A := by simpa [p] using Finset.min'_mem A hA
    let B : Finset ℤ := A.image (gridSignedOffset p)
    have hinj : Set.InjOn (gridSignedOffset p) A := by
      intro q hq r hr heq
      exact gridSignedOffset_injective_on (hdiam p hp q hq) (hdiam p hp r hr) heq
    have hcard : B.card = A.card := by
      exact Finset.card_image_of_injOn hinj
    have hB : B.Nonempty := by
      exact ⟨gridSignedOffset p p,
        Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    let lo : ℤ := B.min' hB
    let hi : ℤ := B.max' hB
    have hloMem : lo ∈ B := by simpa [lo] using Finset.min'_mem B hB
    have hhiMem : hi ∈ B := by simpa [hi] using Finset.max'_mem B hB
    have hloLe : lo ≤ hi := by
      exact Finset.min'_le B hi hhiMem
    obtain ⟨q, hqA, hqEq⟩ := Finset.mem_image.mp hhiMem
    obtain ⟨r, hrA, hrEq⟩ := Finset.mem_image.mp hloMem
    have hsep := gridSignedOffset_pair_separation
      (hdiam p hp q hqA) (hdiam p hp r hrA) (hdiam q hqA r hrA)
    rw [hqEq, hrEq] at hsep
    have hwidth : hi - lo < boundaryGridDiameter := by
      rw [abs_of_nonneg (sub_nonneg.mpr hloLe)] at hsep
      exact hsep
    have hsubset : B ⊆ Finset.Icc lo hi := by
      intro x hx
      rw [Finset.mem_Icc]
      constructor
      · simpa [lo] using Finset.min'_le B x hx
      · simpa [hi] using Finset.le_max' B x hx
    have hcardIcc : (Finset.Icc lo hi).card ≤ boundaryGridDiameter := by
      rw [Int.card_Icc]
      have hnonneg : 0 ≤ hi + 1 - lo := by omega
      have hcast : ((hi + 1 - lo).toNat : ℤ) ≤ boundaryGridDiameter := by
        rw [Int.toNat_of_nonneg hnonneg]
        omega
      exact_mod_cast hcast
    have : B.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsubset
    omega
  · have hEmpty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [hEmpty]

theorem boundaryGridCell_pair_distance_lt {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    {k l : Fin boundaryGridSize}
    (hk : k ∈ boundaryGridCell centers i)
    (hl : l ∈ boundaryGridCell centers i) :
    gridDistance k l < boundaryGridDiameter := by
  classical
  have hkCell : VoronoiCell centers i (boundaryGridPoint k) :=
    (Finset.mem_filter.mp hk).2
  have hlCell : VoronoiCell centers i (boundaryGridPoint l) :=
    (Finset.mem_filter.mp hl).2
  have hgap := boundary_voronoi_cell_turn_diameter_lt hcover hr i
    ((k.val : ℝ) / boundaryGridSize) ((l.val : ℝ) / boundaryGridSize)
    (boundaryGridTurn_mem_unit_interval k) (boundaryGridTurn_mem_unit_interval l)
    (by simpa [boundaryGridPoint] using hkCell)
    (by simpa [boundaryGridPoint] using hlCell)
  rw [gridTurnDistance_eq k l] at hgap
  have hcap : (boundaryArcTurns : ℝ) <
      (boundaryGridDiameter : ℝ) / boundaryGridSize := by
    norm_num [boundaryArcTurns, boundaryGridDiameter, boundaryGridSize]
  have hgridGap : (gridDistance k l : ℝ) / boundaryGridSize <
      (boundaryGridDiameter : ℝ) / boundaryGridSize := hgap.trans hcap
  have hnatReal : (gridDistance k l : ℝ) < boundaryGridDiameter :=
    (div_lt_div_iff_of_pos_right (by norm_num [boundaryGridSize] :
      (0 : ℝ) < boundaryGridSize)).mp hgridGap
  exact_mod_cast hnatReal

theorem boundaryGridCell_card_le {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n) :
    (boundaryGridCell centers i).card ≤ boundaryGridDiameter := by
  apply finite_grid_diameter_card_le
  intro k hk l hl
  exact boundaryGridCell_pair_distance_lt centers hcover hr i hk hl

theorem boundaryGridCell_interval_closed {n : ℕ}
    (centers : Fin n → Point)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    {i : Fin n} {k j l : Fin boundaryGridSize}
    (hk : k ∈ boundaryGridCell centers i)
    (hl : l ∈ boundaryGridCell centers i)
    (hkj : k.val ≤ j.val) (hjl : j.val ≤ l.val)
    (hspan : l.val-k.val < boundaryGridDiameter) :
    j ∈ boundaryGridCell centers i := by
  classical
  have hkCell : VoronoiCell centers i (boundaryGridPoint k) :=
    (Finset.mem_filter.mp hk).2
  have hlCell : VoronoiCell centers i (boundaryGridPoint l) :=
    (Finset.mem_filter.mp hl).2
  have hkjR : (k.val : ℝ) / boundaryGridSize ≤
      (j.val : ℝ) / boundaryGridSize :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkj)
      (by norm_num [boundaryGridSize])
  have hjlR : (j.val : ℝ) / boundaryGridSize ≤
      (l.val : ℝ) / boundaryGridSize :=
    div_le_div_of_nonneg_right (by exact_mod_cast hjl)
      (by norm_num [boundaryGridSize])
  have hsub : k.val ≤ l.val := hkj.trans hjl
  have hdelta : (l.val : ℝ) / boundaryGridSize -
      (k.val : ℝ) / boundaryGridSize =
      ((l.val-k.val : ℕ) : ℝ) / boundaryGridSize := by
    rw [Nat.cast_sub hsub]
    ring
  have hspanNat : l.val-k.val ≤ 2000 := by
    norm_num [boundaryGridDiameter] at hspan
    omega
  have hspanReal : ((l.val-k.val : ℕ) : ℝ) ≤ 2000 := by
    exact_mod_cast hspanNat
  have hspanR : (l.val : ℝ) / boundaryGridSize -
      (k.val : ℝ) / boundaryGridSize ≤ 1/2 := by
    rw [hdelta]
    calc
      ((l.val-k.val : ℕ) : ℝ) / boundaryGridSize ≤
          2000 / boundaryGridSize :=
        div_le_div_of_nonneg_right hspanReal (by norm_num [boundaryGridSize])
      _ = 1/2 := by norm_num [boundaryGridSize]
  have hcap := boundaryPoint_short_arc_cap hkjR hjlR hspanR
  have hjCell := hnoReturn i (boundaryGridPoint k) (boundaryGridPoint l)
    (boundaryGridPoint_sqNorm k) (boundaryGridPoint_sqNorm l)
    hkCell hlCell (boundaryGridPoint j) hcap
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjCell⟩

theorem boundaryGridPoint_clockwise_path_cap {k j l : Fin boundaryGridSize}
    (hpath : GridClockwisePath k j l)
    (hshort : gridClockwise k l < boundaryGridDiameter) :
    CircularCap (boundaryGridPoint k) (boundaryGridPoint l)
      (boundaryGridPoint j) := by
  by_cases hkl : k.val ≤ l.val
  · have hkjl : k.val ≤ j.val ∧ j.val ≤ l.val := by
      by_cases hkj : k.val ≤ j.val
      · by_cases hjl : j.val ≤ l.val
        · exact ⟨hkj, hjl⟩
        · have hlj : l.val < j.val := by omega
          have heq := hpath
          simp [GridClockwisePath, gridClockwise, hkl, hkj,
            Nat.not_le_of_gt hlj] at heq
          have hshort' : l.val-k.val < 399 := by
            simpa [gridClockwise, hkl, boundaryGridDiameter] using hshort
          norm_num [boundaryGridSize] at heq hshort'
          omega
      · have hjk : j.val < k.val := by omega
        by_cases hjl : j.val ≤ l.val
        · have heq := hpath
          simp [GridClockwisePath, gridClockwise, hkl,
            Nat.not_le_of_gt hjk, hjl] at heq
          norm_num [boundaryGridSize] at heq
          omega
        · have hlj : l.val < j.val := by omega
          have heq := hpath
          simp [GridClockwisePath, gridClockwise, hkl,
            Nat.not_le_of_gt hjk, Nat.not_le_of_gt hlj] at heq
          norm_num [boundaryGridSize] at heq
          omega
    let u : ℝ := (k.val : ℝ) / boundaryGridSize
    let v : ℝ := (l.val : ℝ) / boundaryGridSize
    let w : ℝ := (j.val : ℝ) / boundaryGridSize
    have huw : u ≤ w := by
      dsimp [u, w]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hkjl.1)
        (by norm_num [boundaryGridSize])
    have hwv : w ≤ v := by
      dsimp [w, v]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hkjl.2)
        (by norm_num [boundaryGridSize])
    have hcwNat : gridClockwise k l = l.val-k.val := by
      simp [gridClockwise, hkl]
    have hcwCast : (gridClockwise k l : ℝ) =
        (l.val : ℝ)-(k.val : ℝ) := by
      rw [← Nat.cast_sub hkl]
      exact_mod_cast hcwNat
    have hdelta : v-u = (gridClockwise k l : ℝ)/boundaryGridSize := by
      dsimp [u, v]
      have hfrac : (l.val : ℝ) / boundaryGridSize -
          (k.val : ℝ) / boundaryGridSize =
          ((l.val : ℝ)-(k.val : ℝ)) / boundaryGridSize := by ring
      rw [hfrac, ← hcwCast]
    have hspanR : v-u ≤ 1/2 := by
      rw [hdelta]
      exact gridClockwise_turn_span_le hshort
    have hcap := boundaryPoint_short_arc_cap huw hwv hspanR
    have huPoint : boundaryPoint u = boundaryGridPoint k := by
      rfl
    have hvPoint : boundaryPoint v = boundaryGridPoint l := by
      rfl
    have hwPoint : boundaryPoint w = boundaryGridPoint j := by
      rfl
    rw [← huPoint, ← hvPoint, ← hwPoint]
    exact hcap
  · have hkl' : l.val < k.val := by omega
    by_cases hkj : k.val ≤ j.val
    · let u : ℝ := (k.val : ℝ) / boundaryGridSize
      let v : ℝ := (l.val : ℝ) / boundaryGridSize + 1
      let w : ℝ := (j.val : ℝ) / boundaryGridSize
      have huw : u ≤ w := by
        dsimp [u, w]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hkj)
          (by norm_num [boundaryGridSize])
      have hwv : w ≤ v := by
        dsimp [w, v]
        have hjbound : j.val < boundaryGridSize := j.isLt
        have hsum : (j.val : ℝ) ≤ (l.val : ℝ)+boundaryGridSize := by
          have hjNat : j.val ≤ l.val+boundaryGridSize := by omega
          exact_mod_cast hjNat
        have hdiv := div_le_div_of_nonneg_right hsum
          (by norm_num [boundaryGridSize] : (0 : ℝ) ≤ boundaryGridSize)
        norm_num [boundaryGridSize] at hdiv ⊢
        linarith
      have hcwNat : gridClockwise k l =
          boundaryGridSize-(k.val-l.val) := by
        simp [gridClockwise, Nat.not_le_of_gt hkl']
      have hcwCast : (gridClockwise k l : ℝ) =
          (boundaryGridSize : ℝ)-(k.val : ℝ)+(l.val : ℝ) := by
        rw [hcwNat, Nat.cast_sub (by omega : k.val-l.val ≤ boundaryGridSize),
          Nat.cast_sub (Nat.le_of_lt hkl')]
        ring
      have hdelta : v-u = (gridClockwise k l : ℝ)/boundaryGridSize := by
        dsimp [u, v]
        have hfrac : (l.val : ℝ) / boundaryGridSize + 1 -
            (k.val : ℝ) / boundaryGridSize =
            ((boundaryGridSize : ℝ)-(k.val : ℝ)+(l.val : ℝ)) /
              boundaryGridSize := by
          field_simp [boundaryGridSize]
          ring
        rw [hfrac, ← hcwCast]
      have hspanR : v-u ≤ 1/2 := by
        rw [hdelta]
        exact gridClockwise_turn_span_le hshort
      have hcap := boundaryPoint_short_arc_cap huw hwv hspanR
      have huPoint : boundaryPoint u = boundaryGridPoint k := by
        rfl
      have hvPoint : boundaryPoint v = boundaryGridPoint l := by
        dsimp [v, boundaryGridPoint]
        exact boundaryPoint_period_one _
      have hwPoint : boundaryPoint w = boundaryGridPoint j := by
        rfl
      rw [← huPoint, ← hvPoint, ← hwPoint]
      exact hcap

    · have hjk : j.val < k.val := by omega
      have hjl : j.val ≤ l.val := by
        by_contra hjl
        have hlj : l.val < j.val := by omega
        have heq := hpath
        simp [GridClockwisePath, gridClockwise,
          Nat.not_le_of_gt hjk, Nat.not_le_of_gt hlj, Nat.not_le_of_gt hkl'] at heq
        norm_num [boundaryGridSize] at heq
        have hkM := k.isLt
        have hjM := j.isLt
        have hlM := l.isLt
        norm_num [boundaryGridSize] at hkM hjM hlM
        omega
      let u : ℝ := (k.val : ℝ) / boundaryGridSize
      let v : ℝ := (l.val : ℝ) / boundaryGridSize + 1
      let w : ℝ := (j.val : ℝ) / boundaryGridSize + 1
      have huw : u ≤ w := by
        dsimp [u, w]
        have hkbound : k.val < boundaryGridSize := k.isLt
        have hsum : (k.val : ℝ) ≤ (j.val : ℝ)+boundaryGridSize := by
          have hkNat : k.val ≤ j.val+boundaryGridSize := by omega
          exact_mod_cast hkNat
        have hdiv := div_le_div_of_nonneg_right hsum
          (by norm_num [boundaryGridSize] : (0 : ℝ) ≤ boundaryGridSize)
        norm_num [boundaryGridSize] at hdiv ⊢
        linarith
      have hwv : w ≤ v := by
        dsimp [w, v]
        have hdiv : (j.val : ℝ) / boundaryGridSize ≤
            (l.val : ℝ) / boundaryGridSize :=
          div_le_div_of_nonneg_right (by exact_mod_cast hjl)
            (by norm_num [boundaryGridSize])
        linarith
      have hcwNat : gridClockwise k l =
          boundaryGridSize-(k.val-l.val) := by
        simp [gridClockwise, Nat.not_le_of_gt hkl']
      have hcwCast : (gridClockwise k l : ℝ) =
          (boundaryGridSize : ℝ)-(k.val : ℝ)+(l.val : ℝ) := by
        rw [hcwNat, Nat.cast_sub (by omega : k.val-l.val ≤ boundaryGridSize),
          Nat.cast_sub (Nat.le_of_lt hkl')]
        ring
      have hdelta : v-u = (gridClockwise k l : ℝ)/boundaryGridSize := by
        dsimp [u, v]
        have hfrac : (l.val : ℝ) / boundaryGridSize + 1 -
            (k.val : ℝ) / boundaryGridSize =
            ((boundaryGridSize : ℝ)-(k.val : ℝ)+(l.val : ℝ)) /
              boundaryGridSize := by
          field_simp [boundaryGridSize]
          ring
        rw [hfrac, ← hcwCast]
      have hspanR : v-u ≤ 1/2 := by
        rw [hdelta]
        exact gridClockwise_turn_span_le hshort
      have hcap := boundaryPoint_short_arc_cap huw hwv hspanR
      have huPoint : boundaryPoint u = boundaryGridPoint k := by
        rfl
      have hvPoint : boundaryPoint v = boundaryGridPoint l := by
        dsimp [v, boundaryGridPoint]
        exact boundaryPoint_period_one _
      have hwPoint : boundaryPoint w = boundaryGridPoint j := by
        dsimp [w, boundaryGridPoint]
        exact boundaryPoint_period_one _
      rw [← huPoint, ← hvPoint, ← hwPoint]
      exact hcap

theorem boundaryGridCell_clockwise_path_closed {n : ℕ}
    (centers : Fin n → Point)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    {i : Fin n} {k j l : Fin boundaryGridSize}
    (hk : k ∈ boundaryGridCell centers i)
    (hl : l ∈ boundaryGridCell centers i)
    (hpath : GridClockwisePath k j l)
    (hshort : gridClockwise k l < boundaryGridDiameter) :
    j ∈ boundaryGridCell centers i := by
  classical
  have hkCell : VoronoiCell centers i (boundaryGridPoint k) :=
    (Finset.mem_filter.mp hk).2
  have hlCell : VoronoiCell centers i (boundaryGridPoint l) :=
    (Finset.mem_filter.mp hl).2
  have hcap := boundaryGridPoint_clockwise_path_cap hpath hshort
  have hjCell := hnoReturn i (boundaryGridPoint k) (boundaryGridPoint l)
    (boundaryGridPoint_sqNorm k) (boundaryGridPoint_sqNorm l)
    hkCell hlCell (boundaryGridPoint j) hcap
  change j ∈ Finset.univ.filter
    (fun q => VoronoiCell centers i (boundaryGridPoint q))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjCell⟩

theorem boundaryGridCell_pairwise_short_arc_exists {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    {k l : Fin boundaryGridSize}
    (hk : k ∈ boundaryGridCell centers i)
    (hl : l ∈ boundaryGridCell centers i) :
    gridClockwise k l < boundaryGridDiameter ∨
      gridClockwise l k < boundaryGridDiameter := by
  have hdist := boundaryGridCell_pair_distance_lt centers hcover hr i hk hl
  simpa [gridDistance, min_lt_iff] using hdist

theorem boundaryGridCell_short_arc_closed {n : ℕ}
    (centers : Fin n → Point)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    {i : Fin n} {k j l : Fin boundaryGridSize}
    (hk : k ∈ boundaryGridCell centers i)
    (hl : l ∈ boundaryGridCell centers i)
    (hshortPath :
      (GridClockwisePath k j l ∧
        gridClockwise k l < boundaryGridDiameter) ∨
      (GridClockwisePath l j k ∧
        gridClockwise l k < boundaryGridDiameter)) :
    j ∈ boundaryGridCell centers i := by
  rcases hshortPath with ⟨hpath, hshort⟩ | ⟨hpath, hshort⟩
  · exact boundaryGridCell_clockwise_path_closed centers hnoReturn hk hl hpath hshort
  · exact boundaryGridCell_clockwise_path_closed centers hnoReturn hl hk hpath hshort

theorem boundaryGridCell_is_cyclic_interval {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (i : Fin n) (hA : (boundaryGridCell centers i).Nonempty) :
    ∃ k l, k ∈ boundaryGridCell centers i ∧ l ∈ boundaryGridCell centers i ∧
      gridClockwise k l < boundaryGridDiameter ∧
      ∀ j, j ∈ boundaryGridCell centers i ↔ GridClockwisePath k j l := by
  classical
  let A := boundaryGridCell centers i
  let p : Fin boundaryGridSize := A.min' hA
  have hp : p ∈ A := by simpa [p, A] using Finset.min'_mem A hA
  let B : Finset ℤ := A.image (gridSignedOffset p)
  have hinj : Set.InjOn (gridSignedOffset p) A := by
    intro q hq s hs heq
    exact gridSignedOffset_injective_on
      (boundaryGridCell_pair_distance_lt centers hcover hr i hp hq)
      (boundaryGridCell_pair_distance_lt centers hcover hr i hp hs) heq
  have hB : B.Nonempty := by
    exact ⟨gridSignedOffset p p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  let lo : ℤ := B.min' hB
  let hi : ℤ := B.max' hB
  have hloMem : lo ∈ B := by simpa [lo] using Finset.min'_mem B hB
  have hhiMem : hi ∈ B := by simpa [hi] using Finset.max'_mem B hB
  obtain ⟨k, hkA, hkEq⟩ := Finset.mem_image.mp hloMem
  obtain ⟨l, hlA, hlEq⟩ := Finset.mem_image.mp hhiMem
  have hloLe : lo ≤ hi := Finset.min'_le B hi hhiMem
  have horderKL : gridSignedOffset p k ≤ gridSignedOffset p l := by
    rw [hkEq, hlEq]
    exact hloLe
  have hpk := boundaryGridCell_pair_distance_lt centers hcover hr i hp hkA
  have hpl := boundaryGridCell_pair_distance_lt centers hcover hr i hp hlA
  have hkl := boundaryGridCell_pair_distance_lt centers hcover hr i hkA hlA
  have hsep := gridSignedOffset_pair_separation hpk hpl hkl
  have hsep' : |gridSignedOffset p l-gridSignedOffset p k| <
      boundaryGridDiameter := by
    simpa [abs_sub_comm] using hsep
  have hdiff : gridSignedOffset p l-gridSignedOffset p k <
      boundaryGridDiameter := by
    rw [abs_of_nonneg (sub_nonneg.mpr horderKL)] at hsep'
    exact hsep'
  have hcwEq := gridClockwise_eq_signed_offset_difference hpk hpl horderKL
  have hcwCast : (gridClockwise k l : ℤ) < boundaryGridDiameter := by
    rw [hcwEq]
    exact hdiff
  have hshort : gridClockwise k l < boundaryGridDiameter := by exact_mod_cast hcwCast
  refine ⟨k, l, hkA, hlA, hshort, ?_⟩
  intro j
  constructor
  · intro hj
    have hpj := boundaryGridCell_pair_distance_lt centers hcover hr i hp hj
    have hkj := boundaryGridCell_pair_distance_lt centers hcover hr i hkA hj
    have hjl := boundaryGridCell_pair_distance_lt centers hcover hr i hj hlA
    have horderKJ : gridSignedOffset p k ≤ gridSignedOffset p j := by
      have hm := Finset.min'_le B (gridSignedOffset p j)
        (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      rw [hkEq]
      simpa [lo] using hm
    have horderJL : gridSignedOffset p j ≤ gridSignedOffset p l := by
      have hm := Finset.le_max' B (gridSignedOffset p j)
        (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      rw [hlEq]
      simpa [hi] using hm
    exact (gridClockwisePath_of_signed_order hpk hpj hpl hkl
      horderKJ horderJL).1
  · intro hpath
    exact boundaryGridCell_clockwise_path_closed centers hnoReturn hkA hlA
      hpath hshort

theorem boundaryGrid_forces_eleven {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) :
    11 ≤ (unitBoundaryCells centers).card := by
  classical
  let cells : Finset (Fin n) := unitBoundaryCells centers
  have hgridCover : (Finset.univ : Finset (Fin boundaryGridSize)) ⊆
      cells.biUnion (boundaryGridCell centers) := by
    intro k hk
    have hp : inUnitDisk (boundaryGridPoint k) := by
      apply (unitDisk_iff _).2
      rw [boundaryGridPoint_sqNorm]
    obtain ⟨i, hi⟩ := closest_cell_exists centers (boundaryGridPoint k) hp
    have hiBoundary : i ∈ cells := by
      change i ∈ unitBoundaryCells centers
      simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨boundaryGridPoint k, boundaryGridPoint_sqNorm k, hi⟩
    have hkCell : k ∈ boundaryGridCell centers i := by
      simp [boundaryGridCell, hi]
    exact Finset.mem_biUnion.mpr ⟨i, hiBoundary, hkCell⟩
  have hcardUnion :=
    (Finset.card_le_card hgridCover).trans (Finset.card_biUnion_le)
  have hsum : (∑ i ∈ cells, (boundaryGridCell centers i).card) ≤
      cells.card * boundaryGridDiameter := by
    calc
      (∑ i ∈ cells, (boundaryGridCell centers i).card) ≤
          ∑ i ∈ cells, boundaryGridDiameter := by
        apply Finset.sum_le_sum
        intro i hi
        exact boundaryGridCell_card_le centers hcover hr i
      _ = cells.card * boundaryGridDiameter := by simp
  have hmain : boundaryGridSize ≤ cells.card * boundaryGridDiameter := by
    have hcard := hcardUnion.trans hsum
    have hUniv : (Finset.univ : Finset (Fin boundaryGridSize)).card =
        boundaryGridSize := by
      rw [Finset.card_univ]
      simpa [boundaryGridSize] using Fintype.card_fin boundaryGridSize
    calc
      boundaryGridSize = (Finset.univ : Finset (Fin boundaryGridSize)).card := hUniv.symm
      _ ≤ cells.card * boundaryGridDiameter := hcard
  norm_num [boundaryGridSize, boundaryGridDiameter] at hmain
  by_contra! hnot
  dsimp [cells] at hmain hnot
  have hle : (unitBoundaryCells centers).card ≤ 10 := by omega
  have hprod : (unitBoundaryCells centers).card * boundaryGridDiameter ≤ 10 * 399 :=
    Nat.mul_le_mul_right 399 hle
  norm_num [boundaryGridDiameter] at hprod
  omega

theorem boundaryGridSampledCells_subset_boundaryCells {n : ℕ}
    (centers : Fin n → Point) :
    boundaryGridSampledCells centers ⊆ unitBoundaryCells centers := by
  classical
  intro i hi
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
  have hkCell : VoronoiCell centers i (boundaryGridPoint k) :=
    (Finset.mem_filter.mp hk).2
  change i ∈ Finset.univ.filter
    (fun j => ∃ p, sqNorm p = 1 ∧ VoronoiCell centers j p)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨boundaryGridPoint k, boundaryGridPoint_sqNorm k, hkCell⟩⟩

theorem boundaryGridSampledCells_card_ge_eleven {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) :
    11 ≤ (boundaryGridSampledCells centers).card := by
  classical
  let cells : Finset (Fin n) := boundaryGridSampledCells centers
  have hgridCover : (Finset.univ : Finset (Fin boundaryGridSize)) ⊆
      cells.biUnion (boundaryGridCell centers) := by
    intro k hk
    have hp : inUnitDisk (boundaryGridPoint k) := by
      apply (unitDisk_iff _).2
      rw [boundaryGridPoint_sqNorm]
    obtain ⟨i, hi⟩ := closest_cell_exists centers (boundaryGridPoint k) hp
    have hkCell : k ∈ boundaryGridCell centers i := by
      change k ∈ Finset.univ.filter
        (fun q => VoronoiCell centers i (boundaryGridPoint q))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hiSampled : i ∈ cells := by
      change i ∈ Finset.univ.filter
        (fun j => (boundaryGridCell centers j).Nonempty)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hkCell⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i, hiSampled, hkCell⟩
  have hcardUnion :=
    (Finset.card_le_card hgridCover).trans (Finset.card_biUnion_le)
  have hsum : (∑ i ∈ cells, (boundaryGridCell centers i).card) ≤
      cells.card * boundaryGridDiameter := by
    calc
      (∑ i ∈ cells, (boundaryGridCell centers i).card) ≤
          ∑ i ∈ cells, boundaryGridDiameter := by
        apply Finset.sum_le_sum
        intro i hi
        exact boundaryGridCell_card_le centers hcover hr i
      _ = cells.card * boundaryGridDiameter := by simp
  have hmain : boundaryGridSize ≤ cells.card * boundaryGridDiameter := by
    have hcard := hcardUnion.trans hsum
    have hUniv : (Finset.univ : Finset (Fin boundaryGridSize)).card =
        boundaryGridSize := by
      rw [Finset.card_univ]
      simpa [boundaryGridSize] using Fintype.card_fin boundaryGridSize
    calc
      boundaryGridSize = (Finset.univ : Finset (Fin boundaryGridSize)).card := hUniv.symm
      _ ≤ cells.card * boundaryGridDiameter := hcard
  norm_num [boundaryGridSize, boundaryGridDiameter] at hmain
  by_contra! hnot
  dsimp [cells] at hmain hnot
  have hle : (boundaryGridSampledCells centers).card ≤ 10 := by omega
  have hprod : (boundaryGridSampledCells centers).card * boundaryGridDiameter ≤ 10*399 :=
    Nat.mul_le_mul_right 399 hle
  norm_num [boundaryGridDiameter] at hprod
  omega

/-- Package normalization and the uniform perturbation budget for an
arbitrary strict 16-cover. Any moved subcover that stays in the unit disk
retains coverage, private witnesses, distinct centers, and the Voronoi
no-return property at a slack radius below the candidate. -/
theorem arbitrary_strict_cover_has_stable_irredundant_subcover
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ (∀ i, inUnitDisk (d i)) ∧
      Function.Injective d ∧ (unitBoundaryCells d).card ≤ 15 ∧
      (∃ δ ρ, 0 < δ ∧ r < ρ ∧ ρ < radius ∧
        ∀ moved : Fin m → Point,
          (∀ i, length (vsub (d i) (moved i)) ≤ δ) →
          (∀ i, inUnitDisk (moved i)) →
          covers m moved ρ ∧ PrivateWitnesses moved ρ ∧
            Function.Injective moved ∧
            11 ≤ (unitBoundaryCells moved).card ∧
            (unitBoundaryCells moved).card ≤ 15 ∧
            (∀ i a b, sqNorm a=1 → sqNorm b=1 →
              VoronoiCell moved i a → VoronoiCell moved i b →
              ∀ x, CircularCap a b x → VoronoiCell moved i x)) := by
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj, hboundary, _hnoReturn⟩ :=
    small_cover_reduces_with_boundary_bound hcover hradius
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨δ, ρ, hδ, hrρ, hρradius, hstable⟩ :=
    strict_cover_perturbation_slack hd hprivate hradius
  have hρhalf : 2*ρ < 1 := by
    have hrhalf := radius_twice_lt_one
    nlinarith
  have hρnonneg : 0 ≤ ρ := le_of_lt (lt_of_le_of_lt hd.1 hrρ)
  have hρsmall : ρ^2 < 1 := by
    nlinarith [hρhalf, hρnonneg]
  refine ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj, hboundary,
    ⟨δ, ρ, hδ, hrρ, hρradius, ?_⟩⟩
  intro moved hmove hmovedUnit
  obtain ⟨hmovedCover, hmovedPrivate, hmovedInjective, _⟩ :=
    hstable moved hmove hmovedUnit
  have hsample := boundaryGridSampledCells_card_ge_eleven moved hmovedCover hρradius
  have hsubset := boundaryGridSampledCells_subset_boundaryCells moved
  have hlower : 11 ≤ (unitBoundaryCells moved).card :=
    hsample.trans (Finset.card_le_card hsubset)
  have hupper : (unitBoundaryCells moved).card ≤ 15 := by
    have hlt := unitBoundaryCells_card_lt moved hmovedCover hρhalf
    omega
  refine ⟨hmovedCover, hmovedPrivate, hmovedInjective, hlower, hupper, ?_⟩
  intro i a b ha hb hai hbi x hx
  exact irredundant_cell_contains_cap hmovedCover hmovedPrivate hmovedUnit
    hρsmall i a b ha hb hai hbi x hx

/-- Every strict 16-center counterexample has a nearby irredundant subcover
at a slightly larger radius whose centers are in general position.  The
finite perturbation is small enough to retain coverage, private witnesses,
normalization, and the Voronoi no-return property. -/
theorem arbitrary_strict_cover_has_general_position_subcover
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ (m : ℕ) (ρ : ℝ) (moved : Fin m → Point),
      0 < m ∧ m ≤ 16 ∧ r < ρ ∧ ρ < radius ∧
      covers m moved ρ ∧ PrivateWitnesses moved ρ ∧
      (∀ i, inUnitDisk (moved i)) ∧ Function.Injective moved ∧
      11 ≤ (unitBoundaryCells moved).card ∧
      (unitBoundaryCells moved).card ≤ 15 ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        SitePerturbationCurve.orientation (moved i) (moved j) (moved k) ≠ 0) ∧
      (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ¬ FourPointCocircular (moved i) (moved j) (moved k) (moved l)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        ¬ BoundaryCircumcenter (moved i) (moved j) (moved k)) ∧
      (∀ i a b, sqNorm a=1 → sqNorm b=1 →
        VoronoiCell moved i a → VoronoiCell moved i b →
        ∀ x, CircularCap a b x → VoronoiCell moved i x) := by
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj, _hboundary,
    ⟨δ, ρ, hδ, hrρ, hρradius, hstable⟩⟩ :=
      arbitrary_strict_cover_has_stable_irredundant_subcover hcover hradius
  obtain ⟨moved, hmovedUnit, hmove, hmovedInjective, hmovedNoThree,
    hmovedNoFour, hmovedNoBoundary⟩ :=
      exists_finite_general_position_perturbation d hunit δ hδ
  have hmoveLe : ∀ i, length (vsub (d i) (moved i)) ≤ δ :=
    fun i => (hmove i).le
  obtain ⟨hmovedCover, hmovedPrivate, hmovedStableInj, hBLower, hBUpper,
    hnoReturn⟩ := hstable moved hmoveLe hmovedUnit
  exact ⟨m, ρ, moved, hm, hmn, hrρ, hρradius, hmovedCover, hmovedPrivate,
    hmovedUnit, hmovedInjective, hBLower, hBUpper, hmovedNoThree,
    hmovedNoFour, hmovedNoBoundary, hnoReturn⟩


/-- Four distinct centers cannot tie at one point when no four centers are
cocircular.  In particular, the stable general-position subcover has no
fourfold Voronoi vertex, including at the unit-circle boundary. -/
theorem no_four_way_voronoi_tie_of_no_cocircular
    {m : ℕ} (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {p : Point} {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) (hl : VoronoiCell centers l p) : False := by
  exact Geometry.UnitDiskVoronoi.no_four_way_voronoi_tie_of_no_cocircular
     (m := m) (centers := centers) (hnoFour := hnoFour) (p := p) (i := i) (j := j) (k := k)
     (l := l) (hij := hij) (hik := hik) (hil := hil) (hjk := hjk) (hjl := hjl) (hkl := hkl)
     (hi := hi) (hj := hj) (hk := hk) (hl := hl)


/-- A unit-circle point cannot be tied among three distinct centers if no
triple of centers has its circumcenter on the boundary. -/
theorem no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
    {m : ℕ} (centers : Fin m → Point)
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} (hp : sqNorm p = 1) {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) : False := by
  exact Geometry.UnitDiskVoronoi.no_three_way_boundary_voronoi_tie_of_no_boundary_circumcenter
     (m := m) (centers := centers) (hnoBoundary := hnoBoundary) (p := p) (hp := hp) (i := i)
     (j := j) (k := k) (hij := hij) (hjk := hjk) (hik := hik) (hi := hi) (hj := hj) (hk := hk)


/-- Every interior Voronoi vertex in a generic subcover has exactly three
owners, and their centers form a nondegenerate triangle. -/
theorem triple_voronoi_tie_is_trivalent_interior
    {m : ℕ} (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) :
    sqNorm p < 1 ∧
    SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0 ∧
    ∀ l, VoronoiCell centers l p → l = i ∨ l = j ∨ l = k := by
  exact Geometry.UnitDiskVoronoi.triple_voronoi_tie_is_trivalent_interior
     (m := m) (centers := centers) (hnoThree := hnoThree) (hnoFour := hnoFour)
     (hnoBoundary := hnoBoundary) (p := p) (i := i) (j := j) (k := k) (hij := hij) (hjk := hjk)
     (hik := hik) (hi := hi) (hj := hj) (hk := hk)


theorem small_cover_reduces_with_11_to_15_boundary_cells
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
        VoronoiCell d i a → VoronoiCell d i b →
        ∀ x, CircularCap a b x → VoronoiCell d i x) := by
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj, hBUpper, hnoReturn⟩ :=
    small_cover_reduces_with_boundary_bound hcover hradius
  have hnz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hBLower := @boundaryGrid_forces_eleven m hnz d r hd hradius
  exact ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj,
    hBLower, hBUpper, hnoReturn⟩

theorem small_cover_has_cyclic_grid_boundary_model
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d ∧
      11 ≤ (boundaryGridSampledCells d).card ∧
      boundaryGridSampledCells d ⊆ unitBoundaryCells d ∧
      ((unitBoundaryCells d \ boundaryGridSampledCells d).card ≤ 4) ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∀ i ∈ boundaryGridSampledCells d,
        ∃ k l, k ∈ boundaryGridCell d i ∧ l ∈ boundaryGridCell d i ∧
          gridClockwise k l < boundaryGridDiameter ∧
          ∀ j, j ∈ boundaryGridCell d i ↔ GridClockwisePath k j l) := by
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj, hBLower, hBUpper, hnoReturn⟩ :=
    small_cover_reduces_with_11_to_15_boundary_cells hcover hradius
  have hnz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hsample := @boundaryGridSampledCells_card_ge_eleven m hnz d r hd hradius
  have hsubset := boundaryGridSampledCells_subset_boundaryCells d
  have hmissEq := Finset.card_sdiff_add_card_eq_card hsubset
  have hmiss : (unitBoundaryCells d \ boundaryGridSampledCells d).card ≤ 4 := by
    omega
  have hinterval : ∀ i ∈ boundaryGridSampledCells d,
      ∃ k l, k ∈ boundaryGridCell d i ∧ l ∈ boundaryGridCell d i ∧
        gridClockwise k l < boundaryGridDiameter ∧
        ∀ j, j ∈ boundaryGridCell d i ↔ GridClockwisePath k j l := by
    intro i hi
    exact boundaryGridCell_is_cyclic_interval d hd hradius hnoReturn i
      (Finset.mem_filter.mp hi).2
  exact ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj,
    hsample, hsubset, hmiss, hBUpper, hinterval⟩




