module

public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Radial.RadialArcCapacity
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The six possible boundary/interior counts

The count is made on the boundary cycle of the actual clipped Voronoi
diagram.  No list of boundary owners, general-position hypothesis, or
one-interval hypothesis is supplied by the caller: `PreparedRadialCover`
and `BoundaryCycle` are the existing geometric constructions.

The intentionally coarse bound `R < 4/11` is sufficient for the integer
classification.  The sharper angle cap used by the N12 certificates is
transported separately in `ActualData`.
-/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (PreparedRadialCover)

open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity

/-- The six families in the contract, in the stated order. -/
inductive Family where
  | b9i1 | b9i2 | b9i3 | b10i1 | b10i2 | b11i1
  deriving DecidableEq, Repr

instance : Fintype Family where
  elems := {.b9i1, .b9i2, .b9i3, .b10i1, .b10i2, .b11i1}
  complete f := by cases f <;> decide

def Family.boundary : Family → ℕ
  | .b9i1 | .b9i2 | .b9i3 => 9
  | .b10i1 | .b10i2 => 10
  | .b11i1 => 11

def Family.interior : Family → ℕ
  | .b9i1 | .b10i1 | .b11i1 => 1
  | .b9i2 | .b10i2 => 2
  | .b9i3 => 3

theorem Family.boundary_ge_nine (f : Family) : 9 ≤ f.boundary := by
  cases f <;> decide

theorem Family.interior_pos (f : Family) : 0 < f.interior := by
  cases f <;> decide

theorem Family.within_twelve (f : Family) : f.boundary + f.interior ≤ 12 := by
  cases f <;> decide

theorem family_of_counts {B I : ℕ}
    (hB : 9 ≤ B) (hI : 1 ≤ I) (hN : B + I ≤ 12) :
    ∃ f : Family, f.boundary = B ∧ f.interior = I := by
  have hcases :
      (B = 9 ∧ I = 1) ∨ (B = 9 ∧ I = 2) ∨ (B = 9 ∧ I = 3) ∨
      (B = 10 ∧ I = 1) ∨ (B = 10 ∧ I = 2) ∨ (B = 11 ∧ I = 1) := by
    omega
  rcases hcases with h | h | h | h | h | h
  · exact ⟨.b9i1, h.1.symm, h.2.symm⟩
  · exact ⟨.b9i2, h.1.symm, h.2.symm⟩
  · exact ⟨.b9i3, h.1.symm, h.2.symm⟩
  · exact ⟨.b10i1, h.1.symm, h.2.symm⟩
  · exact ⟨.b10i2, h.1.symm, h.2.symm⟩
  · exact ⟨.b11i1, h.1.symm, h.2.symm⟩

theorem family_unique {f g : Family}
    (hB : f.boundary = g.boundary) (hI : f.interior = g.interior) : f = g := by
  cases f <;> cases g <;> simp_all [Family.boundary, Family.interior]

/-- Exact rational Taylor check: `sin(3/8)` is greater than `4/11`.
Only a closed Boolean expression is evaluated by the Lean kernel. -/
theorem sin_three_eighths_lower : (4 : ℝ)/11 ≤ Real.sin (3/8) := by
  have h := (Exact.Interval.RationalTrig.sinRadianBounds_sound
    (3/8) (4/11) (3/8) (by decide +kernel)).1
  norm_num at h ⊢
  exact h

theorem arcsin_le_three_eighths {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R ≤ 4/11) : Real.arcsin R ≤ 3/8 := by
  have hdom : R ∈ Set.Icc (-1) 1 := ⟨by linarith, by linarith⟩
  have hadom : (3/8 : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_gt_three]
  exact (Real.arcsin_le_iff_le_sin hdom hadom).2
    (hR.trans sin_three_eighths_lower)

theorem eight_arcsin_lt_pi {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R ≤ 4/11) : 8 * Real.arcsin R < Real.pi := by
  have h := arcsin_le_three_eighths hR0 hR
  linarith [Real.pi_gt_three]

/-- Counts of the actual boundary cells of one prepared cover. -/
theorem actual_boundary_counts {R : ℝ}
    (P : PreparedRadialCover 12 R) (C : BoundaryCycle P.center)
    (hR : R < 4/11) :
    9 ≤ C.count ∧ C.count < P.m ∧ C.count + (P.m - C.count) ≤ 12 := by
  have hhalf : R < 1/2 := by linarith
  have hbudget := eight_arcsin_lt_pi P.cover.1 hR.le
  have hB := boundary_count_gt C P.normalizedCover hhalf 8 hbudget
  have hI := boundary_count_lt_center_count C P.normalizedCover hhalf
  have hN := P.within_budget
  exact ⟨by omega, hI, by omega⟩

theorem actual_six_families {R : ℝ}
    (P : PreparedRadialCover 12 R) (C : BoundaryCycle P.center)
    (hR : R < 4/11) :
    ∃ f : Family, f.boundary = C.count ∧ f.interior = P.m - C.count := by
  obtain ⟨hB, hI, hN⟩ := actual_boundary_counts P C hR
  exact family_of_counts hB (by omega) hN


end DiskCovering.N12.Lower.Classification
