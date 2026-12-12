module

public import DiskCovering.N14.Lower.Classification.Constants
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.CentralPatch.AffineCarrier
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-!
The unconditional continuous part of the N14 reduction already supported by
the common geometry library: from an arbitrary strict competing cover to an
actual, irredundant, radially normalized cover and its genuine owner cycle.
The cardinality is allowed to decrease.  No padding, symmetry, proposed face
table, supported inner cycle, or Hamiltonian conclusion is assumed here.
-/

namespace DiskCovering.N14.Lower.Classification
open Geometry.Basic (PreparedRadialCover length prepare_strict_radial_cover sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open scoped BigOperators
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

/-- A real finite cover and its actual boundary-owner cycle.  Both are
geometric data, separate from every finite certificate. -/
structure ActualBoundaryData (ρ : ℝ) where
  prepared : PreparedRadialCover 14 ρ
  cycle : BoundaryCycle prepared.center

namespace ActualBoundaryData
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

abbrev boundaryCount : ℕ := D.cycle.count

def innerCount : ℕ := D.prepared.m - D.boundaryCount

/-- The responsibility fraction is measured in full turns. -/
def responsibility (i : Fin D.boundaryCount) : ℝ :=
  D.cycle.turns i.succ - D.cycle.turns i.castSucc

theorem responsibility_pos (i : Fin D.boundaryCount) :
    0 < D.responsibility i := D.cycle.arc_span_pos i

theorem responsibility_sum :
    (∑ i : Fin D.boundaryCount, D.responsibility i) = 1 :=
  D.cycle.turn_gap_sum

theorem boundaryCount_eq_actual_owners :
    D.boundaryCount = D.prepared.toPreparedCover.boundaryOwners.card :=
  D.cycle.count_eq_boundary_card

theorem boundaryCount_le_actual_sites :
    D.boundaryCount ≤ D.prepared.m := by
  rw [D.boundaryCount_eq_actual_owners]
  simpa using Finset.card_le_univ D.prepared.toPreparedCover.boundaryOwners

theorem boundary_add_inner :
    D.boundaryCount + D.innerCount = D.prepared.m := by
  have h := D.boundaryCount_le_actual_sites
  dsimp only [innerCount]
  omega

theorem actual_count_budget :
    D.boundaryCount + D.innerCount ≤ 14 := by
  rw [D.boundary_add_inner]
  exact D.prepared.within_budget

theorem responsibility_lt_cap (hρ : ρ < radiusMajorant)
    (i : Fin D.boundaryCount) :
    D.responsibility i < responsibilityCap := by
  have hρhalf : ρ < 1 / 2 :=
    hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num))
  have hsin := D.cycle.halfArc_sine_le D.prepared.normalizedCover
    hρhalf D.prepared.cover i
  have hhalfpos := D.cycle.halfArc_pos i
  have hhalfhi := D.cycle.halfArc_lt_pi_div_six
    D.prepared.normalizedCover hρhalf i
  have hcap0 : 0 < Real.pi * responsibilityCap :=
    mul_pos Real.pi_pos responsibilityCap_pos
  have hcaphi : Real.pi * responsibilityCap < Real.pi / 2 := by
    have hh := mul_lt_mul_of_pos_left
      responsibilityCap_lt_one_ninth Real.pi_pos
    nlinarith [Real.pi_pos]
  by_contra! hnot
  have harg : Real.pi * responsibilityCap ≤ D.cycle.halfArc i := by
    change Real.pi * responsibilityCap ≤ Real.pi * D.responsibility i
    exact mul_le_mul_of_nonneg_left hnot Real.pi_pos.le
  have hmono := Real.monotoneOn_sin
    (show Real.pi * responsibilityCap ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hcaphi.le⟩)
    (show D.cycle.halfArc i ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    harg
  exact (not_lt_of_ge (hmono.trans hsin))
    (hρ.trans radiusMajorant_lt_sin_responsibilityCap)

/-- At least ten genuine owners follow from the responsibility sum and the
exact cap.  This does not assume a prescribed number of boundary cells. -/
theorem ten_le_boundaryCount (hρ : ρ < radiusMajorant) :
    10 ≤ D.boundaryCount := by
  have hsum : (1 : ℝ) ≤ (D.boundaryCount : ℝ) * responsibilityCap := by
    calc
      1 = ∑ i : Fin D.boundaryCount, D.responsibility i :=
        D.responsibility_sum.symm
      _ ≤ ∑ _i : Fin D.boundaryCount, responsibilityCap :=
        Finset.sum_le_sum (fun i _ => (D.responsibility_lt_cap hρ i).le)
      _ = (D.boundaryCount : ℝ) * responsibilityCap := by simp
  by_contra! hn
  have hnNat : D.boundaryCount ≤ 9 := by omega
  have hnReal : (D.boundaryCount : ℝ) ≤ 9 := by exact_mod_cast hnNat
  have hprod := mul_le_mul_of_nonneg_right hnReal responsibilityCap_pos.le
  have hstrict : (9 : ℝ) * responsibilityCap < 1 := by
    norm_num [responsibilityCap, responsibilityCapRat]
  linarith

theorem innerCount_le_four (hρ : ρ < radiusMajorant) :
    D.innerCount ≤ 4 := by
  have hB := D.ten_le_boundaryCount hρ
  have hN := D.actual_count_budget
  omega

theorem innerCount_pos (hρ : ρ < radiusMajorant) :
    0 < D.innerCount := by
  have hhalf : 2 * ρ < 1 := by
    have h := hρ.trans radiusMajorant_lt_one_third
    linarith
  have hcount := D.prepared.toPreparedCover.boundary_count_lt hhalf
  rw [← D.boundaryCount_eq_actual_owners] at hcount
  dsimp only [innerCount]
  omega

/-- Every real face is the full three-owner Voronoi face from the common
library.  Its same witness supplies all three rods. -/
theorem actual_face_rods (f : D.prepared.toPreparedCover.Face)
    {i : Fin D.prepared.m} (hi : i ∈ f.val) :
    sqDist (D.prepared.toPreparedCover.faceWitness f) (D.prepared.center i) ≤ ρ ^ 2 :=
  D.prepared.toPreparedCover.faceWitness_rods f hi

theorem actual_face_strict_rods {R : ℝ} (hρR : ρ < R)
    (f : D.prepared.toPreparedCover.Face) {i : Fin D.prepared.m} (hi : i ∈ f.val) :
    sqDist (D.prepared.toPreparedCover.faceWitness f) (D.prepared.center i) < R ^ 2 := by
  have hn := D.prepared.cover.1
  have hsq : ρ ^ 2 < R ^ 2 := by nlinarith
  exact (D.actual_face_rods f hi).trans_lt hsq

theorem actual_face_equal_distance (f : D.prepared.toPreparedCover.Face)
    {i j : Fin D.prepared.m} (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (D.prepared.toPreparedCover.faceWitness f) (D.prepared.center i) =
      sqDist (D.prepared.toPreparedCover.faceWitness f) (D.prepared.center j) :=
  D.prepared.toPreparedCover.faceWitness_equal_distance f hi hj

/-- There are at least three actual inner labels. The carrier is obtained
from the same covering, and the three labels belong to one genuine face. -/
theorem three_le_innerCount (hρ : ρ < radiusMajorant) :
    3 ≤ D.innerCount := by
  classical
  let C := D.prepared.toPreparedCover
  obtain ⟨f, hf⟩ := Geometry.CentralPatch.AffineCarrier.inner_face_exists C
    (hρ.trans radiusMajorant_lt_one_third)
  have hsub : f.val ⊆ Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center := by
    intro i hi
    exact Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (hf i hi)
  have hcard := Finset.card_le_card hsub
  rw [f.card] at hcard
  have htotal := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card C.center
  have hB := D.boundaryCount_eq_actual_owners
  have hBI := D.boundary_add_inner
  change D.boundaryCount = (unitBoundaryCells C.center).card at hB
  change D.boundaryCount + D.innerCount = C.m at hBI
  omega

/-- Before capacity is used, only the two boundary counts and the indicated
small number of genuine inner sites remain. No dummy site is introduced. -/
theorem boundary_inner_cases (hρ : ρ < radiusMajorant) :
    (D.boundaryCount = 10 ∧ (D.innerCount = 3 ∨ D.innerCount = 4)) ∨
    (D.boundaryCount = 11 ∧ D.innerCount = 3) := by
  have hB := D.ten_le_boundaryCount hρ
  have hI := D.three_le_innerCount hρ
  have htotal := D.actual_count_budget
  omega

theorem fourteen_of_eleven_owners (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 11) : D.prepared.m = 14 := by
  have hI := D.three_le_innerCount hρ
  have htotal := D.actual_count_budget
  have he := D.boundary_add_inner
  omega

/-- The full positive central disk, not just the origin or generic points,
is covered by genuine III center triangles with their original witnesses. -/
theorem closed_core_carrier (hρ : ρ < radiusMajorant) (q : Point)
    (hq : length q ≤ coreRadius) :
    ∃ f : D.prepared.toPreparedCover.Face,
      q ∈ convexHull ℝ (↑(f.val.image D.prepared.center) : Set Point) ∧
      ∀ i ∈ f.val, i ∉ D.prepared.toPreparedCover.boundaryOwners :=
  Geometry.CentralPatch.AffineCarrier.closed_core_carrier D.prepared.toPreparedCover hρ
    radiusMajorant_lt_one_third q hq

def anchor (i : Fin D.boundaryCount) : Point := D.cycle.switch i

theorem anchor_unit (i : Fin D.boundaryCount) : sqNorm (D.anchor i) = 1 := by
  exact D.cycle.switch_unit i

theorem anchor_rods (i : Fin D.boundaryCount) :
    sqDist (D.anchor i) (D.prepared.center (D.cycle.owner i)) ≤ ρ ^ 2 ∧
    sqDist (D.anchor i) (D.prepared.center (D.cycle.owner (D.cycle.next i))) ≤ ρ ^ 2 :=
  (Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods D.cycle) D.prepared.cover i

end ActualBoundaryData

/-- All supplied data are produced from the original strict cover, including
irredundancy, the smaller actual cardinality, and the genuine owner cycle.
The theorem is independent of how the exact target radius is represented. -/
theorem strict_cover_has_actual_boundary_data
    {c : Fin 14 → Point} {r R : ℝ}
    (hc : covers 14 c r) (hrR : r < R) (hRU : R ≤ radiusMajorant) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < R ∧ ∃ D : ActualBoundaryData ρ,
      10 ≤ D.boundaryCount ∧ 3 ≤ D.innerCount ∧ D.innerCount ≤ 4 ∧
      (∀ i, D.responsibility i < responsibilityCap) ∧
      (∑ i, D.responsibility i) = 1 := by
  have hR : R < 1 :=
    hRU.trans_lt (radiusMajorant_lt_one_third.trans (by norm_num))
  obtain ⟨ρ, hrρ, hρR, ⟨C⟩⟩ := prepare_strict_radial_cover hc hrR hR
  have hρU := hρR.trans_le hRU
  have hρhalf : ρ < 1 / 2 :=
    hρU.trans (radiusMajorant_lt_one_third.trans (by norm_num))
  let D : ActualBoundaryData ρ := ⟨C, C.boundaryCycle hρhalf⟩
  exact ⟨ρ, hrρ, hρR, D, D.ten_le_boundaryCount hρU,
    D.three_le_innerCount hρU, D.innerCount_le_four hρU,
    D.responsibility_lt_cap hρU, D.responsibility_sum⟩

end
end DiskCovering.N14.Lower.Classification
