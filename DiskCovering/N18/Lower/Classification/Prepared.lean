module

public import DiskCovering.N18.Root.ThresholdBounds
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

/-! The first continuous reduction, for every strict competitor and its actual
number of sites. No symmetry, boundary count, candidate graph or added site is
assumed. The actual face witnesses are the shared nearest points of the
prepared cover, so a triple never receives three unrelated rod endpoints. -/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA arcCapA_pos sine_arcCapA_gt thresholdU thresholdU_lt_half)
open Geometry.Basic (PreparedRadialCover blend prepare_strict_radial_cover)

open scoped BigOperators
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

noncomputable section

structure StrictInput (R : ℝ) where
  rho : ℝ
  diagram : PreparedRadialCover 18 rho
  below : rho < R
  below_threshold : rho < (thresholdU : ℝ)

theorem prepare_with_margin {R r : ℝ} (c : Fin 18 → Point)
    (hc : covers 18 c r) (hr : r < R)
    (hR : R ≤ (thresholdU : ℝ)) : ∃ P : StrictInput R, r < P.rho := by
  have hR1 : R < 1 := lt_of_le_of_lt hR (by
    have := thresholdU_lt_half
    linarith)
  obtain ⟨rho, hrho, hbelow, ⟨C⟩⟩ :=
    prepare_strict_radial_cover hc hr hR1
  exact ⟨⟨rho, C, hbelow, lt_of_lt_of_le hbelow hR⟩, hrho⟩

theorem prepare {R r : ℝ} (c : Fin 18 → Point)
    (hc : covers 18 c r) (hr : r < R)
    (hR : R ≤ (thresholdU : ℝ)) : Nonempty (StrictInput R) := by
  obtain ⟨P, _⟩ := prepare_with_margin c hc hr hR
  exact ⟨P⟩

namespace StrictInput

variable {R : ℝ} (P : StrictInput R)

theorem rho_nonneg : 0 ≤ P.rho := P.diagram.cover.1

theorem rho_lt_half : P.rho < 1 / 2 :=
  P.below_threshold.trans thresholdU_lt_half

def boundary : BoundaryCycle P.diagram.center :=
  P.diagram.boundaryCycle P.rho_lt_half

def arc (i : Fin P.boundary.count) : ℝ :=
  P.boundary.turns i.succ - P.boundary.turns i.castSucc

theorem arc_pos (i : Fin P.boundary.count) : 0 < P.arc i :=
  P.boundary.arc_span_pos i

theorem arc_sum : (∑ i, P.arc i) = 1 := P.boundary.turn_gap_sum

theorem arc_lt_cap (i : Fin P.boundary.count) :
    P.arc i < (arcCapA : ℝ) := by
  have hsin := P.boundary.halfArc_sine_le P.diagram.normalizedCover
    P.rho_lt_half P.diagram.cover i
  have htheta := P.boundary.halfArc_lt_pi_div_six
    P.diagram.normalizedCover P.rho_lt_half i
  by_contra hn
  have hge : (arcCapA : ℝ) ≤ P.arc i := le_of_not_gt hn
  have hprod : Real.pi * (arcCapA : ℝ) ≤ P.boundary.halfArc i := by
    exact mul_le_mul_of_nonneg_left hge Real.pi_pos.le
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by have := arcCapA_pos; nlinarith [Real.pi_pos] :
      -(Real.pi / 2) ≤ Real.pi * (arcCapA : ℝ))
    (by linarith [Real.pi_pos] : P.boundary.halfArc i ≤ Real.pi / 2)
    hprod
  have hcap := sine_arcCapA_gt
  exact (not_lt_of_ge (hs.trans hsin)) (P.below_threshold.trans hcap)

/-- The owner count is derived from the same actual arcs, using their finite
telescoping sum and the checked sine threshold. -/
theorem boundary_count_ge_eleven : 11 ≤ P.boundary.count := by
  have hsum : (1 : ℝ) ≤ (P.boundary.count : ℝ) * (arcCapA : ℝ) := by
    calc
      1 = ∑ i, P.arc i := P.arc_sum.symm
      _ ≤ ∑ _i : Fin P.boundary.count, (arcCapA : ℝ) :=
        Finset.sum_le_sum (fun i _ => (P.arc_lt_cap i).le)
      _ = _ := by simp
  by_contra hn
  have hten : P.boundary.count ≤ 10 := by omega
  have htenR : (P.boundary.count : ℝ) ≤ 10 := by exact_mod_cast hten
  have hmul := mul_le_mul_of_nonneg_right htenR arcCapA_pos.le
  norm_num [arcCapA] at hsum hmul
  linarith

theorem boundary_count_lt_actual : P.boundary.count < P.diagram.m := by
  rw [P.boundary.count_eq_boundary_card]
  exact P.diagram.toPreparedCover.boundary_count_lt (by
    have := P.rho_lt_half
    linarith)

theorem actual_count_bounds : 12 ≤ P.diagram.m ∧ P.diagram.m ≤ 18 := by
  have := P.boundary_count_ge_eleven
  have := P.boundary_count_lt_actual
  exact ⟨by omega, P.diagram.within_budget⟩

abbrev Face := P.diagram.toPreparedCover.Face

def facePoint (f : P.Face) : Point := P.diagram.toPreparedCover.faceWitness f

theorem face_rods (f : P.Face) {i : Fin P.diagram.m} (hi : i ∈ f.val) :
    sqDist (P.facePoint f) (P.diagram.center i) ≤ P.rho ^ 2 :=
  P.diagram.toPreparedCover.faceWitness_rods f hi

theorem face_equidistant (f : P.Face) {i j : Fin P.diagram.m}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (P.facePoint f) (P.diagram.center i) =
      sqDist (P.facePoint f) (P.diagram.center j) :=
  P.diagram.toPreparedCover.faceWitness_equal_distance f hi hj

theorem actual_euler :
    (P.diagram.m : ℤ) -
      ((Geometry.UnitDiskVoronoi.voronoiEdges P.diagram.center).card : ℤ) +
      (P.diagram.toPreparedCover.faces.card : ℤ) = 1 :=
  P.diagram.toPreparedCover.euler

/-- Straight-edge crossings are ruled out for the very same centers and
actual Voronoi edges used by the downstream core construction. -/
theorem edge_intersection {i j k l : Fin P.diagram.m}
    (hij : Geometry.UnitDiskVoronoi.voronoiDualGraph P.diagram.center i j)
    (hkl : Geometry.UnitDiskVoronoi.voronoiDualGraph P.diagram.center k l)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (heq : blend a (P.diagram.center i) (P.diagram.center j) =
      blend b (P.diagram.center k) (P.diagram.center l)) :
    i = k ∨ i = l ∨ j = k ∨ j = l :=
  Geometry.UnitDiskVoronoi.voronoiDualGraph_segment_intersection_shares_endpoint
    P.diagram.center P.diagram.general_position.injective
    P.diagram.general_position.no_three P.diagram.general_position.no_four
    hij hkl ha0 ha1 hb0 hb1 heq

end StrictInput
end
end DiskCovering.N18.Lower.Classification
