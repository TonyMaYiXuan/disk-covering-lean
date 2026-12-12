module

public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-! Bounds on the actual owner arcs of a radial Voronoi cover. Arc lengths
are measured in turns and retain the indices of the cover's boundary cycle. -/

namespace DiskCovering.Energy.Analytic
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators

namespace RadialStrictVoronoiCover
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Radial.RadialStrictVoronoiCover (B boundary boundary_count center halfArc halfArc_lt_pi_div_six halfArc_sine_le interiorSites m normalizedCover)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

noncomputable def arc (i : Fin D.B) : ℝ :=
  D.boundary.turns i.succ - D.boundary.turns i.castSucc

theorem arc_pos (i : Fin D.B) : 0 < (arc D) i := D.boundary.arc_span_pos i

theorem arc_sum : ∑ i, (arc D) i = 1 := D.boundary.turn_gap_sum

theorem halfArc_eq_pi_mul (i : Fin D.B) : D.halfArc i = Real.pi * (arc D) i := rfl

theorem arc_le_arcsin_of_le {upper : ℝ} (hupper : D.rho ≤ upper) (i : Fin D.B) :
    (arc D) i ≤ Real.arcsin upper / Real.pi := by
  apply (le_div_iff₀ Real.pi_pos).2
  rw [mul_comm, ← (halfArc_eq_pi_mul D)]
  exact (D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i).trans
    (Real.arcsin_le_arcsin hupper)

theorem arc_lt_of_radius_lt_sin {cap : ℝ} (hcap : 0 ≤ cap)
    (hradius : D.rho < Real.sin (Real.pi * cap)) (i : Fin D.B) : (arc D) i < cap := by
  by_contra! hi
  have horder : Real.pi * cap ≤ D.halfArc i := by
    rw [(halfArc_eq_pi_mul D)]
    exact mul_le_mul_of_nonneg_left hi Real.pi_pos.le
  have hsine := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi * cap by
      have := mul_nonneg Real.pi_pos.le hcap
      linarith [Real.pi_pos])
    (show D.halfArc i ≤ Real.pi / 2 by
      linarith [D.halfArc_lt_pi_div_six i, Real.pi_pos]) horder
  exact (not_le_of_gt hradius) (hsine.trans (D.halfArc_sine_le i))

/-- A checked rational sine bound certifies the cap for the actual radius. -/
theorem radius_lt_sin_of_check {upper cap lo hi : ℚ}
    (hcheck : Exact.Interval.RationalTrig.checkSinTurn (cap / 2) lo hi = true)
    (hupper : upper < lo) : (upper : ℝ) < Real.sin (Real.pi * (cap : ℝ)) := by
  have hsine := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hcheck).1
  have harg : 2 * Real.pi * ((cap / 2 : ℚ) : ℝ) = Real.pi * (cap : ℝ) := by
    push_cast
    ring
  rw [harg] at hsine
  exact (show (upper : ℝ) < (lo : ℝ) by exact_mod_cast hupper).trans_le hsine

/-- The full boundary cycle has positive slack under a strict cap. -/
theorem deficit_slack_pos {cap : ℝ} (harc : ∀ i, (arc D) i < cap) :
    0 < (D.B : ℝ) * cap - 1 := by
  have hsum : (1 : ℝ) < (D.B : ℝ) * cap := by
    calc
      1 = ∑ i, (arc D) i := (arc_sum D).symm
      _ < ∑ _i : Fin D.B, cap :=
        Finset.sum_lt_sum (fun i _ => (harc i).le)
          ⟨⟨0, D.boundary.count_pos⟩, Finset.mem_univ _, harc _⟩
      _ = _ := by simp
  exact sub_pos.mpr hsum

/-- At most `k` arcs could not cover the circle at the given cap. -/
theorem boundary_count_gt {cap : ℝ} {k : ℕ} (hcap : 0 ≤ cap)
    (harc : ∀ i, (arc D) i < cap) (hcapacity : (k : ℝ) * cap ≤ 1) : k < D.B := by
  by_contra! hcount
  have hcount' : (D.B : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcount
  have hsum := (deficit_slack_pos D) harc
  linarith [mul_le_mul_of_nonneg_right hcount' hcap]

noncomputable def arcDeficit (cap : ℝ) (i : Fin D.B) : ℝ :=
  DiskCovering.Energy.Analytic.GapSimplex.coordinate cap ((D.B : ℝ) * cap - 1) (arc D) i

theorem arcDeficit_nonneg {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1)
    (harc : ∀ i, (arc D) i ≤ cap) (i : Fin D.B) : 0 ≤ (arcDeficit D) cap i :=
  DiskCovering.Energy.Analytic.GapSimplex.coordinate_nonneg _ _ (arc D) hslack harc i

theorem arcDeficit_le {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1) (i : Fin D.B) :
    (arcDeficit D) cap i ≤ cap / ((D.B : ℝ) * cap - 1) :=
  DiskCovering.Energy.Analytic.GapSimplex.coordinate_cap _ _ (arc D) hslack (fun k => ((arc_pos D) k).le) i

theorem arcDeficit_sum {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1) :
    ∑ i, (arcDeficit D) cap i = 1 :=
  DiskCovering.Energy.Analytic.GapSimplex.coordinate_sum _ 1 _ (arc D) hslack rfl (arc_sum D)

theorem arc_eq_of_deficit {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1) (i : Fin D.B) :
    (arc D) i = cap - ((D.B : ℝ) * cap - 1) * (arcDeficit D) cap i :=
  DiskCovering.Energy.Analytic.GapSimplex.gap_reconstruct _ _ (arc D) hslack i

theorem boundary_add_interior : D.B + D.interiorSites.card = D.m := by
  rw [D.boundary_count]
  exact Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.center

end RadialStrictVoronoiCover
end DiskCovering.Energy.Analytic
