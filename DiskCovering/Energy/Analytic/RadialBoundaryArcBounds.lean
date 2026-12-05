module

public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-! Bounds on the actual owner arcs of a radial Voronoi cover. Arc lengths
are measured in turns and retain the indices of the cover's boundary cycle. -/

namespace DiskCovering

open scoped BigOperators

namespace RadialStrictVoronoiCover

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

noncomputable def arc (i : Fin D.B) : ℝ :=
  D.boundary.turns i.succ - D.boundary.turns i.castSucc

theorem arc_pos (i : Fin D.B) : 0 < D.arc i := D.boundary.arc_span_pos i

theorem arc_sum : ∑ i, D.arc i = 1 := D.boundary.turn_gap_sum

theorem halfArc_eq_pi_mul (i : Fin D.B) : D.halfArc i = Real.pi * D.arc i := rfl

theorem arc_le_arcsin_of_le {upper : ℝ} (hupper : D.rho ≤ upper) (i : Fin D.B) :
    D.arc i ≤ Real.arcsin upper / Real.pi := by
  apply (le_div_iff₀ Real.pi_pos).2
  rw [mul_comm, ← D.halfArc_eq_pi_mul]
  exact (D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i).trans
    (Real.arcsin_le_arcsin hupper)

theorem arc_lt_of_radius_lt_sin {cap : ℝ} (hcap : 0 ≤ cap)
    (hradius : D.rho < Real.sin (Real.pi * cap)) (i : Fin D.B) : D.arc i < cap := by
  by_contra! hi
  have horder : Real.pi * cap ≤ D.halfArc i := by
    rw [D.halfArc_eq_pi_mul]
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
    (hcheck : RationalTrig.checkSinTurn (cap / 2) lo hi = true)
    (hupper : upper < lo) : (upper : ℝ) < Real.sin (Real.pi * (cap : ℝ)) := by
  have hsine := (RationalTrig.sinTurnBounds_sound _ _ _ hcheck).1
  have harg : 2 * Real.pi * ((cap / 2 : ℚ) : ℝ) = Real.pi * (cap : ℝ) := by
    push_cast
    ring
  rw [harg] at hsine
  exact (show (upper : ℝ) < (lo : ℝ) by exact_mod_cast hupper).trans_le hsine

/-- The full boundary cycle has positive slack under a strict cap. -/
theorem deficit_slack_pos {cap : ℝ} (harc : ∀ i, D.arc i < cap) :
    0 < (D.B : ℝ) * cap - 1 := by
  have hsum : (1 : ℝ) < (D.B : ℝ) * cap := by
    calc
      1 = ∑ i, D.arc i := D.arc_sum.symm
      _ < ∑ _i : Fin D.B, cap :=
        Finset.sum_lt_sum (fun i _ => (harc i).le)
          ⟨⟨0, D.boundary.count_pos⟩, Finset.mem_univ _, harc _⟩
      _ = _ := by simp
  exact sub_pos.mpr hsum

/-- At most `k` arcs could not cover the circle at the given cap. -/
theorem boundary_count_gt {cap : ℝ} {k : ℕ} (hcap : 0 ≤ cap)
    (harc : ∀ i, D.arc i < cap) (hcapacity : (k : ℝ) * cap ≤ 1) : k < D.B := by
  by_contra! hcount
  have hcount' : (D.B : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcount
  have hsum := D.deficit_slack_pos harc
  linarith [mul_le_mul_of_nonneg_right hcount' hcap]

noncomputable def arcDeficit (cap : ℝ) (i : Fin D.B) : ℝ :=
  GapSimplex.coordinate cap ((D.B : ℝ) * cap - 1) D.arc i

theorem arcDeficit_nonneg {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1)
    (harc : ∀ i, D.arc i ≤ cap) (i : Fin D.B) : 0 ≤ D.arcDeficit cap i :=
  GapSimplex.coordinate_nonneg _ _ D.arc hslack harc i

theorem arcDeficit_le {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1) (i : Fin D.B) :
    D.arcDeficit cap i ≤ cap / ((D.B : ℝ) * cap - 1) :=
  GapSimplex.coordinate_cap _ _ D.arc hslack (fun k => (D.arc_pos k).le) i

theorem arcDeficit_sum {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1) :
    ∑ i, D.arcDeficit cap i = 1 :=
  GapSimplex.coordinate_sum _ 1 _ D.arc hslack rfl D.arc_sum

theorem arc_eq_of_deficit {cap : ℝ} (hslack : 0 < (D.B : ℝ) * cap - 1) (i : Fin D.B) :
    D.arc i = cap - ((D.B : ℝ) * cap - 1) * D.arcDeficit cap i :=
  GapSimplex.gap_reconstruct _ _ D.arc hslack i

theorem boundary_add_interior : D.B + D.interiorSites.card = D.m := by
  rw [D.boundary_count]
  exact TwoLayerBoundaryCount.boundary_card_add_interior_card D.center

end RadialStrictVoronoiCover
end DiskCovering
