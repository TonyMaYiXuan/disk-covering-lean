module

public import DiskCovering.N26.Lower.Classification.PhysicalSources
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def integrand (t : ℝ) := Real.sin t + 1 - Real.cos t

theorem convex_integrand : ConvexOn ℝ (Set.Icc 0 (Real.pi/4)) integrand := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := fun x => Real.cos x + Real.sin x)
    (f'' := fun x => Real.cos x - Real.sin x)
  · unfold integrand
    fun_prop
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    have he : ((fun t : ℝ => Real.sin t + 1) - Real.cos) = integrand := by
      funext t
      simp only [Pi.sub_apply, integrand]
    rw [← he]
    simpa only [sub_neg_eq_add] using
      ((Real.hasDerivAt_sin x).add_const 1).sub (Real.hasDerivAt_cos x)
  · intro x _
    convert ((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).hasDerivWithinAt using 1; ring
  · intro x hx
    obtain ⟨hl,hu⟩ := interior_subset hx
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two (x := x) (y := Real.pi/2-x)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at h
    linarith

/-- The area plus one quarter of the squared rim chords is evaluated at the
    true original boundary pins. This is the functional shared by all B14 windows. -/
def pinObjective {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℝ :=
  Energy.Analytic.CircleAnchorArea.area D.boundary.next (startPin D) +
    (1/4) * ∑ i, sqDist (startPin D i) (startPin D (D.boundary.next i))

theorem pinObjective_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    pinObjective D = (1/2) * ∑ i, integrand (2*D.halfArc i) := by
  have chord (i : Fin D.B) :
      sqDist (startPin D i) (startPin D (D.boundary.next i)) =
        2*(1-Real.cos (2*D.halfArc i)) := by
    rw [startPin_next, startPin, boundaryPoint_chord_sq, Real.cos_two_mul_eq_one_sub]
    rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    dsimp only [Energy.Analytic.RadialStrictVoronoiCover.arc]
    rw [show Real.pi*(D.boundary.turns i.castSucc-D.boundary.turns i.succ) =
      -(Real.pi*(D.boundary.turns i.succ-D.boundary.turns i.castSucc)) by ring, Real.sin_neg]
    ring
  unfold pinObjective
  rw [pin_area]
  simp_rw [chord]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold integrand
  ring

theorem fourteen_pin_lower {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) (hb : D.B = 14) :
    7*(Real.sin (2*Real.pi/14)+1-Real.cos (2*Real.pi/14)) ≤ pinObjective D := by
  have ha := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D (cap := (1/13 : ℝ))) (by norm_num)
    ((D.rho_lt.trans_le hR).trans DiskCovering.N26.Lower.Minimality.cap_lt_sin_thirteenth)
  have hg (i : Fin D.B) : 2*D.halfArc i ∈ Set.Icc 0 (Real.pi/4) := by
    constructor
    · linarith [D.halfArc_pos i]
    · rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
      have hh := mul_lt_mul_of_pos_left (ha i) Real.pi_pos
      linarith [Real.pi_pos]
  have hw : (∑ _ : Fin D.B, (1/14 : ℝ)) = 1 := by norm_num [hb]
  have j := convex_integrand.map_sum_le (s := Set.Icc 0 (Real.pi/4))
    (t := (Finset.univ : Finset (Fin D.B))) (w := fun _ => (1/14 : ℝ))
    (p := fun i => 2*D.halfArc i) (fun _ _ => by norm_num) hw (fun i _ => hg i)
  simp only [smul_eq_mul, ← Finset.mul_sum, D.halfArc_sum] at j
  rw [pinObjective_eq]
  have same : (1/14 : ℝ)*(2*Real.pi) = 2*Real.pi/14 := by ring
  rw [same] at j
  change 7*integrand (2*Real.pi/14) ≤ _
  linarith

end
end DiskCovering.N26.Lower.Classification
