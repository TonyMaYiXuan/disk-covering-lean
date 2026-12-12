module

public import DiskCovering.Geometry.Circle.ThreeNeighborDisks

@[expose] public section

/-! The actual circumcircle input needed for a central-star chord budget.
Three equal distances are retained. An arbitrary common containing disk
does not supply the sine law and is not substituted for this input. -/

namespace DiskCovering.N22.Lower.Geometry.CircleChordBudget
open DiskCovering.Geometry.Basic (cross length length_nonneg length_vsub_swap vsub)

open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Circle.ThreeNeighborDisks
noncomputable section

def chordTurn (R : ℝ) (a b : Point) : ℝ :=
  Real.arcsin (length (vsub a b)/(2*R))/Real.pi

theorem circle_chord_bound {x a b : Point} {R : ℝ}
    (hR : 0≤R) (hcross : cross (vsub a x) (vsub b x)≠0)
    (hc : CircleBound x a b R) :
    length (vsub a b)≤2*R*Real.sin (angle (vsub a x) (vsub b x)) := by
  by_cases hpos : 0<cross (vsub a x) (vsub b x)
  · exact circleBound_chord hR hpos hc
  · have hneg : cross (vsub a x) (vsub b x)<0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hcross
    have hreverse : cross (vsub b x) (vsub a x)= -cross (vsub a x) (vsub b x) := by
      dsimp [cross]
      ring
    have hc' : CircleBound x b a R := by
      obtain ⟨q,hqa,hqb,hqR⟩ := hc
      exact ⟨q,hqb,hqa,hqR⟩
    have hh := circleBound_chord hR (show 0<cross (vsub b x) (vsub a x) by
      rw [hreverse]
      exact neg_pos.mpr hneg) hc'
    simpa only [length_vsub_swap b a, angle_symm (vsub b x) (vsub a x)] using hh

theorem chordTurn_le_angle {x a b : Point} {R : ℝ}
    (hR : 0<R) (hcross : cross (vsub a x) (vsub b x)≠0)
    (hc : CircleBound x a b R) :
    chordTurn R a b≤angle (vsub a x) (vsub b x)/Real.pi := by
  have hangle := angle_mem_Icc (vsub a x) (vsub b x)
  have hchord := circle_chord_bound hR.le hcross hc
  have hsine : length (vsub a b)/(2*R)≤Real.sin (angle (vsub a x) (vsub b x)) := by
    apply (div_le_iff₀ (by positivity : 0<2*R)).mpr
    nlinarith
  have hasin : Real.arcsin (length (vsub a b)/(2*R))≤
      angle (vsub a x) (vsub b x) := by
    by_cases hhalf : angle (vsub a x) (vsub b x)≤Real.pi/2
    · have h := Real.arcsin_le_arcsin hsine
      rwa [Real.arcsin_sin (by linarith [hangle.1, Real.pi_pos]) hhalf] at h
    · exact (Real.arcsin_mem_Icc _).2.trans (le_of_not_ge hhalf)
  exact div_le_div_of_nonneg_right hasin Real.pi_pos.le

theorem chordTurn_mem {a b : Point} {R : ℝ} (hR : 0<R) :
    chordTurn R a b∈Set.Icc (0:ℝ) (1/2) := by
  have hr : 0≤length (vsub a b)/(2*R) := div_nonneg (length_nonneg _) (by positivity)
  have hlo : 0≤Real.arcsin (length (vsub a b)/(2*R)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr
  refine ⟨div_nonneg hlo Real.pi_pos.le,?_⟩
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hhi := (Real.arcsin_mem_Icc (length (vsub a b)/(2*R))).2
  linarith

end
end DiskCovering.N22.Lower.Geometry.CircleChordBudget
