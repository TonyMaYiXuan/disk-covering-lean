module

public import DiskCovering.N27.Lower.Classification.OneDeepTail
public import DiskCovering.Geometry.Circle.HarmonicCircleMass
public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

/-! The positive-density circle budget on the one actual deep center.
Every summand uses the original physical shell label.  Scaling by the
fixed proved upper radius is only an adapter to the supplied rational
tables; the covering radius and target retain their original meaning. -/
namespace DiskCovering.N27.Classification.OneDeepMass
open RelativeBoundaryAngle PolarChordDistance HarmonicCircleMass
open scoped BigOperators
noncomputable section

def scaled (p : Point) : Point := vsmul (1 / upperRadius) p
def outerRadius : ℝ := 1 / upperRadius
def shellLower : ℝ := outerRadius - 3
def eccentricity : ℝ := 5 - outerRadius

theorem length_scaled (p : Point) : length (scaled p) = length p / upperRadius := by
  have hnorm : (length (scaled p)) ^ 2 = (length p / upperRadius) ^ 2 := by
    rw [length_sq, scaled, sqNorm_scale, ← length_sq p]
    ring
  nlinarith [length_nonneg (scaled p),
    div_nonneg (length_nonneg p) upperRadius_pos.le]

theorem scaled_sqDist (p q : Point) :
    sqDist (scaled p) (scaled q) = sqDist p q / upperRadius ^ 2 := by
  dsimp [scaled, sqDist, vsmul]
  ring

theorem scaled_difference (p q : Point) : vsub (scaled p) (scaled q) = scaled (vsub p q) := by
  apply Prod.ext <;> simp [scaled, vsub, vsmul] <;> ring

theorem shellLower_gt_eccentricity : eccentricity < shellLower := by
  norm_num [eccentricity, shellLower, outerRadius, upperRadius, upperRadiusQ]

theorem eccentricity_pos : 0 < eccentricity := by
  norm_num [eccentricity, outerRadius, upperRadius, upperRadiusQ]

theorem covered_unit_angle {d : Point} {θ : ℝ}
    (hd : 0 < length d) (hcover : sqDist (unitPoint θ) d ≤ 1) :
    VectorAngle.angle d (unitPoint θ) ≤ Real.arccos (length d / 2) := by
  have hgram := VectorAngle.gram d (unitPoint θ)
  rw [unitPoint_length, mul_one] at hgram
  have hdist : sqDist (unitPoint θ) d = 1 + (length d) ^ 2 -
      2 * dot d (unitPoint θ) := by
    rw [sqDist_eq, unitPoint_sqNorm, ← length_sq d, dot_comm (unitPoint θ) d]
  have hcos : length d / 2 ≤ Real.cos (VectorAngle.angle d (unitPoint θ)) := by
    by_contra h
    push Not at h
    nlinarith [hcover, hdist, hgram, hd]
  have h := Real.antitone_arccos hcos
  rw [Real.arccos_cos (VectorAngle.angle_mem_Icc d (unitPoint θ)).1
    (VectorAngle.angle_mem_Icc d (unitPoint θ)).2] at h
  exact h

end
end DiskCovering.N27.Classification.OneDeepMass

namespace DiskCovering.N27.Classification.ActualCompetitor
open OneDeepMass RelativeBoundaryAngle PolarChordDistance HarmonicCircleMass
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def scaledDeep : Point := scaled (C.centers C.originLabel)
def scaledSite (j : Fin C.siteCount) : Point := scaled (C.centers j)

theorem scaledDeep_eccentricity (hdeep : C.blockDeep.card = 1) :
    length C.scaledDeep ≤ eccentricity := by
  have h := C.oneDeep_eccentricity hdeep
  rw [scaledDeep, length_scaled]
  apply (div_le_iff₀ upperRadius_pos).2
  unfold eccentricity outerRadius
  have he : (5 - 1 / upperRadius) * upperRadius = 5 * upperRadius - 1 := by
    field_simp [upperRadius_pos.ne']
  rw [he]
  exact h

theorem scaledShell_lower {j : Fin C.siteCount} (hj : j ∈ C.interfaceShell) :
    shellLower ≤ length (C.scaledSite j) := by
  have h := C.interfaceShell_radial_lower hj
  rw [scaledSite, length_scaled]
  apply (le_div_iff₀ upperRadius_pos).2
  have he : shellLower * upperRadius = 1 - 3 * upperRadius := by
    unfold shellLower outerRadius
    field_simp [upperRadius_pos.ne']
  rw [he]
  linarith [C.below_upper]

theorem scaledShell_deep_distance_pos (hdeep : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : j ∈ C.interfaceShell) :
    0 < length (vsub (C.scaledSite j) C.scaledDeep) := by
  have hz (p : Point) : vsub p (0, 0) = p := by apply Prod.ext <;> simp [vsub]
  have ht := length_vsub_triangle (C.scaledSite j) C.scaledDeep (0, 0)
  rw [hz, hz] at ht
  linarith [C.scaledShell_lower hj, C.scaledDeep_eccentricity hdeep,
    shellLower_gt_eccentricity]

/-- The same original interface-shell disks cover every direction on the same
translated circle.  This is a complete circle statement, not sampling. -/
theorem scaledStarCircle_covered (hdeep : C.blockDeep.card = 1) (θ : ℝ) :
    ∃ j ∈ C.interfaceShell,
      sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) ≤ 1 := by
  let p := vadd (C.centers C.originLabel) (vsmul upperRadius (unitPoint θ))
  have hp : sqDist p (C.centers C.originLabel) = upperRadius ^ 2 := by
    have hn := unitPoint_sqNorm θ
    dsimp [p, sqDist, vadd, vsmul, sqNorm] at *
    nlinarith only [congrArg (fun a : ℝ => upperRadius ^ 2 * a) hn]
  obtain ⟨j, hj, hd⟩ := C.oneDeep_starCircle_covered hdeep hp
  have he : sqDist (unitPoint θ) (vsub (C.scaledSite j) C.scaledDeep) =
      sqDist p (C.centers j) / upperRadius ^ 2 := by
    dsimp [scaledSite, scaledDeep, scaled, p, sqDist, vsub, vadd, vsmul]
    field_simp [upperRadius_pos.ne']
    ring
  refine ⟨j, hj, ?_⟩
  rw [he]
  apply (div_le_one (sq_pos_of_pos upperRadius_pos)).2
  have hrad : C.coveringRadius ^ 2 ≤ upperRadius ^ 2 := by
    nlinarith [C.radius_nonneg, C.below_upper, upperRadius_pos]
  exact hd.trans hrad

def starPhase (j : Fin C.siteCount) : ℝ :=
  DiskRayCone.phase (vsub (C.scaledSite j) C.scaledDeep)
def starHalfAngle (j : Fin C.siteCount) : ℝ :=
  Real.arccos (length (vsub (C.scaledSite j) C.scaledDeep) / 2)
def starMass (b c : ℝ) (j : Fin C.siteCount) : ℝ :=
  capMass b c (length (C.scaledSite j))
    (length (vsub (C.scaledSite j) C.scaledDeep)) (sqNorm C.scaledDeep)

theorem starMass_eq_halfMass (hdeep : C.blockDeep.card = 1) (b c : ℝ)
    {j : Fin C.siteCount} (hj : j ∈ C.interfaceShell) :
    C.starMass b c j =
      (primitive b c C.scaledDeep (C.starPhase j + C.starHalfAngle j) -
        primitive b c C.scaledDeep (C.starPhase j - C.starHalfAngle j)) / 2 := by
  by_cases hsmall : length (vsub (C.scaledSite j) C.scaledDeep) ≤ 2
  · exact capMass_eq_halfMass (C.scaledShell_deep_distance_pos hdeep hj)
      (DiskRayCone.phase_rep _ (C.scaledShell_deep_distance_pos hdeep hj)) hsmall
  · have hlarge := le_of_lt (lt_of_not_ge hsmall)
    have ha : C.starHalfAngle j = 0 :=
      Real.arccos_of_one_le (by linarith)
    rw [starMass, capMass_zero hlarge, ha]
    ring

/-- Full physical weighted-circle budget.  The density is certified once
for the one actual deep center and used by every shell summand. -/
theorem oneDeep_starMass_budget (hdeep : C.blockDeep.card = 1)
    (b c h : ℝ) (hc : 0 < c) (hh : 0 ≤ h)
    (hX : sqNorm C.scaledDeep ≤ h ^ 2) (hpositive : 0 ≤ densityMinimum b c h) :
    Real.pi ≤ ∑ j ∈ C.interfaceShell, C.starMass b c j := by
  have hbudget := WeightedCircularCaps.pi_le_sum_halfMass C.interfaceShell
    C.starPhase C.starHalfAngle (primitive b c C.scaledDeep)
    (primitive_monotone hc hh hX hpositive) (primitive_period b c C.scaledDeep)
    (by
      intro j hj
      exact ⟨(DiskRayCone.phase_mem _).1, (DiskRayCone.phase_mem _).2.le⟩)
    (by
      intro j hj
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    (by
      intro θ hθ0 hθ1
      obtain ⟨j, hj, hcover⟩ := C.scaledStarCircle_covered hdeep θ
      have hfar := C.scaledShell_deep_distance_pos hdeep hj
      have hangle := covered_unit_angle hfar hcover
      obtain ⟨z, hz⟩ := SupportPrices.integer_cap_of_ray hfar
        (DiskRayCone.phase_rep _ hfar) (show (0 : ℝ) < 1 by norm_num)
        (show unitPoint θ = vsmul 1 (unitPoint θ) by apply Prod.ext <;> simp [vsmul])
        hangle
      exact ⟨j, hj, z, hz⟩)
  calc
    Real.pi ≤ _ := hbudget
    _ = _ := Finset.sum_congr rfl (fun j hj => (C.starMass_eq_halfMass hdeep b c hj).symm)

end
end DiskCovering.N27.Classification.ActualCompetitor
