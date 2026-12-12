module

public import DiskCovering.Geometry.Basic.Projection
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary

@[expose] public section

/-!
A complete construction-level proof, with no circle-covering hypothesis hidden
in a structure. The only hypotheses of `regularWheel_covers` are a natural
number bound, a radius range and one scalar trigonometric identity.

The main reduction is radial: if all outer centers satisfy
  |c|^2 = r(1+r),
then covering the unit circumference implies coverage of the entire annulus
r <= |p| <= 1. The central radius-r disk covers the remaining points.
-/

namespace DiskCovering.Geometry.Wheel.RegularWheel
open DiskCovering.Geometry.Basic (dot dot_scale_right length length_nonneg length_sq sqDist_eq sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.Geometry.Circle (CircularCap)

open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- The elementary radial identity removes all interior-point checking. -/
theorem radial_annulus_contains {r t : ℝ} {u c : Point}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht1 : t ≤ 1)
    (hu : sqNorm u = 1) (hc : sqNorm c = r * (1 + r))
    (hboundary : sqDist u c ≤ r ^ 2) :
    sqDist (vsmul t u) c ≤ r ^ 2 := by
  have ht : 0 ≤ t := hr.trans hrt
  have hsupport : 1 + r ≤ 2 * dot u c := by
    rw [sqDist_eq, hu, hc] at hboundary
    nlinarith [hboundary]
  have hscaled := mul_le_mul_of_nonneg_left hsupport ht
  have hproduct : 0 ≤ (t - r) * (1 - t) :=
    mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr ht1)
  have hdot : dot (vsmul t u) c = t * dot u c := by
    unfold dot vsmul
    ring
  rw [sqDist_eq, sqNorm_scale, hu, hc, hdot]
  nlinarith [hscaled, hproduct]

/-- Add the actual center at the origin to a labelled outer-center family. -/
def withOrigin {k : ℕ} (outer : Fin k → Point) : Fin (k + 1) → Point :=
  Fin.cases (0, 0) outer

/-- Boundary coverage of a co-radial ring has a direct bridge to the original
`covers` predicate, including all points and the original squared metric. -/
theorem covers_of_ring_boundary {k : ℕ} {r : ℝ} (outer : Fin k → Point)
    (hr : 0 ≤ r)
    (hnorm : ∀ i, sqNorm (outer i) = r * (1 + r))
    (hboundary : ∀ u : Point, sqNorm u = 1 →
      ∃ i : Fin k, sqDist u (outer i) ≤ r ^ 2) :
    covers (k + 1) (withOrigin outer) r := by
  refine ⟨hr, ?_⟩
  intro p hp
  have hp1 : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp
  by_cases hsmall : sqNorm p ≤ r ^ 2
  · refine ⟨0, ?_⟩
    simpa [withOrigin, sqDist, sqNorm] using hsmall
  · have hlarge : r ^ 2 < sqNorm p := lt_of_not_ge hsmall
    let t : ℝ := length p
    have ht0 : 0 ≤ t := length_nonneg p
    have ht2 : t ^ 2 = sqNorm p := length_sq p
    have htpos : 0 < t := by nlinarith [sq_nonneg r]
    have hrt : r ≤ t := by nlinarith [hr]
    have ht1 : t ≤ 1 := by nlinarith [hp1]
    let u : Point := vsmul (1 / t) p
    have hu : sqNorm u = 1 := by
      dsimp [u]
      rw [sqNorm_scale, ← ht2]
      field_simp [ne_of_gt htpos]
    have hp_eq : p = vsmul t u := by
      apply Prod.ext <;> dsimp [u, vsmul]
      all_goals field_simp [ne_of_gt htpos]
    obtain ⟨i, hi⟩ := hboundary u hu
    refine ⟨i.succ, ?_⟩
    change sqDist p (outer i) ≤ r ^ 2
    rw [hp_eq]
    exact radial_annulus_contains hr hrt ht1 hu (hnorm i) hi

/-- A finite interval partition proved by induction; no flooring convention
or floating-point rounding is involved at the final endpoint. -/
theorem exists_grid_cell (k : ℕ) : 0 < k →
    ∀ x : ℝ, 0 ≤ x → x ≤ (k : ℝ) →
      ∃ i : Fin k, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  induction k with
  | zero =>
      intro hk
      omega
  | succ k ih =>
      intro hk x hx0 hx1
      by_cases hxk : x ≤ (k : ℝ)
      · by_cases hk0 : k = 0
        · subst k
          refine ⟨⟨0, by omega⟩, ?_, ?_⟩
          · simpa using hx0
          · norm_num at hxk ⊢
            linarith
        · obtain ⟨i, hi0, hi1⟩ := ih (Nat.pos_of_ne_zero hk0) x hx0 hxk
          exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi0, hi1⟩
      · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
        · exact le_of_lt (lt_of_not_ge hxk)
        · simpa only [Nat.cast_succ] using hx1

/-- The exact closed angular sectors of the regular k-gon cover one turn. -/
theorem exists_turn_cell {k : ℕ} (hk : 0 < k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ i : Fin k, (i.val : ℝ) / k ≤ u ∧ u ≤ ((i.val : ℝ) + 1) / k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ (k : ℝ) * u := mul_nonneg hkR.le hu0
  have hx1 : (k : ℝ) * u ≤ (k : ℝ) := by nlinarith
  obtain ⟨i, hi0, hi1⟩ := exists_grid_cell k hk ((k : ℝ) * u) hx0 hx1
  refine ⟨i, ?_, ?_⟩
  · apply (div_le_iff₀ hkR).2
    nlinarith [hi0]
  · apply (le_div_iff₀ hkR).2
    nlinarith [hi1]

/-- The actual outer centers: rotated by half a sector so that each center
is aligned with the midpoint of its assigned boundary arc. -/
def outerCenters (k : ℕ) (r : ℝ) (i : Fin k) : Point :=
  vsmul (2 * r * Real.cos (Real.pi / k))
    (boundaryPoint (((i.val : ℝ) + 1 / 2) / k))

def centers (k : ℕ) (r : ℝ) : Fin (k + 1) → Point :=
  withOrigin (outerCenters k r)

/-- The scalar relation used by the construction, in the project's radius
variable rather than a separately defined reciprocal-radius root. -/
theorem cosine_relation {k : ℕ} {r : ℝ}
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1) :
    4 * r * (Real.cos (Real.pi / k)) ^ 2 = 1 + r := by
  have hdouble : Real.cos (2 * Real.pi / k) =
      2 * (Real.cos (Real.pi / k)) ^ 2 - 1 := by
    rw [show 2 * Real.pi / (k : ℝ) =
      Real.pi / k + Real.pi / k by ring, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / k)]
  rw [hdouble] at hroot
  nlinarith [hroot]

theorem outerCenters_sqNorm {k : ℕ} {r : ℝ}
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1)
    (i : Fin k) : sqNorm (outerCenters k r i) = r * (1 + r) := by
  have hrel := cosine_relation hroot
  have hscaled := congrArg (fun x : ℝ => r * x) hrel
  unfold outerCenters
  rw [sqNorm_scale, boundaryPoint_sqNorm]
  nlinarith [hscaled]

/-- One symbolic endpoint identity supplies both endpoints of every sector. -/
theorem endpoint_distance {r a u v : ℝ}
    (hrel : 4 * r * a ^ 2 = 1 + r)
    (hangle : Real.cos (2 * Real.pi * (u - v)) = a) :
    sqDist (boundaryPoint u) (vsmul (2 * r * a) (boundaryPoint v)) = r ^ 2 := by
  rw [sqDist_eq, boundaryPoint_sqNorm, sqNorm_scale, boundaryPoint_sqNorm,
    dot_scale_right, boundaryPoint_dot, hangle]
  have hscaled := congrArg (fun x : ℝ => r * x) hrel
  nlinarith [hrel, hscaled]

theorem outerCenters_left_endpoint {k : ℕ} {r : ℝ}
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1)
    (i : Fin k) :
    sqDist (boundaryPoint ((i.val : ℝ) / k)) (outerCenters k r i) = r ^ 2 := by
  apply endpoint_distance (cosine_relation hroot)
  rw [show 2 * Real.pi * ((i.val : ℝ) / k -
    ((i.val : ℝ) + 1 / 2) / k) = -(Real.pi / k) by ring,
    Real.cos_neg]

theorem outerCenters_right_endpoint {k : ℕ} {r : ℝ}
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1)
    (i : Fin k) :
    sqDist (boundaryPoint (((i.val : ℝ) + 1) / k)) (outerCenters k r i) = r ^ 2 := by
  apply endpoint_distance (cosine_relation hroot)
  rw [show 2 * Real.pi * (((i.val : ℝ) + 1) / k -
    ((i.val : ℝ) + 1 / 2) / k) = Real.pi / k by ring]

/-- Complete geometric upper bound for the regular wheel. This is a genuine
construction theorem, not an optimality or arbitrary-cover classification.
For n = 8, 9, 10 instantiate k = n-1 and the same radius used in Algebra. -/
theorem regularWheel_covers {k : ℕ} {r : ℝ}
    (hk : 2 ≤ k) (hr : 0 ≤ r) (hr1 : r < 1)
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1) :
    covers (k + 1) (centers k r) r := by
  apply covers_of_ring_boundary (outerCenters k r) hr
  · exact outerCenters_sqNorm hroot
  · intro p hp
    obtain ⟨u, hu, hup⟩ := exists_boundary_turn_param hp
    obtain ⟨i, hi0, hi1⟩ := exists_turn_cell (by omega : 0 < k) hu.1 hu.2
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hspan : ((i.val : ℝ) + 1) / k - (i.val : ℝ) / k ≤ 1 / 2 := by
      rw [show ((i.val : ℝ) + 1) / k - (i.val : ℝ) / k = 1 / k by ring]
      apply (div_le_iff₀ hkpos).2
      nlinarith [hkR]
    have hcap := boundaryPoint_short_arc_cap hi0 hi1 hspan
    have hsmall : r ^ 2 < 1 := by nlinarith [hr, hr1]
    have ha := boundaryPoint_sqNorm ((i.val : ℝ) / k)
    have hb := boundaryPoint_sqNorm (((i.val : ℝ) + 1) / k)
    have hleft := (outerCenters_left_endpoint hroot i).le
    have hright := (outerCenters_right_endpoint hroot i).le
    have hd := Circle.CircularCap.distance_le ha hb hsmall hleft hright hcap
    exact ⟨i, by simpa only [hup] using hd⟩

theorem regularWheel_feasible {k : ℕ} {r : ℝ}
    (hk : 2 ≤ k) (hr : 0 ≤ r) (hr1 : r < 1)
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1) :
    feasible (k + 1) r :=
  ⟨centers k r, regularWheel_covers hk hr hr1 hroot⟩

/-- The same construction gives the upper inequality for the project's
single optimal-radius definition, without assuming existence of a minimizer. -/
theorem optimalRadius_le_regularWheel {k : ℕ} {r : ℝ}
    (hk : 2 ≤ k) (hr : 0 ≤ r) (hr1 : r < 1)
    (hroot : r * (1 + 2 * Real.cos (2 * Real.pi / k)) = 1) :
    optimalRadius (k + 1) ≤ r := by
  exact csInf_le (feasible_bddBelow (k + 1))
    (regularWheel_feasible hk hr hr1 hroot)

end
end DiskCovering.Geometry.Wheel.RegularWheel
