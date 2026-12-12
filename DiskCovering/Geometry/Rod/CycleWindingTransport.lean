module

public import DiskCovering.Geometry.Rod.AngularHolonomy
public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

namespace DiskCovering.Geometry.Rod.CycleWindingTransport
open DiskCovering.Geometry.Basic (blend cross length length_nonneg sqDist_pos sqNorm_scale vsmul vsub)

open DiskCovering.Geometry.Rod.AngularHolonomy Basic.VectorAngle
open scoped BigOperators

noncomputable section

variable {n : ℕ}

def angleSum (vertex : Fin n → Point) (z : Point) : ℝ :=
  ∑ i : Fin n, signedAngle (vsub (vertex i) z) (vsub (vertex (finRotate n i)) z)

def AvoidsEdges (vertex : Fin n → Point) (z : Point) : Prop :=
  ∀ (i : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 → blend s (vertex i) (vertex (finRotate n i)) ≠ z

theorem ray_length_pos {vertex : Fin n → Point} {z : Point}
    (avoids : AvoidsEdges vertex z) (i : Fin n) :
    0 < length (vsub (vertex i) z) := by
  apply Real.sqrt_pos.mpr ∘ sqDist_pos
  simpa [blend] using avoids i 1 (by norm_num) (by norm_num)

theorem collinear_angle_zero {vertex : Fin n → Point} {z : Point}
    (avoids : AvoidsEdges vertex z) (i : Fin n)
    (h : cross (vsub (vertex i) z) (vsub (vertex (finRotate n i)) z) = 0) :
    angle (vsub (vertex i) z) (vsub (vertex (finRotate n i)) z) = 0 :=
  angle_zero_of_segment_avoids (avoids i) h

theorem two_pi_le_of_positive {vertex : Fin n → Point} {z : Point}
    (avoids : AvoidsEdges vertex z) (positive : 0 < angleSum vertex z) :
    2 * Real.pi ≤ angleSum vertex z :=
  two_pi_le_of_positive_angular_sum (fun i => vsub (vertex i) z)
    (ray_length_pos avoids) (collinear_angle_zero avoids) positive

private theorem angleSum_ne_pi {vertex : Fin n → Point} {z : Point}
    (avoids : AvoidsEdges vertex z) : angleSum vertex z ≠ Real.pi := by
  obtain ⟨k, hk⟩ := angular_sum_integer (fun i => vsub (vertex i) z)
    (ray_length_pos avoids) (collinear_angle_zero avoids)
  change angleSum vertex z = _ at hk
  intro hpi
  have heq : (2 * k : ℤ) = 1 := by
    have hreal : (2 : ℝ) * (k : ℝ) = 1 := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      rw [hpi] at hk
      nlinarith
    exact_mod_cast hreal
  omega

/-- Move the evaluation point of a fixed cycle along a path disjoint from its
edges. A positive winding at the start gives a full turn at the finish. -/
theorem two_pi_le_along_path {vertex : Fin n → Point} {path : ℝ → Point}
    (continuous : Continuous path)
    (avoids : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsEdges vertex (path t))
    (positive : 0 < angleSum vertex (path 0)) :
    2 * Real.pi ≤ angleSum vertex (path 1) := by
  have continuous_sum : ContinuousOn (fun t => angleSum vertex (path t)) (Set.Icc 0 1) := by
    unfold angleSum
    apply continuousOn_finsetSum
    intro i _ t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_signedAngle
      (fun s => vsub (vertex i) (path s))
      (fun s => vsub (vertex (finRotate n i)) (path s))
    · fun_prop [vsub]
    · fun_prop [vsub]
    · exact ray_length_pos (avoids t ht) i
    · exact ray_length_pos (avoids t ht) (finRotate n i)
    · exact collinear_angle_zero (avoids t ht) i
  have at_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have at_one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have above_pi : Real.pi < angleSum vertex (path 0) := by
    have := two_pi_le_of_positive (avoids 0 at_zero) positive
    linarith [Real.pi_pos]
  have at_finish := isPreconnected_Icc.lt_of_ne continuous_sum
    (fun t ht => angleSum_ne_pi (avoids t ht)) ⟨0, at_zero, above_pi⟩ at_one
  exact two_pi_le_of_positive (avoids 1 at_one) (Real.pi_pos.trans at_finish)

/-- Specialize the transport to the segment from an inner point to the origin.
The only geometric input is avoidance throughout the open inner disk. -/
theorem two_pi_le_at_origin {vertex : Fin n → Point} {anchor : Point} {inner : ℝ}
    (anchor_inside : length anchor < inner)
    (avoids : ∀ z, length z < inner → AvoidsEdges vertex z)
    (positive : 0 < angleSum vertex anchor) :
    2 * Real.pi ≤ angleSum vertex (0, 0) := by
  have inside {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : length (vsmul t anchor) < inner := by
    have scale : length (vsmul t anchor) = t * length anchor := by
      unfold length
      rw [sqNorm_scale, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1]
    rw [scale]
    exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ht.2 (length_nonneg anchor) :
      t * length anchor ≤ length anchor).trans_lt anchor_inside
  have bound := two_pi_le_along_path (vertex := vertex)
    (path := fun t => vsmul (1 - t) anchor) (by fun_prop [vsmul])
    (fun t ht => avoids _ (inside ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (by
      have start : vsmul (1 - (0 : ℝ)) anchor = anchor := by
        apply Prod.ext <;> simp [vsmul]
      rw [start]
      exact positive)
  have finish : vsmul (1 - (1 : ℝ)) anchor = (0, 0) := by
    apply Prod.ext <;> simp [vsmul]
  rwa [finish] at bound

end
end DiskCovering.Geometry.Rod.CycleWindingTransport
