module

public import DiskCovering.Geometry.Basic.Projection
import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

/-! A lower bound from a rotated polygon on the boundary of the unit disk. -/

namespace DiskCovering.Geometry.Basic.RegularPolygonLower

private def rotate (u p : Point) : Point :=
  (u.1 * p.1 - u.2 * p.2, u.2 * p.1 + u.1 * p.2)

private theorem rotate_sqNorm {u : Point} (hu : sqNorm u = 1) (p : Point) :
    sqNorm (rotate u p) = sqNorm p := by
  dsimp [sqNorm, rotate] at hu ⊢
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * hu

private theorem rotate_sqDist {u : Point} (hu : sqNorm u = 1) (p q : Point) :
    sqDist (rotate u p) (rotate u q) = sqDist p q := by
  dsimp [sqNorm] at hu
  dsimp [sqDist, rotate]
  linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * hu

private theorem unit_direction (c : Point) :
    ∃ u, sqNorm u = 1 ∧ vsmul (length c) u = c := by
  by_cases hc : c = (0, 0)
  · subst c
    exact ⟨(1, 0), by norm_num [sqNorm], by norm_num [vsmul, length, sqNorm]⟩
  · let t := length c
    have hsq : t ^ 2 = sqNorm c := length_sq c
    have ht : t ≠ 0 := by
      intro hz
      rw [hz] at hsq
      have hcpos := sqNorm_pos c hc
      norm_num at hsq
      linarith
    refine ⟨vsmul (1 / t) c, ?_, ?_⟩
    · rw [sqNorm_scale, ← hsq]
      field_simp
    · change vsmul t (vsmul (1 / t) c) = c
      apply Prod.ext <;> dsimp [vsmul] <;> field_simp

/-- Align a unit boundary polygon with the first disk. Its pairwise separations
force an injective assignment to disks, while the projection bound makes that
first disk miss every polygon vertex at any strictly smaller radius. -/
public theorem not_covers_of_polygon {n : ℕ} [NeZero n] {c : Fin n → Point}
    {r target a : ℝ} (hc : covers n c r) (hlt : r < target)
    (ha : a ^ 2 + target ^ 2 = 1) (p : Fin n → Point)
    (hunit : ∀ i, sqNorm (p i) = 1) (hproj : ∀ i, (p i).1 ≤ a)
    (hsep : ∀ i j, i ≠ j → 4 * target ^ 2 ≤ sqDist (p i) (p j)) : False := by
  obtain ⟨u, hu, hc0⟩ := unit_direction (c 0)
  let t := length (c 0)
  let q := fun i => rotate u (p i)
  have ht : 0 ≤ t := length_nonneg _
  have hsq : r ^ 2 < target ^ 2 := (sq_lt_sq₀ hc.1 (hc.1.trans hlt.le)).2 hlt
  have hq (i : Fin n) : inUnitDisk (q i) := by
    rw [unitDisk_iff, rotate_sqNorm hu, hunit]
  have hmiss (i : Fin n) : target ^ 2 ≤ sqDist (q i) (c 0) := by
    have hrotate : rotate u (t, 0) = c 0 := by
      rw [← hc0]
      apply Prod.ext <;> dsimp [rotate, vsmul, t] <;> ring
    have hdist : sqDist (q i) (c 0) = 1 + t ^ 2 - 2 * (t * (p i).1) := by
      change sqDist (rotate u (p i)) (c 0) = _
      rw [← hrotate, rotate_sqDist hu]
      have hi := hunit i
      dsimp [sqDist, sqNorm] at hi ⊢
      linarith
    rw [hdist]
    nlinarith [mul_le_mul_of_nonneg_left (hproj i) ht, sq_nonneg (t - a)]
  choose assign hassign using fun i => hc.2 (q i) (hq i)
  have hinj : Function.Injective assign := by
    intro i j heq
    by_contra hij
    have hj := hassign j
    rw [← heq] at hj
    have hdiam := Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (hassign i) hj
    change sqDist (rotate u (p i)) (rotate u (p j)) ≤ _ at hdiam
    rw [rotate_sqDist hu] at hdiam
    linarith [hsep i j hij]
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hinj) (0 : Fin n)
  have hd := hassign i
  rw [hi] at hd
  linarith [hmiss i]

end DiskCovering.Geometry.Basic.RegularPolygonLower
