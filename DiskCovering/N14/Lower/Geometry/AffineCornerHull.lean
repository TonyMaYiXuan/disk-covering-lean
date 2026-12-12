module

public import DiskCovering.Geometry.CentralPatch.AffineCarrier

@[expose] public section

/-! The finite enclosing-corner lemma used by the triangular Voronoi
barrier. A nonpositive off-diagonal affine row sends a minimal linear height
outwards. Strict separation then gives inclusion of the complete convex hull.
No inverse matrix, iteration, or positive determinant is required. -/

namespace DiskCovering.N14.Lower.Geometry.AffineCornerHull
open DiskCovering.Geometry.Basic (sqNorm weighted_sqDist_identity)

open scoped BigOperators
noncomputable section

/-- All vertices are retained, including zero coefficients. -/
theorem enclosing {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (v w : ι → Point) (a : ι → ι → ℝ)
    (hmass : ∀ k, ∑ i, a k i = 1)
    (hrow : ∀ k, w k = ∑ i, a k i • v i)
    (hoff : ∀ k i, i ≠ k → a k i ≤ 0) :
    convexHull ℝ (↑(Finset.univ.image v) : Set Point) ⊆
      convexHull ℝ (↑(Finset.univ.image w) : Set Point) := by
  classical
  intro x hx
  by_contra hnot
  obtain ⟨f, q, hxq, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑(Finset.univ.image w) : Set Point))
    ((Finset.univ.image w).finite_toSet.isClosed_convexHull ℝ) hnot
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ
    (fun i => f (v i)) Finset.univ_nonempty
  have hkw : f (w k) ≤ f (v k) := by
    have hfw : f (w k) = ∑ i, a k i * f (v i) := by
      rw [hrow]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hid : (∑ i, a k i * f (v i)) - f (v k) =
        ∑ i, a k i * (f (v i) - f (v k)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hmass, one_mul]
    have hn : (∑ i, a k i * (f (v i) - f (v k))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hik : i = k
      · simp [hik]
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff k i hik)
          (sub_nonneg.mpr (hk i (Finset.mem_univ _)))
    linarith
  obtain ⟨b, hb, hbmass, hxb⟩ := Finset.mem_convexHull'.mp hx
  have hfx : f x = ∑ y ∈ Finset.univ.image v, b y * f y := by
    rw [← hxb]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hkx : f (v k) ≤ f x := by
    rw [hfx]
    calc
      f (v k) = ∑ y ∈ Finset.univ.image v, b y * f (v k) := by
        rw [← Finset.sum_mul, hbmass, one_mul]
      _ ≤ ∑ y ∈ Finset.univ.image v, b y * f y := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ _))
          (hb (v i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hwmem : w k ∈ convexHull ℝ (↑(Finset.univ.image w) : Set Point) :=
    subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hqw := hsep (w k) hwmem
  linarith

/-- A finite convex hull of points strictly inside the Euclidean unit disk
remains strictly inside. The product metric on Point is not confused with
Euclidean sqNorm: the proof uses the shared squared-distance identity. -/
theorem hull_strictly_inside (s : Finset Point)
    (hs : ∀ p ∈ s, sqNorm p < 1) {x : Point}
    (hx : x ∈ convexHull ℝ (↑s : Set Point)) : sqNorm x < 1 := by
  classical
  obtain ⟨w, hw, hmass, hsum⟩ := Finset.mem_convexHull'.mp hx
  have hfirst : (∑ p ∈ s, w p * p.1) = x.1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hsum
  have hsecond : (∑ p ∈ s, w p * p.2) = x.2 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hsum
  have hid := weighted_sqDist_identity s w id (0, 0) x hmass hfirst hsecond
  have hn : 0 ≤ ∑ p ∈ s, w p * sqDist x p :=
    Finset.sum_nonneg (fun p hp => mul_nonneg (hw p hp) (by unfold sqDist; positivity))
  have hmasspos : 0 < ∑ p ∈ s, w p := by rw [hmass]; norm_num
  obtain ⟨p, hp, hwp⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp hmasspos
  have hstrict : (∑ p ∈ s, w p * sqNorm p) < ∑ p ∈ s, w p * 1 := by
    apply Finset.sum_lt_sum
    · intro y hy
      exact mul_le_mul_of_nonneg_left (hs y hy).le (hw y hy)
    · exact ⟨p, hp, mul_lt_mul_of_pos_left (hs p hp) hwp⟩
  simp only [mul_one, hmass] at hstrict
  have hz (p : Point) : sqDist (0, 0) p = sqNorm p := by
    dsimp [sqDist, sqNorm]
    ring
  have hxzero : sqDist x (0, 0) = sqNorm x := by simp [sqDist, sqNorm]
  simp only [id, hz, hxzero] at hid
  linarith

end
end DiskCovering.N14.Lower.Geometry.AffineCornerHull
