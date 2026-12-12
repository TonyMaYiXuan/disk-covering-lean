module

public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-!
A true common witness near vertices whose convex hull contains the origin
must itself be small.  This is the weighted squared-distance identity,
without any candidate symmetry, dimension count, or sampling hypothesis.
-/

namespace DiskCovering.N19.Lower.Geometry.BarycenterWitnessRadius
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub weighted_sqDist_identity)

open scoped BigOperators
noncomputable section

theorem sqNorm_lt {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → Point)
    (p : Point) {R q : ℝ} (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * (a i).1 = 0)
    (hy : ∑ i ∈ s, w i * (a i).2 = 0)
    (hvertex : ∀ i ∈ s, q < sqNorm (a i))
    (hrod : ∀ i ∈ s, sqDist p (a i) ≤ R) : sqNorm p < R-q := by
  have hid := weighted_sqDist_identity s w a p (0,0) hsum hx hy
  have hlow : q < ∑ i ∈ s, w i * sqNorm (a i) := by
    calc
      _ = ∑ i ∈ s, w i * q := by rw [← Finset.sum_mul, hsum, one_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty hs
        (fun i hi => mul_lt_mul_of_pos_left (hvertex i hi) (hw i hi))
  have hupp : (∑ i ∈ s, w i * sqDist p (a i)) ≤ R := by
    calc
      _ ≤ ∑ i ∈ s, w i * R := Finset.sum_le_sum
        (fun i hi => mul_le_mul_of_nonneg_left (hrod i hi) (hw i hi).le)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hd (v : Point) : sqDist (0,0) v = sqNorm v := by
    simp only [sqDist, sqNorm, zero_sub, neg_sq]
  simp only [hd] at hid
  linarith

theorem three_fifths {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → Point)
    (p : Point) {R : ℝ} (hR : 0 < R) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * (a i).1 = 0)
    (hy : ∑ i ∈ s, w i * (a i).2 = 0)
    (hvertex : ∀ i ∈ s, 3*R/5 < length (a i))
    (hrod : ∀ i ∈ s, sqDist p (a i) ≤ R^2) :
    length p < 4*R/5 ∧ ∀ i ∈ s, length (a i) < 9*R/5 := by
  have hsq (i : ι) (hi : i ∈ s) : (3*R/5)^2 < sqNorm (a i) := by
    rw [← length_sq]
    exact (sq_lt_sq₀ (by positivity) (length_nonneg _)).mpr (hvertex i hi)
  have hp := sqNorm_lt s w a p hs hw hsum hx hy hsq hrod
  have hplen : length p < 4*R/5 := by
    have hid := length_sq p
    nlinarith [length_nonneg p]
  refine ⟨hplen, ?_⟩
  intro i hi
  have hdist : length (vsub (a i) p) ≤ R := by
    apply length_le_of_sq_le hR.le
    have h := hrod i hi
    dsimp [sqDist, sqNorm, vsub] at h ⊢
    nlinarith
  have ht := length_vsub_triangle (a i) p (0,0)
  have hz (v : Point) : vsub v (0,0) = v := by ext <;> simp [vsub]
  simp only [hz] at ht
  linarith

end
end DiskCovering.N19.Lower.Geometry.BarycenterWitnessRadius
