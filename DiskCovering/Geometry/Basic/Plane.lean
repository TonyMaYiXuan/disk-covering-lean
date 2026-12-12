module

public import DiskCovering.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.Geometry.Basic

def dot (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2
def vsub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)
def vsmul (a : ℝ) (p : Point) : Point := (a * p.1, a * p.2)
def sqNorm (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2
noncomputable def length (p : Point) : ℝ := Real.sqrt (sqNorm p)

theorem sqNorm_nonneg (p : Point) : 0 ≤ sqNorm p := by
  unfold sqNorm
  positivity

theorem length_nonneg (p : Point) : 0 ≤ length p := Real.sqrt_nonneg _

theorem length_sq (p : Point) : length p ^ 2 = sqNorm p :=
  Real.sq_sqrt (sqNorm_nonneg p)

theorem dot_le_length_mul (p q : Point) : dot p q ≤ length p * length q := by
  have hp := length_sq p
  have hq := length_sq q
  have hpn := length_nonneg p
  have hqn := length_nonneg q
  have hdet := sq_nonneg (p.1 * q.2 - p.2 * q.1)
  have hd : (dot p q) ^ 2 ≤ (length p * length q) ^ 2 := by
    dsimp [dot, sqNorm] at *
    nlinarith [sq_nonneg (p.1 * q.1 + p.2 * q.2)]
  have hn : 0 ≤ length p * length q := mul_nonneg hpn hqn
  nlinarith

theorem length_le_of_sq_le {p : Point} {b : ℝ} (hb : 0 ≤ b)
    (h : sqNorm p ≤ b ^ 2) : length p ≤ b := by
  have := length_sq p
  have := length_nonneg p
  nlinarith

theorem cap_force_lower {f a q : Point} {lam b : ℝ}
    (hlam : 0 ≤ lam) (hq : length q = 1) (hcap : b ≤ dot a q) :
    lam * b - length (vsub (vsmul lam a) f) ≤ dot f q := by
  have h := dot_le_length_mul (vsub (vsmul lam a) f) q
  rw [hq, mul_one] at h
  have hm := mul_le_mul_of_nonneg_left hcap hlam
  dsimp [dot, vsub, vsmul] at h hm ⊢
  nlinarith

/-- The elementary identity behind the common-witness covering lemma. -/
theorem weighted_sqDist_identity {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → Point) (p x : Point)
    (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * (a i).1 = x.1)
    (hy : ∑ i ∈ s, w i * (a i).2 = x.2) :
    ∑ i ∈ s, w i * sqDist x (a i) =
      (∑ i ∈ s, w i * sqDist p (a i)) - sqDist x p := by
  have hterm (i : ι) : w i * sqDist x (a i) = w i * sqDist p (a i) +
      w i * (x.1 ^ 2 + x.2 ^ 2 - p.1 ^ 2 - p.2 ^ 2) -
      2 * (x.1 - p.1) * (w i * (a i).1) -
      2 * (x.2 - p.2) * (w i * (a i).2) := by
    unfold sqDist
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum, hx, hy]
  unfold sqDist
  ring

/-- Common-witness covering, with explicit barycentric coordinates. This is
the upper-covering lemma used by the triangle certificate. -/
theorem common_witness_covers {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → Point) (p x : Point) (r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * (a i).1 = x.1)
    (hy : ∑ i ∈ s, w i * (a i).2 = x.2)
    (hcover : ∀ i ∈ s, sqDist p (a i) ≤ r^2) :
    ∃ i ∈ s, sqDist x (a i) ≤ r^2 := by
  have hnonneg : 0 ≤ sqDist x p := by unfold sqDist; positivity
  have hupper : (∑ i ∈ s, w i * sqDist x (a i)) ≤ r^2 := by
    rw [weighted_sqDist_identity s w a p x hsum hx hy]
    calc
      _ ≤ ∑ i ∈ s, w i * r^2 := by
        have h := Finset.sum_le_sum (s := s)
          (fun i hi => mul_le_mul_of_nonneg_left (hcover i hi) (hw i hi))
        linarith
      _ = r^2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hpositive : ∃ i ∈ s, 0 < w i :=
    (Finset.sum_pos_iff_of_nonneg hw).mp (by rw [hsum]; norm_num)
  obtain ⟨i, hi, hwi⟩ := hpositive
  by_contra! hn
  have hstrict : (∑ j ∈ s, w j * r^2) < ∑ j ∈ s, w j * sqDist x (a j) := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left (le_of_lt (hn j hj)) (hw j hj)
    · exact ⟨i, hi, mul_lt_mul_of_pos_left (hn i hi) hwi⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  exact (not_lt_of_ge hupper) hstrict

end DiskCovering.Geometry.Basic
