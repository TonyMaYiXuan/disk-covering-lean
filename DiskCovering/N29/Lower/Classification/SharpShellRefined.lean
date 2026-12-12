module

public import DiskCovering.N29.Lower.Classification.SharpShell

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SharpShell
/-- Certified lower sine and cosine from repeated doubling on [0,1]. -/
def lowerPair : ℕ → ℚ → ℚ×ℚ
  | 0,t => (t-t^3/6,1-t^2/2)
  | k+1,t =>
    let pair := lowerPair k (t/2)
    let s := pair.1
    let c := pair.2
    (2*s*c,2*c^2-1)

theorem lowerPair_sound (k : ℕ) (x : ℚ) (h0 : 0≤(x:ℝ)) (h1 : (x:ℝ)≤1) :
    0≤((lowerPair k x).1:ℝ) ∧ ((lowerPair k x).1:ℝ)≤Real.sin x ∧
    1-(x:ℝ)^2/2≤((lowerPair k x).2:ℝ) ∧ ((lowerPair k x).2:ℝ)≤Real.cos x := by
  induction k generalizing x with
  | zero =>
    simp only [lowerPair,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
    have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) h0
    refine ⟨by nlinarith only [cube,h0],Real.sin_ge_sub_cube h0,le_rfl,Real.one_sub_sq_div_two_le_cos⟩
  | succ k ih =>
    let y := x/2
    have half : (y:ℝ)=(x:ℝ)/2 := by norm_num [y]
    have y0 : 0≤(y:ℝ) := by rw [half];linarith
    have y1 : (y:ℝ)≤1/2 := by rw [half];linarith
    obtain ⟨s0,ss,c0,cc⟩ := ih y y0 (by linarith)
    let s : ℝ := (lowerPair k y).1
    let c : ℝ := (lowerPair k y).2
    change 0≤s at s0
    change s≤Real.sin (y:ℝ) at ss
    change 1-(y:ℝ)^2/2≤c at c0
    change c≤Real.cos (y:ℝ) at cc
    have base : 0≤1-(y:ℝ)^2/2 := by nlinarith only [pow_le_pow_left₀ y0 y1 2]
    have cpos := base.trans c0
    have sinId := Real.sin_two_mul (y:ℝ)
    have cosId := Real.cos_two_mul (y:ℝ)
    rw [show 2*(y:ℝ)=(x:ℝ) by rw [half];ring] at sinId cosId
    simp only [lowerPair,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
    change 0≤2*s*c ∧ 2*s*c≤Real.sin (x:ℝ) ∧ 1-(x:ℝ)^2/2≤2*c^2-1 ∧ 2*c^2-1≤Real.cos (x:ℝ)
    refine ⟨mul_nonneg (by linarith) cpos,?_,?_,?_⟩
    · nlinarith only [sinId,mul_le_mul ss cc cpos (s0.trans ss)]
    · have square := pow_le_pow_left₀ base c0 2
      rw [half] at square
      nlinarith only [square,sq_nonneg ((x:ℝ)^2)]
    · nlinarith only [cosId,pow_le_pow_left₀ cpos cc 2]

def refined : Model := ⟨fun x => (lowerPair 3 x).1,fun x => (lowerPair 3 x).2⟩
theorem refined_sound : refined.Sound := by
  constructor
  · intro x t lo le hi
    exact (lowerPair_sound 3 x lo (le.trans hi)).2.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) le)
  · intro x t lo le hi
    exact (lowerPair_sound 3 x (lo.trans le) hi).2.2.2.trans (Real.cos_le_cos_of_nonneg_of_le_pi
      lo (by linarith [Real.pi_gt_three]) le)
end DiskCovering.N29.Lower.Classification.SharpShell
