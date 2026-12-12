module

public import DiskCovering.N29.Lower.Classification.FiveAnglePrice

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FivePrice

def Apex (θ A edgeSq : ℝ) := θ∈Set.Icc 0 Real.pi ∧ ∃ R : ℝ,0≤R ∧ R≤1 ∧
  edgeSq=4*R^2*(Real.sin θ)^2 ∧ A≤R^2*f θ

theorem f_nonneg {θ : ℝ} (h : θ∈Set.Icc 0 Real.pi) : 0≤FivePrice.f θ := by
  have s := Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  have c := Real.neg_one_le_cos θ
  unfold FivePrice.f; rw [Real.sin_two_mul]
  nlinarith only [mul_nonneg s (by linarith only [c] : 0≤1+Real.cos θ)]

theorem single_chart {θ A edgeSq : ℝ} (h : Apex θ A edgeSq) : A+(rate:ℝ)*θ≤(single:ℝ) := by
  obtain ⟨ang,R,lo,up,_,pay⟩ := h
  have sq : R^2≤1 := by nlinarith only [lo,up,mul_nonneg lo (sub_nonneg.mpr up)]
  linarith only [pay,mul_le_mul_of_nonneg_right sq (f_nonneg ang),(charges ang).1]

theorem paired_chart {θ a A B edgeSq : ℝ} (left : Apex θ A edgeSq) (right : Apex a B edgeSq)
    (cap : B≤13/10) : A+B+(rate:ℝ)*θ≤(pair:ℝ) := by
  obtain ⟨ang,R,R₀,R₁,side,pay⟩ := left
  obtain ⟨γ,T,t₀,t₁,eq,other⟩ := right
  have sq : R^2≤1 := by nlinarith only [R₀,R₁,mul_nonneg R₀ (sub_nonneg.mpr R₁)]
  rcases (charges ang).2 with hi|⟨low,high⟩
  · linarith only [pay,cap,hi,mul_le_mul_of_nonneg_right sq (f_nonneg ang)]
  · let u := T*Real.sin a
    let v := T*Real.cos a
    have u₀ : 0≤u := mul_nonneg t₀ (Real.sin_nonneg_of_nonneg_of_le_pi γ.1 γ.2)
    have eu : u^2+v^2=T^2 := by dsimp [u,v];rw [mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
    have unit : u^2+v^2≤1 := by rw [eu];nlinarith only [t₀,t₁,mul_nonneg t₀ (sub_nonneg.mpr t₁)]
    have sup := chord_support u₀ t₁ unit
    have ob : B≤u*(T+v) := by unfold f at other; rw [Real.sin_two_mul] at other;dsimp [u,v];linarith only [other]
    have uq : u^2=R^2*(Real.sin θ)^2 := by dsimp [u];rw [mul_pow];linarith only [side,eq]
    rw [uq] at sup
    let H := f θ+(slope:ℝ)*(Real.sin θ)^2
    have cost : A+B≤(intercept:ℝ)+R^2*H := by dsimp [H];linarith only [pay,sup,ob]
    by_cases neg : H≤0
    · linarith only [cost,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) neg,low]
    · have amt := mul_le_mul_of_nonneg_right sq (le_of_not_ge neg)
      dsimp [H] at amt cost
      linarith only [amt,cost,high]

end DiskCovering.N29.Lower.Classification.FivePrice
