module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseSharp

@[expose] public section

/-! A pair of arbitrary pointwise port allowances is priced at their
common actual phase. The allowances can include any proved radial or
same-owner bonus; none is optimized independently of that phase. -/
namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase

noncomputable section

theorem port_pair_price {v₀ v₁ b₀ b₁ p k e₀ e₁ η : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2)) (hk : 0 < k)
    (he : η ≤ Real.pi*k/2)
    (h₀ : v₀ ≤ b₀-(k/2)*(1-Real.sin (Real.pi*p))-e₀)
    (h₁ : v₁ ≤ b₁-(k/2)*(1-Real.sin (Real.pi*p))-e₁) :
    v₀+v₁-η*p ≤ b₀+b₁-(e₀+e₁)-η/2+5*η^2/(96*k) := by
  let w := 1/2-p
  have hw : w ∈ Set.Icc (0 : ℝ) (1/2) := by
    dsimp only [w]
    constructor <;> linarith only [hp.1,hp.2]
  have hc : Real.cos (Real.pi*w)=Real.sin (Real.pi*p) := by
    rw [show Real.pi*w=Real.pi/2-Real.pi*p by dsimp only [w];ring,
      Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hq := sharp_quadratic_price hk he hw
  rw [hc] at hq
  dsimp only [w] at hq
  nlinarith only [h₀,h₁,hq]

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
