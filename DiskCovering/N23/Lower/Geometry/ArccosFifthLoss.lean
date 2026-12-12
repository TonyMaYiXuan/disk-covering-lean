module

public import DiskCovering.N23.Lower.Geometry.ArcsinFifthLower

@[expose] public section

/-! A reusable complementary half-angle estimate. Any proved lower
bound on its sine square may be supplied, without a numerical angle
grid or a hypothesis about a local stationary point. -/
namespace DiskCovering.N23.Lower.Geometry.ArccosFifthLoss

noncomputable section

theorem angle_bound {c x : ℝ} (hc : c∈Set.Icc (-1 : ℝ) 1)
    (hx0 : 0≤x) (hx2 : x^2≤(1+c)/2) :
    Real.arccos c/(2*Real.pi)≤1/2-DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly x/Real.pi := by
  let δ:=(Real.pi-Real.arccos c)/2
  have hδ0 : 0≤δ:=by dsimp only [δ];linarith only [Real.arccos_le_pi c]
  have hδhi : δ≤Real.pi/2:=by dsimp only [δ];linarith only [Real.arccos_nonneg c]
  have hsin0 : 0≤Real.sin δ:=Real.sin_nonneg_of_nonneg_of_le_pi hδ0
    (by linarith only [hδhi,Real.pi_pos])
  have hcos : Real.cos (2*δ)=-c := by
    rw [show 2*δ=Real.pi-Real.arccos c by dsimp only [δ];ring,
      Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_arccos hc.1 hc.2]
    ring
  have hhalf : (Real.sin δ)^2=(1+c)/2 := by
    rw [Real.cos_two_mul_eq_one_sub] at hcos
    linarith only [hcos]
  have hxs : x≤Real.sin δ:=(sq_le_sq₀ hx0 hsin0).mp (by rwa [hhalf])
  have hx1 : x≤1:=hxs.trans (Real.sin_le_one _)
  have hangle:=Real.arcsin_le_arcsin hxs
  rw [Real.arcsin_sin (by linarith only [hδ0,Real.pi_pos]) hδhi] at hangle
  have hpoly : DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly x≤δ:=
    (DiskCovering.N23.Lower.Geometry.ArcsinFifthLower.poly_le_arcsin ⟨hx0,hx1⟩).trans hangle
  have hdiv:=div_le_div_of_nonneg_right hpoly Real.pi_pos.le
  have hid : Real.arccos c/(2*Real.pi)=1/2-δ/Real.pi := by
    dsimp only [δ]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hid]
  linarith only [hdiv]

end
end DiskCovering.N23.Lower.Geometry.ArccosFifthLoss
