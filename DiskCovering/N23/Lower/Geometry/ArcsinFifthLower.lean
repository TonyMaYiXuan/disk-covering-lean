module

public import DiskCovering.N23.Lower.Geometry.EarCurvature

@[expose] public section

/-! A continuous fifth-order arcsine lower bound, including both
endpoints. Its derivative proof uses a polynomial square identity and
the true sine/cosine circle, not a finite trigonometric certificate.
The supporting line of the same positive polynomial is retained for
the radial norm price below.
-/
namespace DiskCovering.N23.Lower.Geometry.ArcsinFifthLower
noncomputable section

def poly (x : ℝ) : ℝ := x+x^3/6+3*x^5/40
def slope (x : ℝ) : ℝ := 1+x^2/2+3*x^4/8

theorem slope_pos (x : ℝ) : 0<slope x := by
  unfold slope
  positivity

theorem hasDerivAt_poly (x : ℝ) : HasDerivAt poly (slope x) x := by
  have h:=((hasDerivAt_id x).add (((hasDerivAt_id x).pow 3).div_const 6)).add
    ((((hasDerivAt_id x).pow 5).const_mul 3).div_const 40)
  convert h using 1
  · funext y
    simp only [poly, Pi.add_apply, Pi.pow_apply, id_eq]
  · simp only [slope, id_eq]
    ring

private theorem cosine_slope_le_one {x : ℝ}
    (hx : x∈Set.Icc (0 : ℝ) (Real.pi/2)) :
    Real.cos x*slope (Real.sin x)≤1 := by
  have hs : 0≤Real.sin x:=Real.sin_nonneg_of_nonneg_of_le_pi hx.1
    (by linarith only [hx.2,Real.pi_pos])
  have hc : 0≤Real.cos x:=Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hx.1,Real.pi_pos],hx.2⟩
  have hcircle : (Real.cos x)^2=1-(Real.sin x)^2 := by
    linarith only [Real.sin_sq_add_cos_sq x]
  have hid : (Real.cos x*slope (Real.sin x))^2=
      1-(5/8)*(Real.sin x)^6-(15/64)*(Real.sin x)^8-
        (9/64)*(Real.sin x)^10 := by
    rw [mul_pow,hcircle]
    unfold slope
    ring
  have hsq : (Real.cos x*slope (Real.sin x))^2≤1 := by
    rw [hid]
    have h6 : 0≤(Real.sin x)^6:=by positivity
    have h8 : 0≤(Real.sin x)^8:=by positivity
    have h10 : 0≤(Real.sin x)^10:=by positivity
    linarith only [h6,h8,h10]
  have hnonneg : 0≤Real.cos x*slope (Real.sin x):=
    mul_nonneg hc (slope_pos _).le
  nlinarith only [hsq,hnonneg]

private theorem sine_residual_monotone :
    MonotoneOn (fun x : ℝ=>x-poly (Real.sin x))
      (Set.Icc (0 : ℝ) (Real.pi/2)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (by unfold poly;fun_prop)
  · intro x _
    exact ((hasDerivAt_id x).sub
      ((hasDerivAt_poly (Real.sin x)).comp x (Real.hasDerivAt_sin x))).hasDerivWithinAt
  · intro x hx
    have hh:=cosine_slope_le_one (show x∈Set.Icc (0 : ℝ) (Real.pi/2) from
      interior_subset hx)
    linarith only [hh]

theorem poly_le_arcsin {x : ℝ} (hx : x∈Set.Icc (0 : ℝ) 1) :
    poly x≤Real.arcsin x := by
  have ha0 : 0≤Real.arcsin x := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx.1
  have ha1:=Real.arcsin_le_pi_div_two x
  have h:=sine_residual_monotone
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) (Real.pi/2) from ⟨le_rfl,by positivity⟩)
    ⟨ha0,ha1⟩ ha0
  change 0 - poly (Real.sin 0) ≤ Real.arcsin x - poly (Real.sin (Real.arcsin x)) at h
  rw [Real.sin_zero, Real.sin_arcsin (by linarith only [hx.1]) hx.2] at h
  have hzero : poly 0=0:=by norm_num [poly]
  rw [hzero,sub_zero] at h
  linarith only [h]

theorem poly_monotone_nonneg {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    poly x≤poly y := by
  have h3:=pow_le_pow_left₀ hx hxy 3
  have h5:=pow_le_pow_left₀ hx hxy 5
  unfold poly
  linarith only [hxy,h3,h5]

/-- The exact positive polynomial remainder gives a global lower
supporting line, including targets below the support point.
-/
theorem poly_tangent {x x₀ : ℝ} (hx : 0≤x) (h₀ : 0≤x₀) :
    poly x₀+slope x₀*(x-x₀)≤poly x := by
  have hid : poly x-poly x₀-slope x₀*(x-x₀)=
      (x-x₀)^2*((x+2*x₀)/6+
        3*(x^3+2*x^2*x₀+3*x*x₀^2+4*x₀^3)/40) := by
    unfold poly slope
    ring
  have hrest : 0≤(x-x₀)^2*((x+2*x₀)/6+
      3*(x^3+2*x^2*x₀+3*x*x₀^2+4*x₀^3)/40) := by positivity
  linarith only [hid,hrest]

end
end DiskCovering.N23.Lower.Geometry.ArcsinFifthLower
