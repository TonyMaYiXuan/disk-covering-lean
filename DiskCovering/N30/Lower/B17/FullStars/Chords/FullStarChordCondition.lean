module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordCondition
open Set Real DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio
noncomputable section

private theorem mix_nonneg {x y a b:ℝ} (hx:x∈Ioo 0 Real.pi) (hy:y∈Ioo 0 Real.pi)
    (ha:0≤a) (hb:0≤b) (hab:a+b=1) : a*x+b*y∈Ioo 0 Real.pi := by
  simpa only [smul_eq_mul] using (convex_Ioo (0:ℝ) Real.pi) hx hy ha hb hab

/-- At fixed division of the base angles the product of the angle and the sine ratio
is convex. Monotonicity gives the mixed term with both possible endpoint orders. -/
theorem radial_product {u:ℝ} (hu:u∈Icc (0:ℝ) 1) : ConvexOn ℝ (Ioo 0 Real.pi) (fun x=>x*ratio u x) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have av:ratio u (a*x+b*y)≤a*ratio u x+b*ratio u y:=by
    simpa only [smul_eq_mul] using (DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio.convex hu).2 hx hy ha hb hab
  have corr:0≤(x-y)*(ratio u x-ratio u y):=by
    rcases le_total x y with le|le
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (sub_nonpos.mpr (monotone hu hx hy le))
    · exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (monotone hu hy hx le))
  have C:=mul_nonneg (mul_nonneg ha hb) corr
  have h:=mul_le_mul_of_nonneg_left av (mix_nonneg hx hy ha hb hab).1.le
  calc _≤(a*x+b*y)*(a*ratio u x+b*ratio u y):=h
       _≤(a+b)*(a*(x*ratio u x)+b*(y*ratio u y)):=by nlinarith only [C]
       _=_:=by rw [hab,one_mul]

theorem leg_square {u:ℝ} (hu:u∈Icc (0:ℝ) 1) : ConvexOn ℝ (Ioo 0 Real.pi) (fun x=>(ratio u x)^2) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have av:ratio u (a*x+b*y)≤a*ratio u x+b*ratio u y:=by
    simpa only [smul_eq_mul] using (DiskCovering.N30.Lower.B17.FullStars.FullStarSineRatio.convex hu).2 hx hy ha hb hab
  have s:=nonneg hu (mix_nonneg hx hy ha hb hab)
  have c:=mul_nonneg (mul_nonneg ha hb) (sq_nonneg (ratio u x-ratio u y))
  calc _≤(a*ratio u x+b*ratio u y)^2:=pow_le_pow_left₀ s av 2
       _≤(a+b)*(a*(ratio u x)^2+b*(ratio u y)^2):=by nlinarith only [c]
       _=_:=by rw [hab,one_mul]

def capArea (u h:ℝ):ℝ:=(cos (u*h)-cos h)/sin h

private theorem axis_deriv (u x:ℝ):HasDerivAt (fun t=>capArea t x) (-(x*ratio u x)) u:=by
  have h:HasDerivAt (fun t:ℝ=>t*x) x u:=by simpa using (hasDerivAt_id u).mul_const x
  have d:=((((hasDerivAt_cos (u*x)).comp u h).sub_const (cos x)).div_const (sin x))
  exact d.congr_deriv (by unfold ratio;ring)

/-- The area divided by the squared half chord is convex in the supplementary apex
angle. Differentiate the Jensen difference in the shape parameter; its value at one is zero. -/
theorem area_convex {u:ℝ} (hu:u∈Icc (0:ℝ) 1) : ConvexOn ℝ (Ioo 0 Real.pi) (capArea u) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  let m:=a*x+b*y
  let G (v:ℝ):=a*capArea v x+b*capArea v y-capArea v m
  have derivG (v:ℝ):HasDerivAt G (m*ratio v m-a*(x*ratio v x)-b*(y*ratio v y)) v:=by
    have d:=(((axis_deriv v x).const_mul a).add ((axis_deriv v y).const_mul b)).sub (axis_deriv v m)
    exact d.congr_deriv (by ring)
  have anti : AntitoneOn G (Icc (0:ℝ) 1):=by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun v _=>(derivG v).continuousAt.continuousWithinAt)
    · exact fun v _=>(derivG v).hasDerivWithinAt
    · intro v hv
      have h:=(radial_product (interior_subset hv)).2 hx hy ha hb hab
      simp only [smul_eq_mul] at h
      dsimp only [m]
      linarith only [h]
  have g:=anti hu (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨by norm_num,le_rfl⟩) hu.2
  have z:G 1=0:=by simp [G,capArea]
  rw [z] at g
  simpa only [G,m,sub_nonneg,smul_eq_mul] using g

def value (u d w l r slope offset h:ℝ):ℝ:=
  w*d^2*capArea |2*u-1| h+(4*d^2*l)*(ratio u h)^2+(4*d^2*r)*(ratio (1-u) h)^2+slope*h+offset

theorem endpoints {u d w l r lo hi h slope offset:ℝ} (hu:u∈Icc (0:ℝ) 1)
    (hw:0≤w) (hl:0≤l) (hr:0≤r) (al:lo∈Ioo 0 Real.pi) (ah:hi∈Ioo 0 Real.pi) (atH:h∈Icc lo hi):
    value u d w l r slope offset h ≤ max (value u d w l r slope offset lo) (value u d w l r slope offset hi) := by
  have one:1-u∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr hu.2,by linarith only [hu.1]⟩
  have ab:|2*u-1|∈Icc (0:ℝ) 1:=⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩⟩
  have cv:ConvexOn ℝ (Ioo 0 Real.pi) (value u d w l r slope offset):=by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have A:=(area_convex ab).2 hx hy ha hb hab
    have X:=(leg_square hu).2 hx hy ha hb hab
    have Y:=(leg_square one).2 hx hy ha hb hab
    simp only [smul_eq_mul] at A X Y ⊢
    have aw:=mul_le_mul_of_nonneg_left A (mul_nonneg hw (sq_nonneg d))
    have lx:=mul_le_mul_of_nonneg_left X (show 0≤4*d^2*l by positivity)
    have ry:=mul_le_mul_of_nonneg_left Y (show 0≤4*d^2*r by positivity)
    unfold value
    linear_combination aw+lx+ry-offset*hab
  exact cv.le_max_of_mem_Icc al ah atH

end
end DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordCondition
