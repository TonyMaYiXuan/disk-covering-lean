module

public import DiskCovering.N29.Lower.B17.Fan.Scalar

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
open Fan.B17Unit22.FanScalar

private theorem signed_error (c z d : ℝ) (hz : |z|≤d) : -(|c| * d)≤c*z := by
  have a := (abs_mul c z).trans_le (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
  exact (abs_le.mp a).1

theorem lower_tangent (q : Coeff) (m h : ℝ) :
    val q m+slope q m*h-(errorFactor q:ℝ)*h^2≤val q (m+h) := by
  have s := signed_error (1/2) _ _ (sin_err (2*m) (2*h))
  have c := signed_error (-2*(q.w:ℝ)) _ _ (cos_err (2*m) (2*h))
  have e := signed_error (q.e:ℝ) _ _ (sin_err m h)
  rw [abs_mul,abs_neg] at c
  norm_num at s c
  dsimp only [val,Fan.B17Unit22.FanScalar.slope,errorFactor]
  push_cast
  rw [show 2*(m+h)=2*m+2*h by ring]
  linarith only [s,c,e]

private theorem variance {a b c x y z t l h : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (sum : a+b+c=1) (mean : a*x+b*y+c*z=t)
    (px : x∈Set.Icc l h) (py : y∈Set.Icc l h) (pz : z∈Set.Icc l h) :
    a*(x-t)^2+b*(y-t)^2+c*(z-t)^2≤(h-l)^2/4 := by
  have xx := mul_nonneg a0 (mul_nonneg (sub_nonneg.mpr px.1) (sub_nonneg.mpr px.2))
  have yy := mul_nonneg b0 (mul_nonneg (sub_nonneg.mpr py.1) (sub_nonneg.mpr py.2))
  have zz := mul_nonneg c0 (mul_nonneg (sub_nonneg.mpr pz.1) (sub_nonneg.mpr pz.2))
  have m := congrArg (fun s : ℝ=>s*(2*t-h-l)) mean
  have s := congrArg (fun u : ℝ=>u*(h*l-t^2)) sum
  nlinarith only [xx,yy,zz,m,s,sq_nonneg (2*t-h-l)]

theorem interpolate (q : Coeff) {a b c x y z t l h : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (sum : a+b+c=1) (mean : a*x+b*y+c*z=t)
    (px : x∈Set.Icc l h) (py : y∈Set.Icc l h) (pz : z∈Set.Icc l h) :
    val q t≤a*val q x+b*val q y+c*val q z+(errorFactor q:ℝ)*(h-l)^2/4 := by
  have one (u : ℝ) := lower_tangent q t (u-t)
  have xx := mul_le_mul_of_nonneg_left (one x) a0
  have yy := mul_le_mul_of_nonneg_left (one y) b0
  have zz := mul_le_mul_of_nonneg_left (one z) c0
  rw [show t+(x-t)=x by ring] at xx
  rw [show t+(y-t)=y by ring] at yy
  rw [show t+(z-t)=z by ring] at zz
  have shift := congrArg (fun m : ℝ=>slope q t*m) mean
  have unit := congrArg (fun m : ℝ=>m*(val q t-slope q t*t)) sum
  have e : 0≤(errorFactor q:ℝ) := by unfold errorFactor;push_cast;positivity
  have var := mul_le_mul_of_nonneg_left (variance a0 b0 c0 sum mean px py pz) e
  linarith only [xx,yy,zz,shift,unit,var]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
