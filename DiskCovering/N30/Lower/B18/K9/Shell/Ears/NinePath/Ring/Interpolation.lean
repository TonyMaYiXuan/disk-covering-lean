module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.MarkedAngles

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- One corner's share of the determinant, its angle price, and its opposite
squared half-edge price, at unit circumradius. -/
def part (w k a : ℝ):=Real.sin (2*a)/2+k*(1-Real.cos (2*a))/2+w*a

def lifted (w k a : ℝ):=part w k a+(1+|k|)*a^2
def slope (w k a : ℝ):=Real.cos (2*a)+k*Real.sin (2*a)+w+2*(1+|k|)*a

private theorem tangent (w k x : ℝ) : HasDerivAt (lifted w k) (slope w k x) x:=by
  have arg:= (hasDerivAt_id x).const_mul (2:ℝ)
  have s:=(Real.hasDerivAt_sin (2*x)).comp x arg
  have c:=(Real.hasDerivAt_cos (2*x)).comp x arg
  have p:=(((s.div_const 2).add ((((hasDerivAt_const x (1:ℝ)).sub c).const_mul k).div_const 2)).add
    ((hasDerivAt_id x).const_mul w)).add (((hasDerivAt_id x).pow 2).const_mul (1+|k|))
  convert p using 1 <;> first | rfl | (dsimp only [slope,id_eq];ring)

private theorem convex (w k : ℝ) : ConvexOn ℝ Set.univ (lifted w k):=by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact fun x _=>(tangent w k x).continuousAt.continuousWithinAt
  · exact fun x _=>(tangent w k x).differentiableAt.differentiableWithinAt
  · intro x _ y _ xy
    rw [(tangent w k x).deriv,(tangent w k y).deriv]
    have h : |2*x-2*y|=2*(y-x):=by rw [abs_of_nonpos (by linarith only [xy])];ring
    have a:=Real.abs_cos_sub_cos_le (2*x) (2*y)
    have b:=Real.abs_sin_sub_sin_le (2*x) (2*y)
    rw [h] at a b
    have s:=mul_le_mul_of_nonneg_left b (abs_nonneg k)
    rw [←abs_mul] at s
    dsimp only [slope]
    linarith only [(abs_le.mp a).2,(abs_le.mp s).2]

theorem interpolate (w k l d t : ℝ) (t0 : 0≤t) (t1 : t≤1) :
    part w k (l+t*d)≤(1-t)*part w k l+t*part w k (l+d)+(1+|k|)*d^2/4:=by
  have p:=(convex w k).2 (Set.mem_univ l) (Set.mem_univ (l+d)) (sub_nonneg.mpr t1) t0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,lifted,show (1-t)*l+t*(l+d)=l+t*d by ring] at p
  have sq:=mul_nonneg (mul_nonneg (by positivity : 0≤1+|k|) (sq_nonneg d)) (sq_nonneg (t-1/2))
  linarith only [p,sq]

theorem determinant {x y z : ℝ} (total : x+y+z=Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin z=(Real.sin (2*x)+Real.sin (2*y)+Real.sin (2*z))/2:=by
  have cz : z=Real.pi-(x+y):=by linarith only [total]
  rw [Real.sin_add_sin,show (2*x+2*y)/2=x+y by ring,show (2*x-2*y)/2=x-y by ring,
    Real.sin_two_mul z,cz,Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_sub,Real.cos_add]
  ring

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
