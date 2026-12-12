module

public import DiskCovering.N30.Lower.B18.Planar.ProtectedPair
public import DiskCovering.Energy.Analytic.CosineCurvature
meta import DiskCovering.Energy.Analytic.CosineCurvature
meta import DiskCovering.N30.Lower.B18.Planar.ProtectedPair

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareProtected
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_triangle sqDist_eq sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification B16.Individual.Classification
noncomputable section

/-- Every deep disk is within two rods of the common port. Apply the actual covering
at the protected point opposite that port. -/
theorem port_radius {n : Nat} {K : ℝ} (V : RadialStrictVoronoiCover n K)
    (small : V.rho<upperRadius) (s : Point)
    (touch : ∀j∈deepSites V.center,length (vsub (V.center j) s)≤2*upperRadius) :
    length s≤7*upperRadius-1:=by
  let r:=1-4*upperRadius
  have hr:0<r:=by norm_num [r,upperRadius,upperRadiusQ]
  obtain ⟨q,u,hu,axis⟩:=Classification.TenDisk.alignment s
  let z:=q.inverse.apply (-r,0)
  have zlen:length z=r:=by
    unfold length z
    rw [q.inverse.sqNorm_apply]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  obtain ⟨j,hj,hz⟩:=Classification.ProtectedCore.served_by_deep V small zlen.le
  have near:=length_le_radius_of_sqDist_le V.radius_nonneg hz
  have far:=length_vsub_triangle z (V.center j) s
  have path:=touch j hj
  have bound:length (vsub z s)≤3*upperRadius:=by linarith only [near,far,path,small]
  have eq:=q.sqDist_apply z s
  rw [show q.apply z=(-r,0) from q.apply_inverse _,axis] at eq
  have val:length (vsub z s)^2=sqDist z s:=by rw [length_sq];rfl
  have rod:(r+u)^2=length (vsub z s)^2:=by
    dsimp [sqDist] at eq val
    nlinarith only [val,eq]
  have sep:r+u≤length (vsub z s):=(sq_le_sq₀ (by linarith) (length_nonneg _)).mp rod.le
  have sl:length s=u:=by
    unfold length
    rw [←q.sqNorm_apply s,axis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg hu]
  rw [sl]
  dsimp [r] at sep
  linarith only [bound,sep]

def limit : ℚ:=201251/1000000
def hq : ℚ:=7*upperRadiusQ-1
def cq : ℚ:=(Exact.Interval.RationalTrig.cosTurnBounds (limit/2)).2
private theorem arithmetic :
    0<hq ∧ hq≤cq ∧ (3*upperRadiusQ)^2<1+hq^2-2*hq*cq:=by native_decide

theorem window (x y : ℝ) (s : Point) (radius : length s≤7*upperRadius-1)
    (left : sqDist s (boundaryPoint x)≤(3*upperRadius)^2)
    (right : sqDist s (boundaryPoint y)≤(3*upperRadius)^2)
    (order : 0≤y-x) (short : y-x≤1/2) : y-x≤(limit:ℝ):=by
  by_contra! large
  let m:=(x+y)/2
  let C:=Real.cos (Real.pi*(y-x))
  have positive:0≤C:=Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le order],
     by nlinarith only [mul_le_mul_of_nonneg_left short Real.pi_pos.le]⟩
  have angular:=Energy.Analytic.CosineCurvature.turn_antitone (a:=((limit/2:ℚ):ℝ)) (b:=(y-x)/2)
    (by norm_num [limit]) (by push_cast;linarith) (by linarith)
  have cosLimit:=Exact.Interval.RationalTrig.cosTurn_enclosed (limit/2) (by norm_num [limit])
  have smallCos:C≤(cq:ℝ):=by
    dsimp only [C]
    rw [show Real.pi*(y-x)=2*Real.pi*((y-x)/2) by ring]
    exact angular.trans cosLimit.2
  have midpoint:dot s (boundaryPoint x)+dot s (boundaryPoint y)=2*C*dot s (boundaryPoint m):=by
    have a:2*Real.pi*x=2*Real.pi*m-Real.pi*(y-x):=by dsimp [m];ring
    have b:2*Real.pi*y=2*Real.pi*m+Real.pi*(y-x):=by dsimp [m];ring
    dsimp [dot,boundaryPoint,C]
    rw [a,b,Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add]
    ring
  have align:=dot_le_length_mul s (boundaryPoint m)
  rw [show length (boundaryPoint m)=1 from by simp [length,boundaryPoint_sqNorm],mul_one] at align
  rw [sqDist_eq,boundaryPoint_sqNorm,←length_sq] at left right
  have upper:=mul_le_mul_of_nonneg_left align (mul_nonneg (by norm_num : (0:ℝ)≤2) positive)
  have projection:=mul_le_mul_of_nonneg_right smallCos (length_nonneg s)
  have r0:length s≤(hq:ℝ):=by simpa [hq,upperRadius] using radius
  have hc:(hq:ℝ)≤(cq:ℝ):=by exact_mod_cast arithmetic.2.1
  have sq : ((3*upperRadius)^2:ℝ)<1+(hq:ℝ)^2-2*hq*cq:=by
    unfold upperRadius
    exact_mod_cast arithmetic.2.2
  nlinarith only [midpoint,upper,projection,left,right,sq,
    mul_nonneg (sub_nonneg.mpr r0) (show 0≤2*(cq:ℝ)-hq-length s by linarith only [hc,r0])]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareProtected
