module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenRim
public import DiskCovering.Energy.SupportCapacity.PolygonRayCover

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.MixedRim
open Root (radius)
open DiskCovering.Geometry.Basic (cross dot length sqDist_eq sqNorm vsmul)
open DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped Classical
noncomputable section

def ray (p : Point) : Point := vsmul (1/length p) p

theorem ray_rep {p : Point} {a : ℝ} (hp : 0<length p) (h : p=polarPoint (length p) a) :
    ray p=polarPoint 1 a := by
  have x:=congrArg Prod.fst h
  have y:=congrArg Prod.snd h
  change p.1=length p*Real.cos a at x
  change p.2=length p*Real.sin a at y
  apply Prod.ext
  · change (1/length p)*p.1=1*Real.cos a
    rw [x];field_simp [hp.ne']
  · change (1/length p)*p.2=1*Real.sin a
    rw [y];field_simp [hp.ne']

theorem ray_length {p : Point} (hp : 0<length p) : length (ray p)=1 := by
  rw [ray,DiskCovering.Geometry.Wheel.RelativeLiftAngle.length_smul (by positivity)]
  field_simp [hp.ne']

theorem ray_increment {p q : Point} (hp : 0<length p) (hq : 0<length q) :
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (ray p) (ray q)=DiskCovering.Geometry.Basic.SignedAngle.value p q := by
  have x : 0<length (ray p):=by rw [ray_length hp];norm_num
  have y : 0<length (ray q):=by rw [ray_length hq];norm_num
  rw [←Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment x y]
  have c : cross (ray p) (ray q)=(1/length p*(1/length q))*cross p q:=by dsimp [ray,cross,vsmul];ring
  have pos : 0<1/length p*(1/length q):=by positivity
  simp only [DiskCovering.Geometry.Basic.SignedAngle.value,c,mul_nonneg_iff_of_pos_left pos]
  simp only [ray,DiskCovering.Geometry.Wheel.RelativeLiftAngle.angle_smul (show 0<1/length p by positivity) (show 0<1/length q by positivity) hp hq]

/-- A tangent disk represents the angular interval about axis a of half-width t.
The unit rays at both ends lie on it. -/
structure Cap where
  a : ℝ
  t : ℝ
  nonneg : 0≤t
  short : t<Real.pi/2

namespace Cap
def point (c : Cap) : Point := polarPoint (1/Real.cos c.t) c.a
def radius (c : Cap) : ℝ :=Real.sin c.t/Real.cos c.t
def zero : Cap := ⟨0,0,le_rfl,by positivity⟩

theorem cos_pos (c : Cap) : 0<Real.cos c.t:=
  Real.cos_pos_of_mem_Ioo ⟨by linarith only [c.nonneg,Real.pi_pos],c.short⟩

theorem size (c : Cap) : length c.point=1/Real.cos c.t := by
  change Real.sqrt (sqNorm (polarPoint _ _))=_
  have co:=cos_pos c
  rw [sqNorm_polarPoint,Real.sqrt_sq (by positivity)]

theorem physical (c : Cap) : 0≤c.radius ∧ c.radius<length c.point ∧
    DiskCovering.Geometry.CentralPatch.DiskRayCone.width c.point c.radius=c.t/Real.pi := by
  have h:=cos_pos c
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi c.nonneg (by linarith only [c.short,Real.pi_pos])
  have sine:=Real.sin_sq_add_cos_sq c.t
  have low : Real.sin c.t<1:=by nlinarith only [sine,sq_pos_of_pos h,sn]
  rw [size]
  refine ⟨div_nonneg sn h.le,(div_lt_div_iff_of_pos_right h).mpr low,?_⟩
  dsimp only [DiskCovering.Geometry.CentralPatch.DiskRayCone.width,DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture]
  rw [size]
  have ratio : c.radius/(1/Real.cos c.t)=Real.sin c.t:=by dsimp [radius];field_simp [h.ne']
  rw [ratio,Real.arcsin_sin (by linarith only [c.nonneg,Real.pi_pos]) c.short.le]

theorem contains {a : ℝ} (c : Cap) (yes : Real.cos c.t≤Real.cos (a-c.a)) :
    sqDist (polarPoint 1 a) c.point≤c.radius^2 := by
  have co:=cos_pos c
  rw [point,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,←Real.cos_neg (c.a-a),neg_sub]
  have inv : 0≤1/Real.cos c.t:=by positivity
  calc
    _ ≤ 1+(1/Real.cos c.t)^2-2*((1/Real.cos c.t)*Real.cos c.t) := by
      nlinarith only [mul_le_mul_of_nonneg_left yes inv]
    _ = c.radius^2 := by
      unfold radius
      field_simp [co.ne']
      nlinarith only [Real.sin_sq_add_cos_sq c.t]

end Cap

theorem edge_cap {p q : Point} (hp : 0<length p) (hq : 0<length q)
    (short : DiskCovering.Geometry.Basic.VectorAngle.angle p q<Real.pi) :
    ∃ c : Cap, c.t=DiskCovering.Geometry.Basic.VectorAngle.angle p q/2 ∧
      sqDist (ray p) c.point≤c.radius^2 ∧ sqDist (ray q) c.point≤c.radius^2 := by
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value p q
  let a:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase p
  have repr:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep p hp
  have repr' :=DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase hp repr (q:=q)
  let c : Cap:=⟨a+d/2,|d|/2,by positivity,by rw [show |d|=DiskCovering.Geometry.Basic.VectorAngle.angle p q from DiskCovering.Geometry.Basic.SignedAngle.abs_value p q];linarith⟩
  have h : Real.cos c.t=Real.cos (d/2):=by
    change Real.cos (|d|/2)=_
    have eq : |d/2|=|d|/2:=by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [←eq,Real.cos_abs]
  refine ⟨c,by change |d|/2=_;rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value],?_,?_⟩
  · rw [ray_rep hp repr]
    apply c.contains
    change Real.cos c.t≤Real.cos (a-(a+d/2))
    rw [show a-(a+d/2)= -(d/2) by ring,Real.cos_neg,h]
  · rw [ray_rep hq repr']
    apply c.contains
    change Real.cos c.t≤Real.cos ((a+d)-(a+d/2))
    rw [show (a+d)-(a+d/2)=d/2 by ring,h]

theorem owner_cap {o : Point} {r : ℝ} (nr : 0≤r) (far : r<length o) :
    ∃ c : Cap,c.t=Real.arcsin (r/length o) ∧
    ∀p : Point,0<length p → sqDist p o≤r^2 → sqDist (ray p) c.point≤c.radius^2 := by
  have op:=nr.trans_lt far
  let t:=Real.arcsin (r/length o)
  have pos : 0≤t:=by simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg nr op.le)
  have lim : t<Real.pi/2:=Real.arcsin_lt_pi_div_two.mpr ((div_lt_one op).mpr far)
  let c : Cap:=⟨DiskCovering.Geometry.CentralPatch.DiskRayCone.phase o,t,pos,lim⟩
  refine ⟨c,rfl,?_⟩
  intro p pp rod
  have oa:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep o op
  have pa:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep p pp
  have angle:=Energy.Analytic.RadialEndpointCapacity.rod_angle_cap nr far rod
  have lower:=Real.cos_le_cos_of_nonneg_of_le_pi (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc o p).1
    (by linarith only [lim,Real.pi_pos] : t≤Real.pi) angle
  have polar : dot o p=length o*length p*Real.cos (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase p-DiskCovering.Geometry.CentralPatch.DiskRayCone.phase o):=by
    calc _=dot (polarPoint (length o) (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase o)) (polarPoint (length p) (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase p)):=congrArg₂ dot oa pa
         _=_:=dot_polarPoint _ _ _ _
  have same:=mul_left_cancel₀ (mul_ne_zero op.ne' pp.ne') ((DiskCovering.Geometry.Basic.VectorAngle.gram o p).symm.trans polar)
  rw [ray_rep pp pa]
  exact c.contains (lower.trans_eq same)

end
end DiskCovering.N30.Lower.B17.OneDeep.MixedRim
