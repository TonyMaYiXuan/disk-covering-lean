module

public import DiskCovering.N29.Lower.B17.Bridge.CornerPrice
public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle)
open Geometry.Rod (orient)
open Set DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
noncomputable section

/-- The continuous expression rounded in table(2,eta,0) of the original
bridge surgery. The branch d>2 uses both the endpoint angle and the actual
negative signed area on the reflex branch. -/
def endpoint (k d : ℝ) :=
  let x := Real.arcsin (d/4)
  max (d*Real.cos x+k*(2*x)) (max (k*Real.pi)
    (if 2<d then k*(2*Real.pi-2*x)-(d-2)*Real.sin (2*x) else k*(2*Real.pi)))

theorem positive_cap {d a b w T k x : ℝ} (dp : 0<d) (xp : 0<x) (_top : x≤Real.pi/2)
    (sx : Real.sin x=d/4) (cx : 0≤Real.cos x) (wd : w∈Ioc (0:ℝ) Real.pi) (hk : 0≤k)
    (area : a*b*Real.sin w=2*T) (cl : 2*a*b*(1-Real.cos w)≤d^2) (lens : 16*T^2≤d^2*(16-d^2)) :
    T+k*w≤max (d*Real.cos x+k*(2*x)) (k*Real.pi) := by
  have v : (d*Real.cos x)^2=d^2*(16-d^2)/16 := by
    have f := Real.sin_sq_add_cos_sq x;rw [sx] at f
    nlinarith only [congrArg (fun z : ℝ => d^2*z) f]
  by_cases early : w≤2*x
  · have right : 0≤d*Real.cos x := mul_nonneg dp.le cx
    have sq : T^2≤(d*Real.cos x)^2 := by linarith only [lens,v]
    have low : T≤d*Real.cos x := (le_abs_self T).trans ((sq_le_sq₀ (abs_nonneg T) right).mp (by simpa only [sq_abs] using sq))
    exact (add_le_add low (mul_le_mul_of_nonneg_left early hk)).trans (le_max_left _ _)
  · have late := le_of_not_ge early
    have hw : 0<Real.sin (w/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [wd.1]) (by linarith only [wd.2,Real.pi_pos])
    have co : 0≤Real.cos (w/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [wd.1,Real.pi_pos],by linarith only [wd.2]⟩
    have half := Real.sin_sq_add_cos_sq (w/2)
    have si : Real.sin w=2*Real.sin (w/2)*Real.cos (w/2) := by rw [←Real.sin_two_mul];congr 1;ring
    have cs : Real.cos w=2*Real.cos (w/2)^2-1 := by rw [←Real.cos_two_mul];congr 1;ring
    have lower : 4*a*b*(Real.sin (w/2))^2≤d^2 := by rw [cs] at cl;nlinarith only [cl,congrArg (fun z : ℝ => 4*a*b*z) half]
    have proj := mul_le_mul_of_nonneg_right lower co
    rw [si] at area
    have cur : T+k*w≤curve d k w := by
      unfold curve
      apply add_le_add_left
      rw [←mul_div_assoc,le_div_iff₀ hw]
      nlinarith only [proj,congrArg (fun z : ℝ => 2*z*Real.sin (w/2)) area]
    have pay := interval_max (show w∈Icc (2*x) Real.pi from ⟨late,wd.2⟩) (chord_convex d k (by linarith only [xp]) le_rfl)
    have atX : curve d k (2*x)=d*Real.cos x+k*(2*x) := by
      unfold curve;rw [show 2*x/2=x by ring,sx];field_simp [dp.ne']
    have atPi : curve d k Real.pi=k*Real.pi := by simp [curve,Real.cos_pi_div_two]
    rw [atX,atPi] at pay;exact cur.trans pay

private theorem reflex_cap {d a b w T k x : ℝ} (big : 2<d) (xp : 0≤x) (top : x≤Real.pi/2)
    (sx : Real.sin x=d/4) (wd : w∈Ico Real.pi (2*Real.pi)) (_hk : 0≤k)
    (area : a*b*Real.sin w=2*T) (legs : 2*(d-2)≤a*b)
    (upper : d^2≤max 4 (8*(1-Real.cos w))) :
    T+k*w≤max (k*Real.pi) (k*(2*Real.pi-2*x)-(d-2)*Real.sin (2*x)) := by
  let bnd := Real.pi-2*x
  let h := w-Real.pi
  have low : 0≤h := sub_nonneg.mpr wd.1
  have stop : h≤bnd := by
    have chord : d^2≤8*(1-Real.cos w) := (le_max_iff.mp upper).resolve_left (by nlinarith only [big,sq_pos_of_pos (sub_pos.mpr big)])
    have cq : Real.cos (2*x)=1-d^2/8 := by rw [Real.cos_two_mul];nlinarith only [Real.sin_sq_add_cos_sq x,congrArg (fun z : ℝ => z^2) sx]
    by_contra! wrong
    have arg : 2*Real.pi-w<2*x := by dsimp only [h,bnd] at wrong;linarith only [wrong]
    have co := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith only [wd.2] : 0≤2*Real.pi-w) (by linarith only [top] : 2*x≤Real.pi) arg
    rw [Real.cos_two_pi_sub,cq] at co;linarith only [co,chord]
  have hi : bnd≤Real.pi := by dsimp only [bnd];linarith only [xp]
  have nonneg : 0≤Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi low (stop.trans hi)
  have rev : Real.sin w= -Real.sin h := by rw [show w=h+Real.pi by dsimp [h];ring,Real.sin_add_pi]
  rw [rev] at area
  have actual := mul_le_mul_of_nonneg_right legs nonneg
  let g := fun u : ℝ => k*(u+Real.pi)-(d-2)*Real.sin u
  have bound : T+k*w≤g h := by dsimp only [g,h] at *;linarith only [area,actual]
  have convex : ConvexOn ℝ (Icc 0 bnd) g := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv i j iz jz total
    have chord := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 (show u∈Icc (0:ℝ) Real.pi from ⟨hu.1,hu.2.trans hi⟩)
      (show v∈Icc (0:ℝ) Real.pi from ⟨hv.1,hv.2.trans hi⟩) iz jz total
    simp only [smul_eq_mul] at chord ⊢
    have weight := mul_le_mul_of_nonneg_left chord (sub_nonneg.mpr big.le)
    dsimp only [g]
    nlinarith only [weight,congrArg (fun s : ℝ => k*Real.pi*s) total]
  have peak := interval_max (show h∈Icc (0:ℝ) bnd from ⟨low,stop⟩) convex
  have left : g 0=k*Real.pi := by simp [g]
  have right : g bnd=k*(2*Real.pi-2*x)-(d-2)*Real.sin (2*x) := by
    simp only [g,bnd,Real.sin_pi_sub];ring
  rw [left,right] at peak
  exact bound.trans peak

/-- Every actual bridge metric satisfies the source table's continuous cap,
for arbitrary nonnegative angle rate and throughout all squared-chord bins. -/
theorem endpoint_sound {P A Z B : Point} (m : Metric P A Z B) {k : ℝ} (hk : 0≤k) :
    orient P A B/2+k*omega P A Z B≤endpoint k (length (Geometry.Basic.vsub A B)) := by
  let a := length (Geometry.Basic.vsub A P)
  let b := length (Geometry.Basic.vsub B P)
  let d := length (Geometry.Basic.vsub A B)
  let w := omega P A Z B
  let T := orient P A B/2
  let x := Real.arcsin (d/4)
  have d0 : 0≤d := length_nonneg _
  have total : d≤a+b := by simpa only [length_vsub_swap P B] using length_vsub_triangle A P B
  have cap : d≤4 := by linarith only [total,m.leftRod,m.rightRod]
  have dx : d^2=sqDist A B := length_sq _
  have sx : Real.sin x=d/4 := Real.sin_arcsin (by linarith only [d0]) (by linarith only [cap])
  have x0 : 0≤x := Real.arcsin_nonneg.mpr (by linarith only [d0])
  have x1 : x≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have cx : 0≤Real.cos x := Real.cos_arcsin_nonneg _
  have area : a*b*Real.sin w=2*T := by change _=2*(orient P A B/2);rw [m.area];ring
  have w0 : 0<w := m.bounds.1
  have w2 : w<2*Real.pi := m.bounds.2
  have lens := m.lens; rw [←dx] at lens
  change 16*T^2≤d^2*(16-d^2) at lens
  have absign : 0≤a*b := mul_nonneg (length_nonneg _) (length_nonneg _)
  by_cases zero : d=0
  · have tz : T=0 := by rw [zero] at lens;nlinarith only [lens,sq_nonneg T]
    change T+k*w≤endpoint k d
    simp only [endpoint,zero,show ¬(2:ℝ)<0 by norm_num,ite_false]
    exact (by rw [tz,zero_add];exact (mul_le_mul_of_nonneg_left w2.le hk).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have dp := lt_of_le_of_ne d0 (Ne.symm zero)
  have xp : 0<x := lt_of_le_of_ne x0 (fun e => by rw [←e,Real.sin_zero] at sx;linarith only [sx,dp])
  let neg := if 2<d then k*(2*Real.pi-2*x)-(d-2)*Real.sin (2*x) else k*(2*Real.pi)
  change T+k*w≤max (d*Real.cos x+k*(2*x)) (max (k*Real.pi) neg)
  by_cases front : w≤Real.pi
  · have cl := m.lower;rw [←dx] at cl
    have h := positive_cap dp xp x1 sx cx ⟨w0,front⟩ hk area cl lens
    exact h.trans (max_le_max_left _ (le_max_left _ _))
  have back := le_of_not_ge front
  by_cases wide : 2<d
  · have lo : 2*(d-2)≤a*b := by nlinarith only [total,mul_nonneg (sub_nonneg.mpr m.leftRod) (sub_nonneg.mpr m.rightRod)]
    have cl := m.upper;rw [←dx] at cl
    have h := reflex_cap wide x0 x1 sx ⟨back,w2⟩ hk area lo cl
    apply le_trans _ (le_max_right _ _)
    simpa only [neg,ite_eq_left wide] using h
  · have sn : Real.sin w≤0 := by
      rw [show w=(w-Real.pi)+Real.pi by ring,Real.sin_add_pi]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [back]) (by linarith only [w2]))
    have ts : T≤0 := by linarith only [area,mul_nonpos_of_nonneg_of_nonpos absign sn]
    have paid : T+k*w≤neg := by dsimp only [neg];rw [ite_eq_right wide];linarith only [ts,mul_le_mul_of_nonneg_left w2.le hk]
    exact paid.trans ((le_max_right _ _).trans (le_max_right _ _))

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
