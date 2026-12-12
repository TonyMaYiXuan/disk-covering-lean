module

public import DiskCovering.N29.Lower.B15.OwnerCone

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOwner
open Geometry.Basic (length sqNorm vsub)
open Geometry.Wheel.PolarChordDistance Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Circle.CircleDiskCapacity Geometry.FiniteComplex.FiniteCircularCaps Geometry.CentralPatch.DiskRayCone
open scoped Classical BigOperators
noncomputable section

def frame (a : ℝ) (p : Point) : Point :=
  (Real.cos a*p.1+Real.sin a*p.2, Real.cos a*p.2-Real.sin a*p.1)
theorem frame_sq (a : ℝ) (p : Point) : sqNorm (frame a p)=sqNorm p := by
  dsimp [sqNorm,frame]
  nlinarith only [congrArg (fun z : ℝ => (p.1^2+p.2^2)*z) (Real.sin_sq_add_cos_sq a)]
theorem frame_dist (a : ℝ) (p q : Point) : sqDist (frame a p) (frame a q)=sqDist p q := by
  calc
    _ = sqNorm (frame a (vsub p q)) := by dsimp [sqDist,sqNorm,frame,vsub]; ring
    _ = _ := frame_sq a _
theorem frame_polar (a r h : ℝ) : frame a (polarPoint r (a+h))=polarPoint r h := by
  apply Prod.ext <;> dsimp [frame,polarPoint] <;> rw [Real.cos_add,Real.sin_add] <;>
    nlinarith only [congrArg (fun z : ℝ => r*Real.cos h*z) (Real.sin_sq_add_cos_sq a),
      congrArg (fun z : ℝ => r*Real.sin h*z) (Real.sin_sq_add_cos_sq a)]
theorem frame_axis (w : Point) (pos : 0<length w) : frame (phase w) w=(length w,0) := by
  calc
    _ = frame (phase w) (polarPoint (length w) (phase w+0)) := by rw [add_zero,←phase_rep w pos]
    _ = _ := by rw [frame_polar]; simp [polarPoint]

/-- Uniform axial separation from the two ends of the radial interval.
Concavity in squared owner radius proves the bound throughout the interval. -/
theorem separation {t R x y : ℝ} (tlo : 889/1000<t) (thi : t<904/1000)
    (rlo : 2216/10000<R) (rhi : R≤(Root.cap:ℝ))
    (vlo : 6057/10000≤x^2+y^2) (vhi : x^2+y^2≤951/1000)
    (circle : (x-t)^2+y^2=R^2) :
    0<x ∧ 9/100 < |y| ∧ 4748/100000≤(x-1)^2+y^2 := by
  let v := x^2+y^2
  change 6057/10000≤v at vlo; change v≤951/1000 at vhi
  have eq : 2*t*x=v+t^2-R^2 := by dsimp [v]; nlinarith only [circle]
  have rr := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2216/10000) rlo.le 2
  have cap := pow_le_pow_left₀ (by linarith : 0≤R) rhi 2
  norm_num [Root.cap] at cap
  have tl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤889/1000) tlo.le 2
  have th := pow_le_pow_left₀ (by linarith : 0≤t) thi.le 2
  have xpos : 0<x := by
    by_contra! neg
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤2*t) neg
    nlinarith only [eq,vlo,tl,cap,this]
  let U := v+(904/1000)^2-(2216/10000)^2
  have xmax : (2*(889/1000:ℝ))*x≤U := by
    dsimp [U]; nlinarith only [mul_le_mul_of_nonneg_right tlo.le xpos.le,eq,th,rr]
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) xpos.le) xmax 2
  have conc := mul_nonneg (sub_nonneg.mpr vlo) (sub_nonneg.mpr vhi)
  have ypos : (9/100:ℝ)^2<y^2 := by
    dsimp [U] at sq
    nlinarith only [sq,conc,vlo,vhi,show v=x^2+y^2 from rfl]
  have yfar : 9/100 < |y| := by
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ)≤9/100) (abs_nonneg y)).mp
    simpa [sq_abs] using ypos
  have capv := mul_le_mul_of_nonpos_right vhi (by linarith : t-1≤0)
  -- Multiplication by a nonpositive coefficient reverses the radius ceiling.
  have exactD : t*((x-1)^2+y^2)=t-t^2+R^2+(t-1)*v := by
    dsimp [v] at eq ⊢
    nlinarith only [eq]
  have ct := mul_nonneg (sub_nonneg.mpr tlo.le) (sub_nonneg.mpr thi.le)
  have lowD : t*(4748/100000)≤t*((x-1)^2+y^2) := by
    rw [exactD]
    nlinarith only [capv,ct,rr,tlo,thi]
  exact ⟨xpos,yfar,le_of_mul_le_mul_left lowD (by linarith)⟩

/-- A disk on one side of the circumcenter axis misses the opposite part of
the merged unit-circle arc. Includes both reflected placements. -/
theorem no_opposite {x y h : ℝ} (xpos : 0<x) (yfar : 9/100 < |y|)
    (axial : 4748/100000≤(x-1)^2+y^2) (hh : |h|≤(gammaMax:ℝ))
    (near : (x-Real.cos h)^2+(y-Real.sin h)^2≤(Root.cap:ℝ)^2) :
    (0<y → -(cut:ℝ)≤h) ∧ (y≤0 → h≤cut) := by
  have cost : (x-Real.cos h)^2+(y-Real.sin h)^2=
      (x-1)^2+y^2+2*x*(1-Real.cos h)-2*y*Real.sin h := by
    nlinarith only [Real.sin_sq_add_cos_sq h]
  have xx := mul_nonneg xpos.le (sub_nonneg.mpr (Real.cos_le_one h))
  have d := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ angles_checked.2.2.2.2).1
  norm_num at d
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  norm_num [gammaMax] at hl hu
  norm_num [Root.cap] at near
  constructor
  · intro pos
    by_contra! neg
    rw [abs_of_pos pos] at yfar
    have si := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=(cut:ℝ)) (y:=-h)
      (by norm_num [cut]; linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) (by linarith)
    rw [Real.sin_neg] at si
    have paid := mul_le_mul (le_of_lt yfar) (d.trans si) (by norm_num) pos.le
    nlinarith only [paid,cost,xx,near,axial]
  · intro neg
    by_contra! pos
    rw [abs_of_nonpos neg] at yfar
    have si := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=(cut:ℝ)) (y:=h)
      (by norm_num [cut]; linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) pos.le
    have paid := mul_le_mul (le_of_lt yfar) (d.trans si) (by norm_num) (neg_nonneg.mpr neg)
    nlinarith only [paid,cost,xx,near,axial]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOwner
