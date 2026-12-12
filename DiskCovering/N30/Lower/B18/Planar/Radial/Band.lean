module

public import DiskCovering.N30.Lower.B18.Lenses.Windows
public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Exact.Interval.UnitTurnCosineBounds

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqDist_eq)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Wheel.PolarChordDistance

def radius (j : Nat) : ℚ := (j:ℚ)/256
def angle (a : Nat) : ℚ := (a:ℚ)/1000
def maxCos (a : Nat) := min 1 (Exact.Interval.RationalTrig.cosTurnBounds (angle a)).2

/-- The minimum of 1+r²−2rC on the true radial interval is reached at
the projection of C onto that interval. The same r is used by both prices. -/
def band (j k a : Nat) :=
  let C:=maxCos a
  let m:=max (radius j) (min (radius (j+1)) C)
  decide (0<j ∧ a≤500 ∧ (k*(218039432/1000000000:ℚ))^2<1+m^2-2*m*C)

def covered (j : Nat) (p : Nat × Nat) (maxima : Array (Nat × Nat)) :=
  band j 3 p.1 && band j 5 p.2 && maxima.toList.any (fun q=>decide (p.1≤q.1 ∧ p.2≤q.2 ∧ q.1+q.2<500))

noncomputable section

private theorem quadratic {l h C r : ℝ} (hr : l≤r ∧ r≤h) :
    let m:=max l (min h C)
    1+m^2-2*m*C≤1+r^2-2*r*C := by
  dsimp only
  by_cases low : C<l
  · rw [min_eq_right (low.le.trans (hr.1.trans hr.2)),max_eq_left low.le]
    nlinarith only [sq_nonneg (r-l),mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr low.le)]
  · by_cases high : h<C
    · rw [min_eq_left high.le,max_eq_right (hr.1.trans hr.2)]
      nlinarith only [sq_nonneg (h-r),mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr high.le)]
    · rw [min_eq_right (le_of_not_gt high),max_eq_right (le_of_not_gt low)]
      nlinarith only [sq_nonneg (r-C)]

private theorem polar (z : Point) (x : ℝ) (pos : 0<length z) :
    sqDist z (boundaryPoint x)=1+(length z)^2-
      2*length z*Real.cos (2*Real.pi*(x-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z)) := by
  have unit : boundaryPoint x=polarPoint 1 (2*Real.pi*x):=by simp [polarPoint,boundaryPoint]
  have phase : 2*Real.pi*DiskCovering.Geometry.CentralPatch.DiskRayCone.center z=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase z:=by
    unfold DiskCovering.Geometry.CentralPatch.DiskRayCone.center;field_simp
  have dotValue : dot z (boundaryPoint x)=length z*Real.cos (2*Real.pi*(x-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z)):=by
    calc
      _=dot (polarPoint (length z) (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase z)) (polarPoint 1 (2*Real.pi*x)) :=
        congrArg₂ dot (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep z pos) unit
      _=length z*Real.cos (2*Real.pi*(x-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z)):=by rw [dot_polarPoint,mul_sub,phase,mul_one]
  rw [sqDist_eq,←length_sq,boundaryPoint_sqNorm,dotValue]
  ring

theorem ray (j k a : Nat) (accepted : band j k a=true) (z : Point)
    (interval : (radius j:ℝ)≤length z ∧ length z≤(radius (j+1):ℝ)) (x : ℝ)
    (rod : sqDist z (boundaryPoint x)≤((k:ℝ)*upperRadius)^2) :
    ∃ n : ℤ,|x-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z-(n:ℝ)|≤(angle a:ℝ) := by
  obtain ⟨nonempty,half,lo⟩:=of_decide_eq_true accepted
  have positive : (0:ℝ)<radius j:=by
    unfold radius
    exact_mod_cast (show (0:ℚ)<(j:ℚ)/256 by positivity)
  have apos : (0:ℚ)≤angle a:=by unfold angle;positivity
  have atop : angle a≤(1/2:ℚ):=by
    unfold angle
    have hn : (a:ℚ)≤500:=by exact_mod_cast half
    linarith
  have cosBound:=Exact.Interval.RationalTrig.cosTurn_enclosed (angle a) ⟨apos,atop.trans (by norm_num)⟩
  have cosine : Real.cos (2*Real.pi*(angle a:ℝ))≤(maxCos a:ℝ):=by
    simpa only [maxCos,Rat.cast_min,Rat.cast_one] using le_min (Real.cos_le_one _) cosBound.2
  let d:=x-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z
  let n : ℤ:=⌊d+1/2⌋
  have left:=(Int.floor_le (d+1/2))
  have right:=(Int.lt_floor_add_one (d+1/2))
  change (n:ℝ)≤d+1/2 at left
  change d+1/2<(n:ℝ)+1 at right
  have absBound : |d-(n:ℝ)|≤1/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  have periodic : Real.cos (2*Real.pi*(d-n))=Real.cos (2*Real.pi*d):=by
    rw [show 2*Real.pi*(d-n)=2*Real.pi*d+((-n:ℤ):ℝ)*(2*Real.pi) by push_cast;ring,
      Real.cos_add_int_mul_two_pi]
  refine ⟨n,?_⟩
  change |d-(n:ℝ)|≤_
  by_contra! large
  have angleR : (0:ℝ)≤angle a:=by exact_mod_cast apos
  have cosine' := Exact.Interval.UnitTurnCosine.antitone_half angleR large.le absBound
  rw [show 2*Real.pi*|d-(n:ℝ)|=|2*Real.pi*(d-(n:ℝ))| by rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)],
    Real.cos_abs,periodic] at cosine'
  have bound := quadratic (C:=(maxCos a:ℝ)) interval
  have strict : ((k:ℝ)*upperRadius)^2 <
      1+(max (radius j:ℝ) (min (radius (j+1):ℝ) (maxCos a:ℝ)))^2-
        2*(max (radius j:ℝ) (min (radius (j+1):ℝ) (maxCos a:ℝ)))*(maxCos a:ℝ) := by
    rw [show upperRadius=((218039432/1000000000:ℚ):ℝ) by norm_num [upperRadius,upperRadiusQ]]
    exact_mod_cast lo
  rw [polar z x (positive.trans_le interval.1)] at rod
  have sub:=mul_le_mul_of_nonneg_left (cosine'.trans cosine) (mul_nonneg (by norm_num : (0:ℝ)≤2) (length_nonneg z))
  change 2*length z*Real.cos (2*Real.pi*(x-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z))≤_ at sub
  linarith only [rod,sub,strict,bound]

/-- Center-relative lifts from the same radial bin agree with the layer's
unwrapped anchor as soon as the ordered walk stays within half a turn. -/
theorem common_lift {z x y a b : ℝ} {m n : ℤ} (left : |x-z-(m:ℝ)|≤a) (right : |y-z-(n:ℝ)|≤b)
    (short : a+b<1/2) (walk : |y-x|<1/2) : m=n := by
  obtain ⟨lo,hi⟩:=abs_le.mp left
  obtain ⟨lo',hi'⟩:=abs_le.mp right
  obtain ⟨w,v⟩:=abs_lt.mp walk
  have neg : (-1:ℝ)<(n:ℝ)-m:=by linarith
  have pos : (n:ℝ)-m<1:=by linarith
  have A : (-1:ℤ)<n-m:=by exact_mod_cast neg
  have B : n-m<1:=by exact_mod_cast pos
  omega

end
end DiskCovering.N30.Lower.B18.Planar.Radial.B18Actual.RadialBand
