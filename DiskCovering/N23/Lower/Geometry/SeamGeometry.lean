module

public import DiskCovering.N23.Lower.Geometry.SeamSupport
public import DiskCovering.N23.Lower.Geometry.AnchorArea
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint

@[expose] public section

/-! The seam coordinate is a function of the original center's norm.
Its footprint and all adjacent-edge occurrences therefore refer to the
same center. Common unit witnesses give the physical footprint inequality
and the uniform lens bound used in the gap-variation argument. -/
namespace DiskCovering.N23.Lower.Geometry.SeamGeometry
open Root (U U_lt_half U_pos boundarySineHi boundarySineLo boundary_sine_check gapCap gapCap_pos upperRadiusQ)
open DiskCovering.Geometry.Basic (dot dot_self length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vsmul)

open Set DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators
noncomputable section

def radius (x : ℝ) : ℝ := Real.sqrt (DiskCovering.N23.Lower.Geometry.SeamSupport.denominator x)
def parameter (d : ℝ) : ℝ := Real.arccos ((1+U^2-d^2)/(2*U))
def point (x : ℝ) : Point := (1-U*Real.cos x,U*Real.sin x)
def footprint (d : ℝ) : ℝ := Real.arccos ((d^2+1-U^2)/(2*d))

theorem radius_pos (x : ℝ) : 0<radius x := Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.SeamSupport.denominator_pos x)

theorem radius_sq (x : ℝ) : radius x^2=DiskCovering.N23.Lower.Geometry.SeamSupport.denominator x :=
  Real.sq_sqrt (DiskCovering.N23.Lower.Geometry.SeamSupport.denominator_pos x).le

theorem point_length (x : ℝ) : length (point x)=radius x := by
  unfold length point sqNorm radius
  rw [DiskCovering.N23.Lower.Geometry.SeamSupport.denominator_identity]

theorem radius_mem {x : ℝ} (hx : x∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) : radius x∈Icc (1-U) 1 := by
  have hs := radius_sq x
  have hb := DiskCovering.N23.Lower.Geometry.SeamSupport.denominator_le_one hx
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one x) U_pos.le
  have hu : 0<1-U := by linarith [U_lt_half]
  constructor
  · unfold DiskCovering.N23.Lower.Geometry.SeamSupport.denominator at hs
    nlinarith [(radius_pos x).le]
  · nlinarith [(radius_pos x).le]

theorem parameter_mem {d : ℝ} (hd : d∈Icc (1-U) 1) : parameter d∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain := by
  have hd0 : 0≤d := by linarith [hd.1,U_lt_half]
  have hcos : U/2≤(1+U^2-d^2)/(2*U) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) U_pos)).mpr
    nlinarith [hd.2]
  exact ⟨Real.arccos_nonneg _,Real.arccos_le_arccos hcos⟩

theorem parameter_cos_bounds {d : ℝ} (hd : d∈Icc (1-U) 1) :
    -1≤(1+U^2-d^2)/(2*U) ∧ (1+U^2-d^2)/(2*U)≤1 := by
  have hd0 : 0≤d := by linarith [hd.1,U_lt_half]
  have hsq : (1-U)^2≤d^2 := by nlinarith [hd.1,U_lt_half]
  constructor
  · apply (le_div_iff₀ (mul_pos (by norm_num) U_pos)).mpr
    nlinarith [hd.2,U_pos]
  · apply (div_le_iff₀ (mul_pos (by norm_num) U_pos)).mpr
    nlinarith

theorem radius_parameter {d : ℝ} (hd : d∈Icc (1-U) 1) : radius (parameter d)=d := by
  have hc := parameter_cos_bounds hd
  have he : DiskCovering.N23.Lower.Geometry.SeamSupport.denominator (parameter d)=d^2 := by
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.denominator parameter
    rw [Real.cos_arccos hc.1 hc.2]
    field_simp [U_pos.ne']
    ring
  rw [radius,he,Real.sqrt_sq (by linarith [hd.1,U_lt_half] : 0≤d)]

theorem phase_nonneg {x : ℝ} (hx : x∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) : 0≤DiskCovering.N23.Lower.Geometry.SeamSupport.angle x := by
  apply Real.arctan_nonneg.mpr
  exact div_nonneg
    (mul_nonneg U_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1
      ((DiskCovering.N23.Lower.Geometry.SeamSupport.domain_half hx).2.trans (by linarith [Real.pi_pos]))))
    (DiskCovering.N23.Lower.Geometry.SeamSupport.angle_den_pos x).le

theorem phase_lt_quarter (x : ℝ) : DiskCovering.N23.Lower.Geometry.SeamSupport.angle x<Real.pi/4 := by
  have harg : U*Real.sin x/(1-U*Real.cos x)<1 := by
    apply (div_lt_one (DiskCovering.N23.Lower.Geometry.SeamSupport.angle_den_pos x)).mpr
    have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one x) U_pos.le
    have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one x) U_pos.le
    linarith [U_lt_half]
  have hh := Real.arctan_strictMono harg
  simpa only [Real.arctan_one,DiskCovering.N23.Lower.Geometry.SeamSupport.angle] using hh

theorem phase_coordinates (x : ℝ) :
    radius x*Real.cos (DiskCovering.N23.Lower.Geometry.SeamSupport.angle x)=1-U*Real.cos x ∧
    radius x*Real.sin (DiskCovering.N23.Lower.Geometry.SeamSupport.angle x)=U*Real.sin x := by
  have hp : 0<(point x).1 := DiskCovering.N23.Lower.Geometry.SeamSupport.angle_den_pos x
  have he := DiskCovering.Geometry.Basic.SignedAngle.axisPhase_rep hp
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  rw [point_length] at hx hy
  exact ⟨hx.symm,hy.symm⟩

theorem phase_eq_footprint {x : ℝ} (hx : x∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) :
    DiskCovering.N23.Lower.Geometry.SeamSupport.angle x=footprint (radius x) := by
  have hr := radius_pos x
  have hs := radius_sq x
  have hc := (phase_coordinates x).1
  have hid : (radius x^2+1-U^2)/(2*radius x)=Real.cos (DiskCovering.N23.Lower.Geometry.SeamSupport.angle x) := by
    apply (div_eq_iff (by positivity : 2*radius x≠0)).mpr
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.denominator at hs
    nlinarith
  unfold footprint
  rw [hid,Real.arccos_cos (phase_nonneg hx) (by linarith [phase_lt_quarter x,Real.pi_pos])]

theorem actual_footprint (p : Point) (hd : length p∈Icc (1-U) 1) :
    DiskCovering.N23.Lower.Geometry.SeamSupport.angle (parameter (length p))=Energy.SupportCapacity.UnitCircleFootprint.halfAngle U p := by
  rw [phase_eq_footprint (parameter_mem hd),radius_parameter hd]
  rfl

theorem arcsin_U_le_cap : Real.arcsin U≤Real.pi*(gapCap : ℝ) := by
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound (gapCap/2) boundarySineLo boundarySineHi
    boundary_sine_check
  have he : 2*Real.pi*((gapCap/2 : ℚ) : ℝ)=Real.pi*(gapCap : ℝ) := by
    push_cast
    ring
  rw [he] at hs
  have hU : U≤Real.sin (Real.pi*(gapCap : ℝ)) := by
    have hb : U≤(boundarySineLo : ℝ) := by norm_num [U,upperRadiusQ,boundarySineLo]
    exact hb.trans hs.1
  have hh := Real.arcsin_le_arcsin hU
  have hg : (gapCap : ℝ) ≤ 1 / 2 := by norm_num [gapCap]
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos,gapCap_pos])
    (by nlinarith [Real.pi_pos])] at hh
  exact hh

theorem phase_cap {x : ℝ} (hx : x∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) :
    DiskCovering.N23.Lower.Geometry.SeamSupport.angle x≤Real.pi*(gapCap : ℝ) := by
  have hd := radius_mem hx
  have hne : |length (point x)-1|≤U := by
    rw [point_length]
    exact abs_le.mpr ⟨by linarith [hd.1],by linarith [hd.2,U_pos]⟩
  have hp := Energy.SupportCapacity.UnitCircleFootprint.physical U_pos.le (by linarith [U_lt_half])
    (by rw [point_length];exact radius_pos x) hne
  have hh : Energy.SupportCapacity.UnitCircleFootprint.halfAngle U (point x)≤Real.arcsin U := by
    exact (div_le_div_iff_of_pos_right Real.pi_pos).mp hp.2
  have he : Energy.SupportCapacity.UnitCircleFootprint.halfAngle U (point x)=footprint (radius x) := by
    unfold Energy.SupportCapacity.UnitCircleFootprint.halfAngle Energy.SupportCapacity.UnitCircleFootprint.cosine footprint
    rw [point_length]
  rw [he,←phase_eq_footprint hx] at hh
  exact hh.trans arcsin_U_le_cap

theorem radial_mem_of_unit_witness {p q : Point}
    (hp : sqNorm p≤1) (hq : sqNorm q=1) (hcover : sqDist q p≤U^2) :
    length p∈Icc (1-U) 1 := by
  have hd := length_nonneg p
  have hs := length_sq p
  have hqL : length q=1 := by simp [length,hq]
  have hdot := gram q p
  rw [hqL,one_mul] at hdot
  have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (angle q p)) hd
  have hdist : sqDist q p=1+(length p)^2-2*dot q p := by
    rw [sqDist_eq,hq,←length_sq p]
  rw [hdist,hdot] at hcover
  constructor <;> nlinarith [U_pos,U_lt_half]

/-- The principal angle between two genuine centers sharing a unit witness
is bounded by their own footprint angles. No polar order is assumed here. -/
theorem physical_angle_le {p q w : Point}
    (hp : sqNorm p≤1) (hq : sqNorm q≤1) (hw : sqNorm w=1)
    (hpw : sqDist w p≤U^2) (hqw : sqDist w q≤U^2) :
    angle p q≤DiskCovering.N23.Lower.Geometry.SeamSupport.angle (parameter (length p))+
      DiskCovering.N23.Lower.Geometry.SeamSupport.angle (parameter (length q)) := by
  have hpd := radial_mem_of_unit_witness hp hw hpw
  have hqd := radial_mem_of_unit_witness hq hw hqw
  have hp0 : 0<length p := by linarith [hpd.1,U_lt_half]
  have hq0 : 0<length q := by linarith [hqd.1,U_lt_half]
  have hpa : |length p-1|≤U := abs_le.mpr ⟨by linarith [hpd.1],by linarith [hpd.2,U_pos]⟩
  have hqa : |length q-1|≤U := abs_le.mpr ⟨by linarith [hqd.1],by linarith [hqd.2,U_pos]⟩
  have hpc := Energy.SupportCapacity.UnitCircleFootprint.covered_angle U_pos.le (by linarith [U_lt_half]) hp0 hpa hw hpw
  have hqc := Energy.SupportCapacity.UnitCircleFootprint.covered_angle U_pos.le (by linarith [U_lt_half]) hq0 hqa hw hqw
  have hpH := DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos U_pos.le (by linarith [U_lt_half]) hw hpw
  have hqH := DiskCovering.Geometry.Radial.BoundaryCenterWinding.unit_near_dot_pos U_pos.le (by linarith [U_lt_half]) hw hqw
  have hwH : 0<dot w w := by simpa only [dot_self,hw] using (zero_lt_one : (0 : ℝ)<1)
  have hadd := DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane hpH hwH hqH
  have habs := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.value p w) (DiskCovering.Geometry.Basic.SignedAngle.value w q)
  rw [hadd,DiskCovering.Geometry.Basic.SignedAngle.abs_value,DiskCovering.Geometry.Basic.SignedAngle.abs_value,DiskCovering.Geometry.Basic.SignedAngle.abs_value,
    angle_symm w q] at habs
  rw [actual_footprint p hpd,actual_footprint q hqd]
  linarith

/-- Exact enclosing circle for the intersection of the unit disk and a
radius-U disk centered at a unit point. -/
theorem lens_enclosure {z w : Point} (hz : sqNorm z≤1) (hw : sqNorm w=1)
    (hzw : sqDist z w≤U^2) :
    sqDist z (vsmul (1-U^2/2) w)≤U^2-U^4/4 := by
  let c : ℝ := 1-U^2/2
  have hc : 0≤c ∧ c≤1 := by dsimp [c];constructor <;> nlinarith [U_pos,U_lt_half]
  have hid : sqDist z (vsmul c w)=c*sqDist z w+(1-c)*sqNorm z-c*(1-c)*sqNorm w := by
    unfold sqDist vsmul sqNorm
    ring
  rw [hid,hw]
  have h1 := mul_le_mul_of_nonneg_left hzw hc.1
  have h2 := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hc.2)
  dsimp [c] at *
  nlinarith

theorem lens_pair {p q w : Point}
    (hp : sqNorm p≤1) (hq : sqNorm q≤1) (hw : sqNorm w=1)
    (hpw : sqDist p w≤U^2) (hqw : sqDist q w≤U^2) :
    sqDist p q≤4*U^2-U^4 := by
  let c := vsmul (1-U^2/2) w
  have hp' := lens_enclosure hp hw hpw
  have hq' := lens_enclosure hq hw hqw
  have hid : sqDist p q+sqNorm (DiskCovering.Geometry.Basic.vsub (DiskCovering.Geometry.Basic.vadd p q) (vsmul 2 c))=
      2*sqDist p c+2*sqDist q c := by
    unfold sqDist sqNorm DiskCovering.Geometry.Basic.vsub DiskCovering.Geometry.Basic.vadd vsmul
    ring
  nlinarith [sqNorm_nonneg (DiskCovering.Geometry.Basic.vsub (DiskCovering.Geometry.Basic.vadd p q) (vsmul 2 c))]

def minGap : ℝ := 2*Real.pi*(1-12*(gapCap : ℝ))
def sinGapLower : ℝ := 21823434/10^8

theorem minGap_pos : 0<minGap := by
  unfold minGap
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num [gapCap])

theorem sinGapLower_pos : 0<sinGapLower := by norm_num [sinGapLower]

theorem gap_sin_lower {d : ℝ} (hlo : minGap≤d) (hhi : d≤Real.pi/2) :
    sinGapLower≤Real.sin d := by
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound (1-12*gapCap)
    (21823434/10^8) (21823435/10^8) DiskCovering.N23.Lower.Geometry.AnchorArea.remainder_sine_checked
  have he : 2*Real.pi*((1-12*gapCap : ℚ) : ℝ)=minGap := by
    unfold minGap
    push_cast
    ring
  have hcast : (((21823434/10^8 : ℚ) : ℝ)) = sinGapLower := by
    unfold sinGapLower
    push_cast
    rfl
  rw [he, hcast] at hs
  exact hs.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [minGap_pos,Real.pi_pos]) hhi hlo)

/-- Thirteen true signed gaps with one turn total cannot contain a zero or
negative gap under this cap. This is a scalar consequence of the winding
identity, rather than an assumed convexity of the owner polygon. -/
theorem thirteen_gap_lower (g : Fin 13→ℝ)
    (hcap : ∀ i,g i≤2*Real.pi*(gapCap : ℝ)) (hsum : ∑ i,g i=2*Real.pi) (i : Fin 13) :
    minGap≤g i := by
  classical
  have hrest := Finset.sum_le_sum (s:=Finset.univ.erase i)
    (fun j (_ : j∈Finset.univ.erase i)=>hcap j)
  have hcard : (Finset.univ.erase i).card=12 := by simp
  have he := Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
  rw [Finset.sum_const,hcard] at hrest
  norm_num at hrest
  rw [hsum] at he
  unfold minGap
  linarith

end
end DiskCovering.N23.Lower.Geometry.SeamGeometry
