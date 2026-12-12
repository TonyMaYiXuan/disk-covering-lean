module

public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! A short cap can be charged to ONE endpoint. Its two extreme original
anchors are at distances U and 3U from that same endpoint, respectively.
The 3U term is kept as a function of the endpoint's actual footprint.
No second endpoint is independently maximized. The resulting scalar
function has a complete-domain tangent theorem; no stationary point,
numerical concavity sample, or new geometric premise is used. -/
namespace DiskCovering.N23.Lower.Geometry.OneCapEnvelope
open Root (U U_lt_quarter U_pos upperRadiusQ)

open Energy.SupportCapacity
noncomputable section

def radiusDomain : Set ℝ := Set.Icc (1-U) 1
def distance (a : ℝ) : ℝ := U*radialT U a
def argument (d : ℝ) : ℝ := (d^2+1-9*U^2)/(2*d)
def argumentFirst (d : ℝ) : ℝ := (1-(1-9*U^2)/d^2)/2
def argumentSecond (d : ℝ) : ℝ := (1-9*U^2)/d^3
def profileRoot (d : ℝ) : ℝ := Real.sqrt (1-(argument d)^2)
def profile (d : ℝ) : ℝ := Real.arccos (argument d)/(2*Real.pi)
def profileFirst (d : ℝ) : ℝ := -argumentFirst d/(2*Real.pi*profileRoot d)
def profileSecond (d : ℝ) : ℝ :=
  -argumentSecond d/(2*Real.pi*profileRoot d)-
    argument d*(argumentFirst d)^2/(2*Real.pi*(profileRoot d)^3)

def allowance (a : ℝ) : ℝ := a/2+profile (distance a)
def value (a : ℝ) : ℝ := pricedEnvelope .E U (1/8) a+allowance a
def first (a : ℝ) : ℝ :=
  envelopeFirst .E U (1/8) a+1/2+profileFirst (distance a)*(U*radialFirst U a)

theorem distance_eq (a : ℝ) : distance a=outerRadius U a := by
  unfold distance radialT
  field_simp [U_pos.ne']

theorem distance_mem {a : ℝ} (ha : a∈physicalDomain U) : distance a∈radiusDomain := by
  have hlow:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).1
  have hmul:=mul_le_mul_of_nonneg_left hlow U_pos.le
  have hlo : 1-U≤distance a := by
    have he : U*(1/U-1)=1-U := by field_simp [U_pos.ne']
    simpa only [he,distance] using hmul
  have hhi : distance a≤1 := by
    rw [distance_eq,outerRadius]
    have hq:=Real.sqrt_nonneg (U^2-Real.sin (Real.pi*a)^2)
    have hc:=Real.cos_le_one (Real.pi*a)
    change Real.cos (Real.pi*a)-Real.sqrt (U^2-Real.sin (Real.pi*a)^2)≤1
    linarith
  exact ⟨hlo,hhi⟩

theorem radius_pos {d : ℝ} (hd : d∈radiusDomain) : 0<d := by
  have hU : U<1 := by linarith [U_lt_quarter]
  linarith only [hd.1,hU]

theorem argument_bounds {d : ℝ} (hd : d∈radiusDomain) :
    0<argument d ∧ argument d<1 := by
  have hd0:=radius_pos hd
  have hU0:=U_pos
  have hU1:=U_lt_quarter
  have hconst : 0<1-9*U^2 := by norm_num [U,upperRadiusQ]
  have hd1 : d≤1:=hd.2
  have hdlo : 1-U≤d:=hd.1
  have hsq : (d-1)^2≤U^2 := by
    have hh:=mul_nonneg (show 0≤U-(1-d) by linarith) (show 0≤U+(1-d) by linarith)
    nlinarith only [hh]
  constructor
  · unfold argument
    exact div_pos (by nlinarith [sq_nonneg d]) (by positivity)
  · unfold argument
    apply (div_lt_one (show 0<2*d by positivity)).2
    nlinarith [sq_pos_of_pos hU0]

theorem argumentFirst_nonneg {d : ℝ} (hd : d∈radiusDomain) : 0≤argumentFirst d := by
  have hd0:=radius_pos hd
  have hsq : (1-U)^2≤d^2 := by nlinarith [hd.1,U_lt_quarter]
  have hnum : 0≤d^2-(1-9*U^2) := by
    have hU : (1/5 : ℝ)<U := by norm_num [U,upperRadiusQ]
    have hh:=mul_pos U_pos (show 0<5*U-1 by linarith)
    nlinarith only [hsq,hh]
  have he : argumentFirst d=(d^2-(1-9*U^2))/(2*d^2) := by
    unfold argumentFirst
    field_simp [hd0.ne']
  rw [he]
  exact div_nonneg hnum (by positivity)

theorem root_pos {d : ℝ} (hd : d∈radiusDomain) : 0<profileRoot d := by
  obtain ⟨h0,h1⟩:=argument_bounds hd
  unfold profileRoot
  apply Real.sqrt_pos.mpr
  nlinarith

theorem root_sq {d : ℝ} (hd : d∈radiusDomain) :
    (profileRoot d)^2=1-(argument d)^2 := by
  obtain ⟨h0,h1⟩:=argument_bounds hd
  exact Real.sq_sqrt (by nlinarith)

theorem hasDerivAt_argument {d : ℝ} (hd : d≠0) :
    HasDerivAt argument (argumentFirst d) d := by
  have hn:=(((hasDerivAt_id d).pow 2).add_const 1).sub_const (9*U^2)
  have hh:=hn.div ((hasDerivAt_id d).const_mul (2 : ℝ)) (by simpa using hd)
  convert hh using 1 <;> first | rfl | (unfold argumentFirst; simp only [Pi.pow_apply, id_eq]; field_simp [hd]; ring)

theorem hasDerivAt_argumentFirst {d : ℝ} (hd : d≠0) :
    HasDerivAt argumentFirst (argumentSecond d) d := by
  have hdiv:=(hasDerivAt_const d (1-9*U^2)).div ((hasDerivAt_id d).pow 2)
    (pow_ne_zero 2 hd)
  have hh:=(hdiv.const_sub 1).div_const 2
  convert hh using 1 <;> first | rfl | (unfold argumentSecond; simp only [Pi.pow_apply, id_eq]; field_simp [hd]; ring)

theorem hasDerivAt_profile {d : ℝ} (hd : d∈radiusDomain) :
    HasDerivAt profile (profileFirst d) d := by
  obtain ⟨h0,h1⟩:=argument_bounds hd
  have hh:=((Real.hasDerivAt_arccos (by linarith : argument d≠-1) h1.ne).comp d
    (hasDerivAt_argument (radius_pos hd).ne')).div_const (2*Real.pi)
  convert hh using 1 <;> first | rfl | (unfold profileFirst profileRoot;ring)

theorem hasDerivAt_root {d : ℝ} (hd : d∈radiusDomain) :
    HasDerivAt profileRoot (-argument d*argumentFirst d/profileRoot d) d := by
  obtain ⟨h0,h1⟩:=argument_bounds hd
  have hrad : 0<1-(argument d)^2:=by nlinarith
  have hh:=(((hasDerivAt_argument (radius_pos hd).ne').pow 2).const_sub 1).sqrt hrad.ne'
  convert hh using 1 <;> first | rfl | (simp only [profileRoot, Pi.pow_apply]; ring)

theorem hasDerivAt_profileFirst {d : ℝ} (hd : d∈radiusDomain) :
    HasDerivAt profileFirst (profileSecond d) d := by
  have hz:=(root_pos hd).ne'
  have hh:=((hasDerivAt_argumentFirst (radius_pos hd).ne').neg).div
    ((hasDerivAt_root hd).const_mul (2*Real.pi)) (mul_ne_zero (by positivity) hz)
  convert hh using 1 <;> first | rfl |
    (unfold profileSecond; simp only [Pi.neg_apply]; field_simp [hz,Real.pi_ne_zero])

theorem profileFirst_nonpos {d : ℝ} (hd : d∈radiusDomain) : profileFirst d≤0 := by
  unfold profileFirst
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (argumentFirst_nonneg hd))
    (mul_nonneg (by positivity) (root_pos hd).le)

theorem profileSecond_nonpos {d : ℝ} (hd : d∈radiusDomain) : profileSecond d≤0 := by
  have hsec : 0≤argumentSecond d := by
    unfold argumentSecond
    exact div_nonneg (by norm_num [U, upperRadiusQ]) (pow_nonneg (radius_pos hd).le _)
  have harg:=(argument_bounds hd).1.le
  have hroot:=(root_pos hd).le
  unfold profileSecond
  have h₁ : 0≤argumentSecond d/(2*Real.pi*profileRoot d):=by positivity
  have h₂ : 0≤argument d*(argumentFirst d)^2/(2*Real.pi*(profileRoot d)^3):=by positivity
  rw [neg_div]
  exact sub_nonpos.mpr ((neg_nonpos.mpr h₁).trans h₂)

theorem continuousOn_profile : ContinuousOn profile radiusDomain := by
  have hq : ContinuousOn argument radiusDomain := by
    apply ContinuousOn.div
      (((continuous_id.pow 2).add continuous_const).sub continuous_const).continuousOn
      (continuous_const.mul continuous_id).continuousOn
    intro d hd
    exact mul_ne_zero (by norm_num : (2 : ℝ)≠0) (radius_pos hd).ne'
  exact (Real.continuous_arccos.comp_continuousOn hq).div_const (2*Real.pi)

theorem concaveOn_profile : ConcaveOn ℝ radiusDomain profile := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) continuousOn_profile
    (fun d hd=>(hasDerivAt_profile (by
      have hi : d∈Set.Ioo (1-U) 1 := by simpa only [radiusDomain,interior_Icc] using hd
      exact ⟨hi.1.le,hi.2.le⟩)).hasDerivWithinAt)
    (fun d hd=>(hasDerivAt_profileFirst (by
      have hi : d∈Set.Ioo (1-U) 1 := by simpa only [radiusDomain,interior_Icc] using hd
      exact ⟨hi.1.le,hi.2.le⟩)).hasDerivWithinAt)
  intro d hd
  have hi : d∈Set.Ioo (1-U) 1 := by simpa only [radiusDomain,interior_Icc] using hd
  exact profileSecond_nonpos ⟨hi.1.le,hi.2.le⟩

theorem profile_le_tangent {d₀ d : ℝ} (h₀ : d₀∈radiusDomain) (hd : d∈radiusDomain) :
    profile d≤profile d₀+profileFirst d₀*(d-d₀) :=
  Energy.Analytic.ConcaveSupportCertificate.le_tangent concaveOn_profile h₀ hd (hasDerivAt_profile h₀)

theorem profile_antitone {d e : ℝ} (hd : d∈radiusDomain) (he : e∈radiusDomain)
    (hde : d≤e) : profile e≤profile d := by
  have ht:=profile_le_tangent hd he
  have hm:=mul_nonpos_of_nonpos_of_nonneg (profileFirst_nonpos hd) (sub_nonneg.mpr hde)
  linarith only [ht,hm]

theorem distance_hasDerivAt {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    HasDerivAt distance (U*radialFirst U a) a :=
  (Energy.SupportCapacity.hasDerivAt_radialT U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).const_mul U

theorem distance_le_tangent {a₀ a : ℝ}
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    distance a₀+U*radialFirst U a₀*(a-a₀)≤distance a := by
  have hcont : ContinuousOn (fun x=>-distance x) (physicalDomain U) :=
    ((continuous_const.mul (Energy.SupportCapacity.continuous_radialT U)).neg).continuousOn
  have hderiv (x : ℝ) (hx : x∈Set.Ico 0 (maxArc U)) :
      HasDerivAt (fun y=>-distance y) (-(U*radialFirst U x)) x := (distance_hasDerivAt hx).neg
  have hsecond (x : ℝ) (hx : x∈Set.Ico 0 (maxArc U)) :
      HasDerivAt (fun y=>-(U*radialFirst U y)) (-(U*radialSecond U x)) x :=
    ((Energy.SupportCapacity.hasDerivAt_radialFirst U_pos.ne' (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos hx)).const_mul U).neg
  have hconc : ConcaveOn ℝ (physicalDomain U) (fun x=>-distance x) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hcont
      (fun x hx=>(hderiv x (by
        have hi : x∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using hx
        exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
      (fun x hx=>(hsecond x (by
        have hi : x∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using hx
        exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    intro x hx
    have hi : x∈Set.Ioo 0 (maxArc U):=by simpa only [physicalDomain,interior_Icc] using hx
    have hc:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_trig ⟨hi.1.le,hi.2.le⟩).2.2
    have hT:=(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ⟨hi.1.le,hi.2.le⟩).2.2.1
    have hq : 0<radialRoot U x:=Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ⟨hi.1.le,hi.2⟩)
    have hs : 0≤radialSecond U x := by unfold radialSecond;positivity
    exact neg_nonpos.mpr (mul_nonneg U_pos.le hs)
  have ht:=Energy.Analytic.ConcaveSupportCertificate.le_tangent hconc ⟨ha₀.1,ha₀.2.le⟩ ha
    (hderiv a₀ ha₀)
  linarith only [ht]

theorem value_le_tangent {a₀ a : ℝ}
    (ha₀ : a₀∈Set.Ico 0 (maxArc U)) (ha : a∈physicalDomain U) :
    value a≤value a₀+first a₀*(a-a₀) := by
  have hE:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_le_tangent .E
    (show (1/8 : ℝ)∈Set.Icc (0 : ℝ) (3/10) by norm_num) ha₀ ha
  have h₀:=distance_mem ⟨ha₀.1,ha₀.2.le⟩
  have hP:=profile_le_tangent h₀ (distance_mem ha)
  have hR:=distance_le_tangent ha₀ ha
  have hmul:=mul_le_mul_of_nonpos_left
    (show U*radialFirst U a₀*(a-a₀)≤distance a-distance a₀ by linarith only [hR])
    (profileFirst_nonpos h₀)
  unfold value first allowance
  nlinarith only [hE,hP,hmul]

theorem maximum {a u : ℝ} (ha : a∈physicalDomain U)
    (hu : u∈Set.Icc (0 : ℝ) (1/2)) : E U a u-(1/8 : ℝ)*u+allowance a≤value a := by
  exact add_le_add_left (DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (by norm_num : (1/8 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hu) _

/-- The factor pi in the radial derivative cancels the profile's 2*pi.
This identity is what the rational point checker consumes. -/
theorem first_eq {a : ℝ} (ha : a∈Set.Ico 0 (maxArc U)) :
    first a=envelopeFirst .E U (1/8) a+1/2-
      (Real.sin (Real.pi*a)*radialT U a*((distance a)^2+9*U^2-1)*U)/
      (4*radialRoot U a*(distance a)^2*profileRoot (distance a)) := by
  have hd:=(radius_pos (distance_mem ⟨ha.1,ha.2.le⟩)).ne'
  have hz:=(root_pos (distance_mem ⟨ha.1,ha.2.le⟩)).ne'
  have hq : radialRoot U a≠0:=(Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)).ne'
  unfold first profileFirst argumentFirst radialFirst
  field_simp [hd,hz,hq,Real.pi_ne_zero]
  ring

end
end DiskCovering.N23.Lower.Geometry.OneCapEnvelope
