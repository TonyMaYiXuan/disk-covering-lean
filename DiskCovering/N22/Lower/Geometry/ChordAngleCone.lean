module

public import DiskCovering.N22.Lower.Geometry.CircleChordBudget
public import DiskCovering.Geometry.Wheel.RelativeLiftAngle
public import DiskCovering.Geometry.Rod.AngularSegment

@[expose] public section

/-!
Directional angle bounds for an actual fixed chord in a common disk.
The midpoint identity retains the length of the same physical chord. The
final interface uses only sine/cosine inequalities at rational angles,
allowing finite exact certificates without an optimization oracle.
-/

namespace DiskCovering.N22.Lower.Geometry.ChordAngleCone
open DiskCovering.Geometry.Basic (blend dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg vsmul vsub)

open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section

def midpoint (p q : Point) : Point := blend (1/2) p q
def halfChord (p q : Point) : ℝ := length (vsub p q)/2
def turn (p q : Point) : ℝ := Real.arcsin (halfChord p q)/Real.pi

theorem midpoint_disk_identity (p q w : Point) :
    sqDist (midpoint p q) w+(halfChord p q)^2=(sqDist p w+sqDist q w)/2 := by
  dsimp [halfChord]
  rw [div_pow,length_sq]
  dsimp [sqNorm,vsub,sqDist,midpoint,blend]
  ring

theorem midpoint_dot_identity (p q : Point) :
    dot p q=(length (midpoint p q))^2-(halfChord p q)^2 := by
  dsimp [halfChord]
  rw [div_pow,length_sq,length_sq]
  dsimp [sqNorm,vsub,dot,midpoint,blend]
  ring

theorem midpoint_energy_identity (p q : Point) :
    (length p)^2+(length q)^2=2*((length (midpoint p q))^2+(halfChord p q)^2) := by
  dsimp [halfChord]
  rw [div_pow,length_sq,length_sq,length_sq,length_sq]
  dsimp [sqNorm,vsub,midpoint,blend]
  ring

theorem midpoint_product_bound (p q : Point) :
    length p*length q≤(length (midpoint p q))^2+(halfChord p q)^2 := by
  nlinarith [midpoint_energy_identity p q,sq_nonneg (length p-length q)]

theorem halfChord_mem {p q w : Point}
    (hp : sqDist p w≤1) (hq : sqDist q w≤1) : halfChord p q∈Set.Icc (0:ℝ) 1 := by
  have hs : 0≤halfChord p q := div_nonneg (length_nonneg _) (by norm_num)
  have hmid : 0≤sqDist (midpoint p q) w := sqNorm_nonneg (vsub (midpoint p q) w)
  have heq := midpoint_disk_identity p q w
  exact ⟨hs,by nlinarith⟩

theorem turn_mem (p q : Point) : turn p q∈Set.Icc (0:ℝ) (1/2) := by
  have hs : 0≤halfChord p q := div_nonneg (length_nonneg _) (by norm_num)
  have ha : 0≤Real.arcsin (halfChord p q) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hs
  refine ⟨div_nonneg ha Real.pi_pos.le,?_⟩
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hhi := (Real.arcsin_mem_Icc (halfChord p q)).2
  linarith

theorem pi_mul_turn (p q : Point) : Real.pi*turn p q=Real.arcsin (halfChord p q) := by
  dsimp [turn]
  field_simp [Real.pi_ne_zero]

theorem sin_turn {p q w : Point} (hp : sqDist p w≤1) (hq : sqDist q w≤1) :
    Real.sin (Real.pi*turn p q)=halfChord p q := by
  rw [pi_mul_turn]
  exact Real.sin_arcsin (by linarith [(halfChord_mem hp hq).1]) (halfChord_mem hp hq).2

theorem cos_turn (p q : Point) :
    Real.cos (Real.pi*turn p q)=Real.sqrt (1-(halfChord p q)^2) := by
  rw [pi_mul_turn,Real.cos_arcsin]

theorem midpoint_length_lower {p q w : Point} {R : ℝ}
    (hp : sqDist p w≤1) (hq : sqDist q w≤1) (hw : R≤length w) :
    R-Real.cos (Real.pi*turn p q)≤length (midpoint p q) := by
  have hs := halfChord_mem hp hq
  have hrad : 0≤1-(halfChord p q)^2 := by
    have hs2 := (sq_le_sq₀ hs.1 (show (0 : ℝ) ≤ 1 by norm_num)).mpr hs.2
    nlinarith only [hs2]
  have hdist : length (vsub (midpoint p q) w)≤Real.sqrt (1-(halfChord p q)^2) := by
    apply length_le_of_sq_le (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hrad]
    change sqDist (midpoint p q) w≤1-(halfChord p q)^2
    nlinarith [midpoint_disk_identity p q w]
  have ht := length_vsub_triangle w (midpoint p q) (0,0)
  rw [length_vsub_swap w (midpoint p q)] at ht
  simp only [vsub,sub_zero] at ht
  change length w≤length (vsub (midpoint p q) w)+length (midpoint p q) at ht
  rw [cos_turn]
  linarith

theorem angle_lt_pi_div_two_of_far_disk {p q w : Point}
    (hp : sqDist p w≤1) (hq : sqDist q w≤1) (hw : 3/2≤length w) :
    angle p q<Real.pi/2 := by
  have hs := halfChord_mem hp hq
  have hc0 : 0≤Real.cos (Real.pi*turn p q) := by
    rw [cos_turn]
    exact Real.sqrt_nonneg _
  have hcircle : (halfChord p q)^2+(Real.cos (Real.pi*turn p q))^2=1 := by
    have hh := Real.sin_sq_add_cos_sq (Real.pi*turn p q)
    rwa [sin_turn hp hq] at hh
  have hsum : halfChord p q+Real.cos (Real.pi*turn p q)<3/2 := by
    nlinarith [sq_nonneg (halfChord p q-Real.cos (Real.pi*turn p q))]
  have hmid := midpoint_length_lower hp hq hw
  have hm : halfChord p q<length (midpoint p q) := by linarith
  have hdot : 0<dot p q := by
    rw [midpoint_dot_identity]
    have hprod := mul_pos (sub_pos.mpr hm)
      (add_pos_of_pos_of_nonneg (hs.1.trans_lt hm) hs.1)
    nlinarith
  have hpp := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk (R := (1:ℝ)) (by norm_num)
    (show 1<length w by linarith) (by simpa using hp)
  have hqp := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk (R := (1:ℝ)) (by norm_num)
    (show 1<length w by linarith) (by simpa using hq)
  unfold angle
  exact Real.arccos_lt_pi_div_two.mpr
    (div_pos hdot (mul_pos (length_pos_of_projection hpp) (length_pos_of_projection hqp)))

/-- The sharp midpoint half-angle bound is proved by a dot-product
comparison. No endpoint phase alignment is assumed. -/
theorem angle_le_twice_of_midpoint_cone {p q : Point} {θ : ℝ}
    (hp : 0<length p) (hq : 0<length q)
    (hθ0 : 0≤θ) (hθ1 : θ≤Real.pi/4)
    (hcone : halfChord p q*Real.cos θ≤length (midpoint p q)*Real.sin θ) :
    angle p q≤2*θ := by
  have hs : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hc : 0≤Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith⟩
  have hc2 : 0≤Real.cos (2*θ) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith⟩
  have hsC : 0≤halfChord p q*Real.cos θ :=
    mul_nonneg (div_nonneg (length_nonneg _) (by norm_num)) hc
  have hmS : 0≤length (midpoint p q)*Real.sin θ := mul_nonneg (length_nonneg _) hs
  have hsqprod := mul_nonneg (sub_nonneg.mpr hcone) (add_nonneg hmS hsC)
  have hid : (length (midpoint p q))^2-(halfChord p q)^2-
      Real.cos (2*θ)*((length (midpoint p q))^2+(halfChord p q)^2)=
      2*((length (midpoint p q)*Real.sin θ)^2-(halfChord p q*Real.cos θ)^2) := by
    rw [Real.cos_two_mul_eq_one_sub]
    have hh := congrArg (fun z : ℝ => (halfChord p q)^2*z) (Real.sin_sq_add_cos_sq θ)
    nlinarith
  have hmid : Real.cos (2*θ)*((length (midpoint p q))^2+(halfChord p q)^2)≤
      dot p q := by
    rw [midpoint_dot_identity]
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left (midpoint_product_bound p q) hc2
  have hcos : Real.cos (2*θ)≤Real.cos (angle p q) := by
    apply (mul_le_mul_iff_right₀ (mul_pos hp hq)).mp
    have hg := gram p q
    nlinarith
  by_contra! hbad
  have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith : 0≤2*θ) (angle_mem_Icc p q).2 hbad
  linarith

theorem angle_le_of_rectangle {p q w : Point} {R ulo uhi cap sHi cHi cCapHi sCapLo : ℝ}
    (hp : sqDist p w≤1) (hq : sqDist q w≤1) (hR : 1<R) (hw : R≤length w)
    (hu0 : 0≤ulo) (hu1 : uhi≤1/2)
    (hulo : ulo≤turn p q) (huhi : turn p q≤uhi)
    (hcap0 : 0≤cap) (hcap1 : cap≤1/4)
    (hs : Real.sin (Real.pi*uhi)≤sHi)
    (hc : Real.cos (Real.pi*ulo)≤cHi)
    (hcC : Real.cos (Real.pi*cap)≤cCapHi)
    (hsC : sCapLo≤Real.sin (Real.pi*cap))
    (_hsC0 : 0≤sCapLo) (hden : 0≤R-cHi)
    (hcheck : sHi*cCapHi≤(R-cHi)*sCapLo) :
    angle p q/(2*Real.pi)≤cap := by
  have hu := turn_mem p q
  have hw1 : 1<length w := hR.trans_le hw
  have hpp := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk (R := (1:ℝ)) (by norm_num) hw1
    (by simpa using hp)
  have hqp := DiskCovering.Geometry.Wheel.RelativeLiftAngle.projection_pos_of_disk (R := (1:ℝ)) (by norm_num) hw1
    (by simpa using hq)
  have hsinmono : Real.sin (Real.pi*turn p q)≤Real.sin (Real.pi*uhi) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos,hu.1]) (by nlinarith [Real.pi_pos,hu1])
    exact mul_le_mul_of_nonneg_left huhi Real.pi_pos.le
  have hsbound : halfChord p q≤sHi := by rw [← sin_turn hp hq]; exact hsinmono.trans hs
  have hcosmono : Real.cos (Real.pi*turn p q)≤Real.cos (Real.pi*ulo) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos,hu.2])
    exact mul_le_mul_of_nonneg_left hulo Real.pi_pos.le
  have hm : R-cHi≤length (midpoint p q) := by
    have hh := midpoint_length_lower hp hq hw
    linarith [hcosmono.trans hc]
  have hcpos : 0≤Real.cos (Real.pi*cap) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have hspos : 0≤Real.sin (Real.pi*cap) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsHi : 0≤sHi := (div_nonneg (length_nonneg _) (by norm_num)).trans hsbound
  have hcone : halfChord p q*Real.cos (Real.pi*cap)≤
      length (midpoint p q)*Real.sin (Real.pi*cap) := by
    calc
      _ ≤ sHi*Real.cos (Real.pi*cap) := mul_le_mul_of_nonneg_right hsbound hcpos
      _ ≤ sHi*cCapHi := mul_le_mul_of_nonneg_left hcC hsHi
      _ ≤ (R-cHi)*sCapLo := hcheck
      _ ≤ (R-cHi)*Real.sin (Real.pi*cap) := mul_le_mul_of_nonneg_left hsC hden
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hspos
  have hangle := angle_le_twice_of_midpoint_cone
    (length_pos_of_projection hpp) (length_pos_of_projection hqp)
    (by positivity : 0≤Real.pi*cap) (by nlinarith [Real.pi_pos]) hcone
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  nlinarith

theorem normalized_turn (R : ℝ) (hR : 0<R) (p q : Point) :
    turn (vsmul (1/R) p) (vsmul (1/R) q)=DiskCovering.N22.Lower.Geometry.CircleChordBudget.chordTurn R p q := by
  have hv : vsub (vsmul (1/R) p) (vsmul (1/R) q)=vsmul (1/R) (vsub p q) := by
    apply Prod.ext <;> dsimp [vsub,vsmul] <;> ring
  dsimp [turn,halfChord,DiskCovering.N22.Lower.Geometry.CircleChordBudget.chordTurn]
  rw [hv,DiskCovering.Geometry.Wheel.RelativeLiftAngle.length_smul (by positivity : 0≤1/R)]
  congr 2
  ring

theorem angle_eq_lift_difference {p q : Point} {a : ℝ}
    (hp : 0<dot (unitPoint a) p) (hq : 0<dot (unitPoint a) q) :
    angle p q=|angleLift p a-angleLift q a| := by
  have hp0 := length_pos_of_projection hp
  have hq0 := length_pos_of_projection hq
  have hpw := angleLift_mem p a
  have hqw := angleLift_mem q a
  have habs : |angleLift q a-angleLift p a|≤Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith [hpw.1,hpw.2,hqw.1,hqw.2]
  have hd : dot p q=length p*length q*Real.cos (angleLift q a-angleLift p a) := by
    conv_lhs => rw [angleLift_represents hp,angleLift_represents hq,dot_polarPoint]
  have hquot : dot p q/(length p*length q)=Real.cos (angleLift q a-angleLift p a) := by
    rw [hd]
    field_simp [hp0.ne',hq0.ne']
  have hc : Real.cos |angleLift q a-angleLift p a|=
      Real.cos (angleLift q a-angleLift p a) := by
    by_cases h : 0≤angleLift q a-angleLift p a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg]
  unfold angle
  rw [hquot,← hc,Real.arccos_cos (abs_nonneg _) habs,abs_sub_comm]

/-- An actual segment in an open half-plane has one cap of its actual
unoriented angular width. The cap is centered at its two actual endpoint
lifts, including when the segment crosses the artificial turn seam. -/
theorem segment_cap_of_angle_le {p q : Point} {a t scale u W : ℝ}
    (hp : 0<dot (unitPoint a) p) (hq : 0<dot (unitPoint a) q)
    (ht0 : 0≤t) (ht1 : t≤1) (hscale : 0<scale)
    (hpoint : blend t p q=vsmul scale (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint u))
    (hangle : angle p q≤2*Real.pi*W) :
    DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.PeriodicCap (DiskCovering.Geometry.Rod.AngularSegment.segmentCapCenter p q a) W u := by
  have hwindow := DiskCovering.Geometry.Rod.AngularSegment.lift_blend_midpoint_window hp hq ht0 ht1
  rw [← angle_eq_lift_difference hp hq] at hwindow
  apply DiskCovering.Geometry.CentralPatch.DiskRayCone.periodicCap_of_phase_normalized
    (angleLift_represents (DiskCovering.Geometry.Rod.AngularSegment.blend_projection_pos hp hq ht0 ht1)) hpoint hscale
  linarith

end
end DiskCovering.N22.Lower.Geometry.ChordAngleCone
