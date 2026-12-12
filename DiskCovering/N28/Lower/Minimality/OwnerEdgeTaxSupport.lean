module

public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxScalar
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxBudget
public import DiskCovering.Geometry.Basic.OrthogonalPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxScalar
meta import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxBudget
meta import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (Rotation cross sqNorm vsmul vsub)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.Scalar
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem finite_check : ∀ a b : Bool, walk 35 .s (initial a b) = true := by
  native_decide

def P (x : ℝ) := x-x^3/3+x^5/5

theorem deriv_P (x : ℝ) : HasDerivAt P (1-x^2+x^4) x := by
  convert (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3)).add
    (((hasDerivAt_id x).pow 5).div_const 5)) using 1 <;> first | rfl | (simp only [id_eq]; ring)

/-- Global monotonicity of the two Taylor remainders supplies a closed
bound at both signs of every arctangent argument in the chart. -/
theorem arctan_error {x b : ℝ} (hx : |x| ≤ b) :
    |Real.arctan x-P x| ≤ b^7/7 := by
  have d₁ (x : ℝ) : HasDerivAt (fun t => P t - Real.arctan t) (x^6/(1+x^2)) x := by
    convert (deriv_P x).sub (Real.hasDerivAt_arctan x) using 1
    field_simp [show 1+x^2 ≠ 0 by positivity]
    ring
  have d₂ (x : ℝ) : HasDerivAt (fun t => Real.arctan t-P t+t^7/7) (x^8/(1+x^2)) x := by
    convert (((Real.hasDerivAt_arctan x).sub (deriv_P x)).add
      (((hasDerivAt_id x).pow 7).div_const 7)) using 1 <;> try rfl
    simp only [id_eq]
    field_simp [show 1+x^2 ≠ 0 by positivity]
    ring
  have m₁ := monotone_of_hasDerivAt_nonneg d₁ (fun x => by positivity)
  have m₂ := monotone_of_hasDerivAt_nonneg d₂ (fun x => by positivity)
  have hpow : |x^7| ≤ b^7 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 7
  have hb := abs_le.mp hpow
  apply abs_le.mpr
  rcases le_total 0 x with h | h
  · have h₁ := m₁ h
    have h₂ := m₂ h
    norm_num [P] at h₁ h₂ ⊢
    constructor <;> linarith [hb.2]
  · have h₁ := m₁ h
    have h₂ := m₂ h
    norm_num [P] at h₁ h₂ ⊢
    constructor <;> linarith [hb.1]

def siteXY (s u : ℝ) : Point := ((site realOps s u).x,(site realOps s u).y)

theorem site_x (s t : ℝ) : (siteXY s t).1 = (q : ℝ)-s*((1-t^2)/(1+t^2)) := by
  dsimp [siteXY,site,realOps]
  push_cast
  simp only [pow_two,div_eq_mul_inv]

theorem site_y (s t : ℝ) : (siteXY s t).2 = 2*s*t/(1+t^2) := by
  dsimp [siteXY,site,realOps]
  push_cast
  simp only [pow_two,div_eq_mul_inv]

theorem site_dist (s u v : ℝ) :
    sqDist (siteXY s u) (siteXY s v) =
      4*(s*s*((v-u)*(v-u))*((site realOps s u).invD*(site realOps s v).invD)) := by
  unfold sqDist
  rw [site_x,site_x,site_y,site_y]
  dsimp only [site,realOps]
  push_cast
  simp only [← pow_two]
  field_simp [show 1+u^2 ≠ 0 by positivity,show 1+v^2 ≠ 0 by positivity]
  ring

theorem site_window {s u : ℝ} (hs : s ∈ Set.Icc 0 1) (_hu : u ∈ Set.Icc (-1) 1) :
    10/3 ≤ (siteXY s u).1 ∧ |(siteXY s u).2| ≤ 1 := by
  have hd : 0 < 1+u^2 := by positivity
  have hfrac : (1-u^2)/(1+u^2) ≤ 1 := (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg u])
  have hp := mul_le_mul_of_nonneg_left hfrac hs.1
  have hq : 10/3+1 ≤ (q : ℝ) := by norm_num [q, upperRadiusQ]
  have h₁ : - (1+u^2) ≤ 2*u := by nlinarith [sq_nonneg (1+u)]
  have h₂ : 2*u ≤ 1+u^2 := by nlinarith [sq_nonneg (1-u)]
  rw [site_x,site_y]
  refine ⟨by linarith [hs.2],abs_le.mpr ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_⟩⟩
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ hs.1,mul_le_mul_of_nonneg_right hs.2 hd.le]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ hs.1,mul_le_mul_of_nonneg_right hs.2 hd.le]

theorem priced_value (sl co pr : ℚ) (s u v : ℝ) (hp : (siteXY s u).1 ≠ 0)
    (hw : (siteXY s v).1 ≠ 0) :
    pricedAt realOps sl co pr s u v (site realOps s u) (site realOps s v) = (co : ℝ) + cross (siteXY s u) (siteXY s v)/2 -
      (sl : ℝ)*(P ((siteXY s v).2/(siteXY s v).1)-P ((siteXY s u).2/(siteXY s u).1)) -
      (pr : ℝ)*sqDist (siteXY s u) (siteXY s v) := by
  rw [site_dist]
  have spec (s t : ℝ) : (site realOps s t).t = (site realOps s t).y/(site realOps s t).x := by
    simp only [site,realOps,div_eq_mul_inv]
  have algebra (p w : Site ℝ) (hp' : p.x ≠ 0) (hw' : w.x ≠ 0)
      (ht : p.t=p.y/p.x) (hk : w.t=w.y/w.x) :
      pricedAt realOps sl co pr s u v p w = (co:ℝ) + (p.x*w.y-p.y*w.x)/2 -
        (sl:ℝ)*(P (w.y/w.x)-P (p.y/p.x)) -
        (pr:ℝ)*(4*(s*s*((v-u)*(v-u))*(p.invD*w.invD))) := by
    dsimp only [pricedAt,realOps,P]
    rw [ht,hk]
    push_cast
    field_simp [hp',hw']
    ring
  exact algebra _ _ hp hw (spec s u) (spec s v)

private theorem formula_value (s u v : ℝ) (hp : (siteXY s u).1 ≠ 0)
    (hw : (siteXY s v).1 ≠ 0) :
    formula realOps s u v = (c₀ : ℝ) + cross (siteXY s u) (siteXY s v)/2 -
      (389/50)*(P ((siteXY s v).2/(siteXY s v).1)-P ((siteXY s u).2/(siteXY s u).1)) -
      (19/100)*sqDist (siteXY s u) (siteXY s v) := by
  simpa only [formula,formulaAt,Rat.cast_div,Rat.cast_ofNat] using
    priced_value (389/50) c₀ (19/100) s u v hp hw

theorem chart_support {s u v : ℝ} (hs : s ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc (-1) 1)
    (hv : v ∈ Set.Icc (-1) 1) (huv : u ≤ v) :
    (389/50)*Geometry.Basic.SignedAngle.value (siteXY s u) (siteXY s v) - 1/5 ≤
      cross (siteXY s u) (siteXY s v)/2 + tax (sqDist (siteXY s u) (siteXY s v)) := by
  let p := siteXY s u
  let w := siteXY s v
  have hp := site_window hs hu
  have hw := site_window hs hv
  have hx : 0 < p.1 := by linarith only [hp.1]
  have hy : 0 < w.1 := by linarith only [hw.1]
  have phase (t : Point) (h : 10/3 ≤ t.1 ∧ |t.2| ≤ 1) : |t.2/t.1| ≤ 3/10 := by
    have ht : 0 < t.1 := by linarith only [h.1]
    rw [abs_div,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr (by linarith [h.1,h.2])
  have ha := abs_le.mp (arctan_error (phase p hp))
  have hb := abs_le.mp (arctan_error (phase w hw))
  have hn := rational_support_of_check finite_check hs hu hv huv
  rw [formula_value s u v hx.ne' hy.ne'] at hn
  have hsqrt : (173205/100000:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have htax := le_max_right 0 (intercept-19/100*sqDist p w)
  change (389/50)*Geometry.Basic.SignedAngle.value p w-1/5 ≤ cross p w/2+tax (sqDist p w)
  rw [Geometry.Basic.SignedAngle.value_eq_axisPhase_sub hx hy]
  change (389/50)*(Real.arctan (w.2/w.1)-Real.arctan (p.2/p.1))-1/5 ≤ _
  change 0 < (c₀:ℝ)+cross p w/2-389/50*(P (w.2/w.1)-P (p.2/p.1))-19/100*sqDist p w at hn
  change intercept-19/100*sqDist p w ≤ tax (sqDist p w) at htax
  norm_num [c₀] at hn
  dsimp [intercept,A] at htax
  linarith only [hn,htax,hsqrt,ha.1,hb.2]

/-- Every inward pointing radius of the switch disk has a chart coordinate
in the closed interval [-1,1]. This includes horizontal and vertical sites. -/
private theorem chart_param {s : ℝ} (p : Point) (hs : 0 < s) (hin : 0 < (q:ℝ)-p.1)
    (hc : ((q:ℝ)-p.1)^2+p.2^2=s^2) :
    ∃ t ∈ Set.Icc (-1:ℝ) 1, siteXY s t = p := by
  let x := (q:ℝ)-p.1
  let y := p.2
  have hx : 0 < x := hin
  have hxy : x^2+y^2 = s^2 := hc
  have hm : 0 < s+x := add_pos hs hx
  let t := y/(s+x)
  obtain ⟨hlo,hhi⟩ := abs_le_of_sq_le_sq' (show y^2 ≤ s^2 by linarith [hxy,sq_nonneg x]) hs.le
  have ht : t ∈ Set.Icc (-1:ℝ) 1 := ⟨(le_div_iff₀ hm).mpr (by linarith),
    (div_le_iff₀ hm).mpr (by linarith)⟩
  have hplus : (s+x)^2+y^2=2*s*(s+x) := by nlinarith only [hxy]
  have hminus : (s+x)^2-y^2=2*x*(s+x) := by nlinarith only [hxy]
  have d₁ : 1+t^2=2*s/(s+x) := by
    calc
      _ = ((s+x)^2+y^2)/(s+x)^2 := by dsimp only [t]; field_simp [hm.ne']
      _ = _ := by rw [hplus]; field_simp [hm.ne']
  have d₂ : 1-t^2=2*x/(s+x) := by
    calc
      _ = ((s+x)^2-y^2)/(s+x)^2 := by dsimp only [t]; field_simp [hm.ne']
      _ = _ := by rw [hminus]; field_simp [hm.ne']
  refine ⟨t,ht,Prod.ext ?_ ?_⟩
  · rw [site_x,d₁,d₂]
    have he : s*(2*x/(s+x)/(2*s/(s+x)))=x := by field_simp [hs.ne',hm.ne']
    rw [he]
    dsimp [x]; ring
  · rw [site_y,d₁]
    change 2*s*(y/(s+x))/(2*s/(s+x))=y
    field_simp [hs.ne',hm.ne']

private theorem chart_order {s u v : ℝ} (hs : 0 ≤ s) (hu : u ∈ Set.Icc (-1) 1)
    (hv : v ∈ Set.Icc (-1) 1) (h : (siteXY s u).2 < (siteXY s v).2) : u ≤ v := by
  rw [site_y,site_y] at h
  have h' := (div_lt_div_iff₀ (by positivity : 0 < 1+u^2) (by positivity : 0 < 1+v^2)).mp h
  by_contra! hrev
  have h1 : 0 ≤ 1-u*v := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (by linarith [hv.1] : 0 ≤ 1+v),hrev]
  nlinarith only [h',mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hrev.le)) h1]

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

/-- Rotate the actual common switch to the positive horizontal axis and
scale by the comparison threshold. Equal distances give one common chart
radius; the oriented switch derivative orders the two chart parameters. -/
structure Chart {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) (i : Fin C.count) where
  s : ℝ
  u : ℝ
  v : ℝ
  radius : s∈Set.Icc 0 1
  left : u∈Set.Icc (-1) 1
  right : v∈Set.Icc (-1) 1
  order : u≤v
  turn : Geometry.Basic.SignedAngle.value (siteXY s u) (siteXY s v)=delta C i
  area : cross (siteXY s u) (siteXY s v)=
    cross (scaled upperRadius (c (C.owner i))) (scaled upperRadius (c (C.owner (C.next i))))
  chord : sqDist (siteXY s u) (siteXY s v)=
    sqDist (scaled upperRadius (c (C.owner i))) (scaled upperRadius (c (C.owner (C.next i))))

  leftNorm : sqNorm (siteXY s u)=sqNorm (scaled upperRadius (c (C.owner i)))
  rightNorm : sqNorm (siteXY s v)=sqNorm (scaled upperRadius (c (C.owner (C.next i))))

theorem chart_of_owner {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) (i : Fin C.count) : Nonempty (Chart C i) := by
  let o := C.switch i
  let a := c (C.owner i)
  let b := c (C.owner (C.next i))
  have hr : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hq : (q:ℝ) = upperRadius⁻¹ := by norm_num [q,upperRadius,upperRadiusQ]
  have hqpos : 0 < (q:ℝ) := by rw [hq]; exact inv_pos.mpr hr
  have hu : sqNorm o = 1 := C.switch_unit i
  let R : Rotation := ⟨o.1,-o.2,by simpa only [sqNorm,neg_sq] using hu⟩
  let f (z : Point) := R.apply (scaled upperRadius z)
  let p := f a
  let w := f b
  have origin : f o = ((q:ℝ),0) := by
    rw [hq]
    apply Prod.ext
    · change o.1*(upperRadius⁻¹*o.1)-(-o.2)*(upperRadius⁻¹*o.2)=upperRadius⁻¹
      change o.1^2+o.2^2=1 at hu
      linear_combination upperRadius⁻¹ * hu
    · change (-o.2)*(upperRadius⁻¹*o.1)+o.1*(upperRadius⁻¹*o.2)=0
      ring
  have dist (z : Point) : sqDist ((q:ℝ),0) (f z) = (q:ℝ)^2*sqDist o z := by
    rw [← origin,hq]
    exact (R.sqDist_apply _ _).trans (sqDist_scale _ _ _)
  have inward (j : Fin n) : 0 < (q:ℝ)-(f (c j)).1 := by
    have hnorm : sqNorm (f (c j)) = (q:ℝ)^2*sqNorm (c j) := by
      rw [show sqNorm (f (c j))=sqNorm (scaled upperRadius (c j)) from R.sqNorm_apply _,hq]
      dsimp [scaled,vsmul,sqNorm]; ring
    have hlt : sqNorm (c j) < 1 := by linarith [hn.radial_wall j,sq_nonneg upperRadius]
    have hlt' := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hqpos)
    change (f (c j)).1^2+(f (c j)).2^2=_ at hnorm
    by_contra! hneg
    have hsquare := pow_le_pow_left₀ hqpos.le (by linarith : (q:ℝ) ≤ (f (c j)).1) 2
    nlinarith only [hnorm,hlt',hsquare,sq_nonneg (f (c j)).2]
  have cells := C.switch_cells i
  have htie : sqDist o a = sqDist o b := le_antisymm (cells.1.2 _) (cells.2.2 _)
  have hbound : sqDist o a ≤ upperRadius^2 := cell_distance_le hn.covering cells.1
  have hdist : sqDist ((q:ℝ),0) p ≤ 1 := calc
    _ = (q:ℝ)^2*sqDist o a := dist a
    _ ≤ (q:ℝ)^2*upperRadius^2 := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = _ := by rw [hq]; field_simp [hr.ne']
  have ht : sqDist ((q:ℝ),0) p = sqDist ((q:ℝ),0) w := by
    exact (dist a).trans ((congrArg (fun z : ℝ => (q:ℝ)^2*z) htie).trans (dist b).symm)
  let s := Real.sqrt (sqDist ((q:ℝ),0) p)
  have es (z : Point) : sqDist ((q:ℝ),0) z=((q:ℝ)-z.1)^2+z.2^2 := by
    dsimp [sqDist]; ring
  have hs0 : 0 < sqDist ((q:ℝ),0) p := by
    rw [es]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (inward _)) (sq_nonneg _)
  have hs : 0 < s := Real.sqrt_pos.mpr hs0
  have hs2 : s^2 = sqDist ((q:ℝ),0) p := Real.sq_sqrt hs0.le
  have hs1 : s ≤ 1 := (sq_le_sq₀ hs.le (by norm_num : (0:ℝ) ≤ 1)).mp (by linarith only [hs2,hdist])
  obtain ⟨u,hu',hpu⟩ := chart_param p hs (inward _)
    ((es p).symm.trans hs2.symm)
  obtain ⟨v,hv',hwv⟩ := chart_param w hs (inward _)
    ((es w).symm.trans (ht.symm.trans hs2.symm))
  have horient : p.2 < w.2 := by
    have hz : cross (vsub b a) o < 0 := Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative C hn hh i
    have he : w.2-p.2 = -(q:ℝ)*cross (vsub b a) o := by
      rw [hq]; dsimp [w,p,f,R,Geometry.Basic.Rotation.apply,scaled,vsmul,cross,vsub]; ring
    have hsign := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hqpos) hz
    linarith only [he,hsign]
  have huord := chart_order hs.le hu' hv' (by rwa [hpu,hwv])
  have hd : Geometry.Basic.SignedAngle.value p w = delta C i := by
    change Geometry.Basic.SignedAngle.value (R.apply (scaled upperRadius a)) (R.apply (scaled upperRadius b)) = _
    rw [Geometry.Basic.SignedAngle.rotation_value]
    have ht' := Geometry.Basic.OrthogonalPhase.scale_turn (inv_pos.mpr hr) a b
    change Geometry.Basic.SignedAngle.value (scaled upperRadius a) (scaled upperRadius b)/(2*Real.pi) =
      Geometry.Basic.SignedAngle.value a b/(2*Real.pi) at ht'
    have hval := (div_left_inj₀ (show 2*Real.pi ≠ 0 by positivity)).mp ht'
    rw [hval]
    change Geometry.Basic.SignedAngle.value a b = 2*Real.pi*(Geometry.Basic.SignedAngle.value a b/(2*Real.pi))
    field_simp [Real.pi_ne_zero]
  refine ⟨⟨s,u,v,⟨hs.le,hs1⟩,hu',hv',huord,?_,?_,?_,?_,?_⟩⟩
  · rwa [hpu,hwv]
  · rw [hpu,hwv]; exact Geometry.Basic.SignedAngle.rotation_cross R _ _
  · rw [hpu,hwv]; exact R.sqDist_apply _ _
  · rw [hpu]; exact R.sqNorm_apply _
  · rw [hwv]; exact R.sqNorm_apply _

theorem edge_support {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) (i : Fin C.count) :
    (389/50:ℝ)*delta C i-1/5 ≤ edgePrice upperRadius (c (C.owner i)) (c (C.owner (C.next i))) := by
  obtain ⟨K⟩ := chart_of_owner C hn i
  have h := chart_support K.radius K.left K.right K.order
  rw [K.turn,K.area,K.chord] at h
  exact h

/-- The actual common-switch support pays the full 17-edge tax. -/
theorem exclude {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hn : NormalizedCover c upperRadius) (hn27 : n ≤ 27) (h17 : C.count = 17) : False :=
  exclude_of_edge_support C hn hn27 h17 (edge_support C hn)

end
end DiskCovering.N28.Lower.Minimality.OwnerEdgeTax
