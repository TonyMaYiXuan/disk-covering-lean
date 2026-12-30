module

public import DiskCovering.N24.Lower.B15.Radial.SevenGap

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixBlockCell
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqDist_eq vsub)
open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate Radial.SevenGapData DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Rod.AngularWitness
noncomputable section

structure Cell where
  hi : ℚ
  sine : ℚ
  cosine : ℚ
  root : ℚ
  T : ℚ
  A : ℚ
  B : ℚ

def facts (c lo : ℚ) (d : Cell) : Prop :=
  0≤lo ∧ lo≤d.hi ∧ d.hi≤1/2 ∧ 0≤d.sine ∧ 0≤d.root ∧
  r^2-d.sine^2≤d.root^2 ∧ r*(d.T+2-c)≤d.cosine-d.root ∧ 0<d.T ∧
  (8/5)^2+c^2<d.T^2

def angles (limit : ℚ) (d : Cell) : Prop :=
  0≤d.A ∧ d.A≤1/4 ∧ 0≤d.B ∧ d.B≤1/4 ∧ d.A+d.B+(67/100)*d.hi≤limit

instance (c lo : ℚ) (d : Cell) : Decidable (facts c lo d) := by unfold facts; infer_instance
instance (limit : ℚ) (d : Cell) : Decidable (angles limit d) := by unfold angles; infer_instance

def check (c limit lo : ℚ) (d : Cell) : Bool :=
  ((decide (facts c lo d) && checkSinPi lo ⟨d.sine,1⟩) && checkCosPi d.hi ⟨d.cosine,1⟩) &&
  (decide (8/5+c<d.T) || ((decide (angles limit d) &&
    checkCosPi (2*d.A) ⟨0,(d.T^2+(8/5)^2-c^2)/(2*(8/5)*d.T)⟩) &&
    checkSinPi (2*d.B) ⟨c/d.T,1⟩))

def accepts (c limit lo : ℚ) : List Cell → Bool
  | [] => decide (cap≤lo)
  | d::ds => check c limit lo d && accepts c limit d.hi ds

theorem locate {c limit lo : ℚ} {rows : List Cell} {a : ℝ}
    (ok : accepts c limit lo rows=true) (ha : (lo:ℝ)<a) (top : a≤(cap:ℝ)) :
    ∃ l d, check c limit l d=true ∧ (l:ℝ)≤a ∧ a≤(d.hi:ℝ) := by
  induction rows generalizing lo with
  | nil =>
    have h : cap≤lo := of_decide_eq_true ok
    have v : (cap:ℝ)≤lo := by exact_mod_cast h
    linarith
  | cons d ds ih =>
    obtain ⟨ch,rest⟩:=Bool.and_eq_true_iff.mp ok
    by_cases cut : a≤(d.hi:ℝ)
    · exact ⟨lo,d,ch,ha.le,cut⟩
    · exact ih rest (lt_of_not_ge cut)

theorem radial_floor {c limit lo : ℚ} {d : Cell} {a : ℝ} (ck : check c limit lo d=true)
    (ha : (lo:ℝ)≤a ∧ a≤(d.hi:ℝ)) :
    (d.T:ℝ) ≤ radialT comparisonRadius a - (2-(c:ℝ)) := by
  unfold check at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨hl,_,hh,hs,hr,hsq,hc,_⟩ := of_decide_eq_true ck.1.1.1
  have sl := (checkSinPi_sound ck.1.1.2).1
  have cl := (checkCosPi_sound ck.1.2).1
  have hl' : (0:ℝ)≤lo := by exact_mod_cast hl
  have hh' : (d.hi:ℝ)≤1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have sinle := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*(lo:ℝ) by nlinarith [mul_nonneg Real.pi_pos.le hl',Real.pi_pos])
    (show Real.pi*a≤Real.pi/2 by nlinarith [mul_le_mul_of_nonneg_left (ha.2.trans hh') Real.pi_pos.le])
    (mul_le_mul_of_nonneg_left ha.1 Real.pi_pos.le)
  have cosle := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (hl'.trans ha.1))
    (show Real.pi*(d.hi:ℝ)≤Real.pi by nlinarith [mul_le_mul_of_nonneg_left hh' Real.pi_pos.le,Real.pi_pos])
    (mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le)
  have ser := pow_le_pow_left₀ (by exact_mod_cast hs : (0:ℝ)≤d.sine) (sl.trans sinle) 2
  have hc' : comparisonRadius*((d.T:ℝ)+(2-(c:ℝ)))≤(d.cosine:ℝ)-d.root := by
    have z : comparisonRadius*((d.T:ℝ)+2-(c:ℝ))≤(d.cosine:ℝ)-d.root := by
      change ((r : ℚ) : ℝ) * _ ≤ _
      simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_sub] using
        (Rat.cast_le (K := ℝ)).mpr hc
    convert z using 1; ring
  have hs' : comparisonRadius^2-(d.sine:ℝ)^2≤(d.root:ℝ)^2 := by
    change ((r : ℚ) : ℝ)^2 - _ ≤ _
    simpa only [Rat.cast_sub, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr hsq
  have root : Real.sqrt (comparisonRadius^2-Real.sin (Real.pi*a)^2) ≤ (d.root:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hr,by linarith⟩
  unfold radialT outerRadius radialRoot
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ (by norm_num [comparisonRadius,comparisonQ])).mpr
  linarith

private theorem short_projection {t L T z c : ℝ}
    (ht0 : 0≤t) (ht : t≤8/5) (hT : 0<T) (hL : T≤L) (hTs : (8/5)^2+c^2<T^2)
    (hz : z≤(T^2+(8/5)^2-c^2)/(2*(8/5)*T)) :
    2*t*L*z≤t^2+L^2-c^2 := by
  have q:=(le_div_iff₀ (by positivity : 0<2*(8/5)*T)).mp hz
  have T2:=mul_le_mul_of_nonneg_left hL hT.le
  have s : 0≤L*T-(8/5)^2+c^2 := by nlinarith only [hTs,T2,sq_nonneg c]
  have prod:=mul_nonneg (sub_nonneg.mpr hL) s
  have lifted : 2*(8/5)*L*z≤L^2+(8/5)^2-c^2 := by
    apply (mul_le_mul_iff_of_pos_right hT).mp
    nlinarith only [prod,mul_le_mul_of_nonneg_left q (hT.le.trans hL)]
  have large:=pow_le_pow_left₀ hT.le hL 2
  have pay:=mul_nonneg (sub_nonneg.mpr ht) (show 0≤L^2-c^2-(8/5)*t by nlinarith only [ht,hTs,large])
  nlinarith only [pay,mul_le_mul_of_nonneg_left lifted ht0]

theorem angle_sound {c limit lo : ℚ} {d : Cell} {x y w : Point} {a : ℝ}
    (hc : 0<c) (ck : check c limit lo d=true) (ha : (lo:ℝ)≤a ∧ a≤(d.hi:ℝ))
    (hw : comparisonRadius*(radialT comparisonRadius a-(2-(c:ℝ)))≤length w)
    (hx : sqDist x w≤((c:ℝ)*comparisonRadius)^2) (hy : sqDist y w≤((c:ℝ)*comparisonRadius)^2)
    (short : length x≤(8/5)*comparisonRadius) :
    Energy.SupportCapacity.SupportCapacityGeometry.viewShare x y+(67/100)*a ≤ (limit:ℝ) := by
  let u := comparisonRadius
  have u0 : 0<u := by norm_num [u,comparisonRadius,comparisonQ]
  let L := length w/u
  let t := length x/u
  have ff:=ck
  unfold check at ff
  simp only [Bool.and_eq_true] at ff
  obtain ⟨_,_,_,_,_,_,_,hTp,hTs⟩:=of_decide_eq_true ff.1.1.1
  have hT : (0:ℝ)<d.T := by exact_mod_cast hTp
  have hsq : (8/5:ℝ)^2+(c:ℝ)^2<(d.T:ℝ)^2 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using
      (Rat.cast_lt (K := ℝ)).mpr hTs
  have c0 : (0:ℝ)<c := by exact_mod_cast hc
  have rs : 0≤(c:ℝ)*u := mul_nonneg c0.le u0.le
  have hL : (d.T:ℝ)≤L := (le_div_iff₀ u0).mpr
    (by linarith only [hw,mul_le_mul_of_nonneg_left (radial_floor ck ha) u0.le,
         mul_comm u (d.T:ℝ)])
  have small : length w≤((8/5)+(c:ℝ))*u := by
    have hn : length (vsub w x)≤(c:ℝ)*u := length_le_of_sq_le rs (show sqDist w x ≤ _ by rwa [sqDist_swap])
    have hs : length w≤length (vsub w x)+length x := by
      simpa only [vsub,sub_zero] using length_vsub_triangle w x (0,0)
    nlinarith only [hn,hs,short]
  have Lsmall : L≤8/5+(c:ℝ) := (div_le_iff₀ u0).mpr (by simpa only [mul_comm] using small)
  have impossible : ¬ (8/5+c<d.T) := by
    intro h
    have h' : 8/5+(c:ℝ)<d.T := by
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
    linarith
  unfold check at ck
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
  obtain ⟨⟨ag,acos⟩,bsin⟩ := ck.2.resolve_left impossible
  obtain ⟨ha0,ha1,hb0,hb1,price⟩ := ag
  let A : ℝ := 2*Real.pi*(d.A:ℝ)
  let B : ℝ := 2*Real.pi*(d.B:ℝ)
  have bounds {q : ℚ} (h0 : 0≤q) (h1 : q≤1/4) :
      0≤2*Real.pi*(q:ℝ) ∧ 2*Real.pi*(q:ℝ)≤Real.pi/2 := by
    have h0' : (0:ℝ)≤q := by exact_mod_cast h0
    have h1' : (q:ℝ)≤1/4 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h1
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left h1' Real.pi_pos.le]⟩
  have wa := bounds ha0 ha1
  have wb := bounds hb0 hb1
  have ac : Real.cos A≤((d.T:ℝ)^2+(8/5)^2-(c:ℝ)^2)/(2*(8/5)*d.T) := by
    convert (checkCosPi_sound acos).2 using 1 <;> push_cast <;> dsimp [A]; ring_nf
  have sb : (c:ℝ)/(d.T:ℝ)≤Real.sin B := by
    convert (checkSinPi_sound bsin).1 using 1 <;> push_cast <;> dsimp [B]; ring_nf
  have wl : length w=L*u := (div_mul_cancel₀ _ u0.ne').symm
  have xt : length x=t*u := (div_mul_cancel₀ _ u0.ne').symm
  have t0 : 0≤t := div_nonneg (length_nonneg _) u0.le
  have ht : t≤8/5 := (div_le_iff₀ u0).mpr (by linarith)
  have ratio : ((c:ℝ)*u)/length w ≤ (c:ℝ)/(d.T:ℝ) := by
    apply (div_le_div_iff₀ (by rw [wl]; exact mul_pos (lt_of_lt_of_le (by linarith : 0 < (d.T:ℝ)) hL) u0) (by linarith : 0<(d.T:ℝ))).mpr
    rw [wl]
    nlinarith only [mul_le_mul_of_nonneg_right hL rs]
  have tc : (c:ℝ)<d.T := (sq_lt_sq₀ c0.le hT.le).mp (by linarith only [hsq])
  have wr : (c:ℝ)*u<length w := by rw [wl]; exact mul_lt_mul_of_pos_right (tc.trans_le hL) u0
  have β : Real.arcsin (((c:ℝ)*u)/length w)≤B := by
    have hh := Real.arcsin_le_arcsin (ratio.trans sb)
    rwa [Real.arcsin_sin (by linarith [wb.1,Real.pi_pos]) wb.2] at hh
  have xx := short_projection t0 ht hT hL hsq ac
  have bound : length x*length w*Real.cos A≤dot x w := by
    have hdist := hx
    rw [sqDist_eq,←length_sq x,←length_sq w,xt,wl] at hdist
    rw [xt,wl]
    nlinarith only [hdist,mul_le_mul_of_nonneg_right xx (sq_nonneg u)]
  have ar0 : 0≤Real.arcsin (((c:ℝ)*u)/length w) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg rs (rs.trans wr.le))
  have angle := cap_pair (endpoint_length_pos rs wr hx) (endpoint_length_pos rs wr hy) (rs.trans_lt wr)
    wa.1 wa.2 ar0 (Real.arcsin_le_pi_div_two _) bound (rod_projection rs wr hy)
  have share : Energy.SupportCapacity.SupportCapacityGeometry.viewShare x y≤(d.A:ℝ)+d.B := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    dsimp only [A,B] at angle β
    linarith only [angle,β,add_mul (d.A:ℝ) (d.B:ℝ) (2*Real.pi),
      mul_comm (d.A:ℝ) (2*Real.pi),mul_comm (d.B:ℝ) (2*Real.pi)]
  have p : (d.A:ℝ)+d.B+(67/100)*(d.hi:ℝ)≤(limit:ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using
      (Rat.cast_le (K := ℝ)).mpr price
  linarith [ha.2]


end
end DiskCovering.N24.Lower.B15.Circle.SixBlockCell
