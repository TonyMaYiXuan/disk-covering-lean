module

public import DiskCovering.N24.Lower.B15.Radial.SevenGap

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenRadiusCell
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqDist_eq vsub)
open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate DiskCovering.N24.Lower.B15.Radial.SevenGapData
open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Rod.AngularWitness
noncomputable section

structure Cell where
  s : ℚ
  c : ℚ
  root : ℚ
  T : ℚ
  A : ℚ
  B : ℚ

def lo (i : Fin 20) : ℚ := (i.val:ℚ)/250
def hi (i : Fin 20) : ℚ := ((i.val:ℚ)+1)/250

def facts (i : Fin 20) (d : Cell) : Prop :=
  0≤lo i ∧ lo i≤hi i ∧ hi i≤1/2 ∧
  0≤d.s ∧ 0≤d.root ∧ r^2-d.s^2≤d.root^2 ∧
  r*(d.T+1)≤d.c-d.root ∧ 2<d.T

def angles (i : Fin 20) (d : Cell) : Prop :=
  0≤d.A ∧ d.A≤1/4 ∧ 0≤d.B ∧ d.B≤1/4 ∧
    d.A+d.B+(3/4)*hi i ≤ 7/40

instance (i : Fin 20) (d : Cell) : Decidable (facts i d) := by unfold facts; infer_instance
instance (i : Fin 20) (d : Cell) : Decidable (angles i d) := by unfold angles; infer_instance

def check (i : Fin 20) (d : Cell) : Bool :=
  ((decide (facts i d) && checkSinPi (lo i) ⟨d.s,1⟩) && checkCosPi (hi i) ⟨d.c,1⟩) &&
  (decide (5/2<d.T) || ((decide (angles i d) &&
    checkCosPi (2*d.A) ⟨0,(d.T^2+5/4)/(3*d.T)⟩) &&
    checkSinPi (2*d.B) ⟨1/d.T,1⟩))

theorem radial_floor {i : Fin 20} {d : Cell} {a : ℝ} (ck : check i d=true)
    (ha : (lo i:ℝ)≤a ∧ a≤(hi i:ℝ)) :
    (d.T:ℝ) ≤ radialT comparisonRadius a - 1 := by
  unfold check at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨hl,_,hh,hs,hr,hsq,hc,_⟩ := of_decide_eq_true ck.1.1.1
  have sl := (checkSinPi_sound ck.1.1.2).1
  have cl := (checkCosPi_sound ck.1.2).1
  have hl' : (0:ℝ)≤lo i := by exact_mod_cast hl
  have hh' : (hi i:ℝ)≤1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have sinle := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*(lo i:ℝ) by nlinarith [mul_nonneg Real.pi_pos.le hl',Real.pi_pos])
    (show Real.pi*a≤Real.pi/2 by nlinarith [mul_le_mul_of_nonneg_left (ha.2.trans hh') Real.pi_pos.le])
    (mul_le_mul_of_nonneg_left ha.1 Real.pi_pos.le)
  have cosle := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (hl'.trans ha.1))
    (show Real.pi*(hi i:ℝ)≤Real.pi by nlinarith [mul_le_mul_of_nonneg_left hh' Real.pi_pos.le,Real.pi_pos])
    (mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le)
  have ser := pow_le_pow_left₀ (by exact_mod_cast hs : (0:ℝ)≤d.s) (sl.trans sinle) 2
  have hc' : comparisonRadius*((d.T:ℝ)+1)≤(d.c:ℝ)-d.root := by
    change ((r : ℚ) : ℝ) * _ ≤ _
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sub] using
      (Rat.cast_le (K := ℝ)).mpr hc
  have hs' : comparisonRadius^2-(d.s:ℝ)^2≤(d.root:ℝ)^2 := by
    change ((r : ℚ) : ℝ)^2 - _ ≤ _
    simpa only [Rat.cast_sub, Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr hsq
  have root : Real.sqrt (comparisonRadius^2-Real.sin (Real.pi*a)^2) ≤ (d.root:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hr,by linarith⟩
  unfold radialT outerRadius radialRoot
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ (by norm_num [comparisonRadius,comparisonQ])).mpr
  linarith

private theorem short_projection {t L T z : ℝ}
    (ht0 : 0≤t) (ht : t≤3/2) (hT : 2<T) (hL : T≤L)
    (hz : z≤(T^2+5/4)/(3*T)) :
    2*t*L*z ≤ t^2+L^2-1 := by
  have hq := (le_div_iff₀ (by positivity : 0<3*T)).mp hz
  have hm := mul_nonneg (sub_nonneg.mpr hL) (show 0≤L*T-5/4 by
    nlinarith [mul_le_mul hT.le (hT.le.trans hL) (by norm_num : (0:ℝ)≤2) (by linarith : 0≤T)])
  have lt : 3*L*z≤L^2+5/4 := by
    apply (mul_le_mul_iff_of_pos_right (by linarith : 0<T)).mp
    nlinarith only [hm,mul_le_mul_of_nonneg_left hq (by linarith : 0≤L)]
  have hss : 0≤L^2-1-(3/2)*t := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (hT.le.trans hL) 2]
  have prod := mul_nonneg (sub_nonneg.mpr ht) hss
  nlinarith only [prod,mul_le_mul_of_nonneg_left lt ht0]

/-- A common true face witness, with one short endpoint. Both aperture
bounds use the same lower bound on its actual radial coordinate. -/
theorem angle_sound {i : Fin 20} {d : Cell} {x y w : Point} {a : ℝ}
    (ck : check i d=true) (ha : (lo i:ℝ)≤a ∧ a≤(hi i:ℝ))
    (hw : comparisonRadius*(radialT comparisonRadius a-1)≤length w)
    (hx : sqDist x w≤comparisonRadius^2) (hy : sqDist y w≤comparisonRadius^2)
    (short : length x≤3*comparisonRadius/2) :
    Energy.SupportCapacity.SupportCapacityGeometry.viewShare x y+(3/4)*a ≤ 7/40 := by
  let u := comparisonRadius
  have u0 : 0<u := by norm_num [u,comparisonRadius,comparisonQ]
  let L := length w/u
  let t := length x/u
  have hT : (2:ℝ)<d.T := by
    have all := ck
    unfold check at all
    simp only [Bool.and_eq_true] at all
    obtain ⟨_,_,_,_,_,_,_,h⟩ := of_decide_eq_true all.1.1.1
    exact_mod_cast h
  have hL : (d.T:ℝ)≤L := (le_div_iff₀ u0).mpr
    (by linarith only [hw,mul_le_mul_of_nonneg_left (radial_floor ck ha) u0.le,
         mul_comm u (d.T:ℝ)])
  have small : length w≤5*u/2 := by
    have hn : length (vsub w x)≤u := length_le_of_sq_le u0.le (show sqDist w x ≤ _ by rwa [sqDist_swap])
    have hs : length w≤length (vsub w x)+length x := by
      simpa only [vsub,sub_zero] using length_vsub_triangle w x (0,0)
    linarith
  have Lsmall : L≤5/2 := (div_le_iff₀ u0).mpr (by linarith)
  have impossible : ¬ (5/2<d.T) := by
    intro h
    have h' : (5/2:ℝ)<d.T := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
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
  have ac : Real.cos A≤((d.T:ℝ)^2+5/4)/(3*d.T) := by
    convert (checkCosPi_sound acos).2 using 1 <;> push_cast <;> dsimp [A]; ring_nf
  have sb : 1/(d.T:ℝ)≤Real.sin B := by
    convert (checkSinPi_sound bsin).1 using 1 <;> push_cast <;> dsimp [B]; ring_nf
  have wl : length w=L*u := (div_mul_cancel₀ _ u0.ne').symm
  have xt : length x=t*u := (div_mul_cancel₀ _ u0.ne').symm
  have t0 : 0≤t := div_nonneg (length_nonneg _) u0.le
  have ht : t≤3/2 := (div_le_iff₀ u0).mpr (by linarith)
  have ratio : u/length w ≤ 1/(d.T:ℝ) := by
    apply (div_le_div_iff₀ (by rw [wl]; exact mul_pos (lt_of_lt_of_le (by linarith : 0 < (d.T:ℝ)) hL) u0) (by linarith : 0<(d.T:ℝ))).mpr
    rw [one_mul,wl]
    exact (mul_comm u (d.T:ℝ)) ▸ mul_le_mul_of_nonneg_right hL u0.le
  have wr : u<length w := by rw [wl]; nlinarith [mul_pos (show 0<L-1 by linarith) u0]
  have β : Real.arcsin (u/length w)≤B := by
    have hh := Real.arcsin_le_arcsin (ratio.trans sb)
    rwa [Real.arcsin_sin (by linarith [wb.1,Real.pi_pos]) wb.2] at hh
  have xx := short_projection t0 ht hT hL ac
  have bound : length x*length w*Real.cos A≤dot x w := by
    have hdist := hx
    rw [sqDist_eq,←length_sq x,←length_sq w,xt,wl] at hdist
    rw [xt,wl]
    nlinarith only [hdist,mul_le_mul_of_nonneg_right xx (sq_nonneg u)]
  have ar0 : 0≤Real.arcsin (u/length w) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg u0.le (u0.trans wr).le)
  have angle := cap_pair (endpoint_length_pos u0.le wr hx) (endpoint_length_pos u0.le wr hy) (u0.trans wr)
    wa.1 wa.2 ar0 (Real.arcsin_le_pi_div_two _) bound (rod_projection u0.le wr hy)
  have share : Energy.SupportCapacity.SupportCapacityGeometry.viewShare x y≤(d.A:ℝ)+d.B := by
    apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    dsimp only [A,B] at angle β
    linarith only [angle,β,add_mul (d.A:ℝ) (d.B:ℝ) (2*Real.pi),
      mul_comm (d.A:ℝ) (2*Real.pi),mul_comm (d.B:ℝ) (2*Real.pi)]
  have p : (d.A:ℝ)+d.B+(3/4)*(hi i:ℝ)≤7/40 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using
      (Rat.cast_le (K := ℝ)).mpr price
  linarith [ha.2]

end
end DiskCovering.N24.Lower.B15.Radial.SevenRadiusCell
