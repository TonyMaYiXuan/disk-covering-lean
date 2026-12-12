module

public import DiskCovering.N26.Lower.Minimality.NoOwnerTriangle

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality

open DiskCovering.N26.Lower.Minimality.EndpointPrices Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem angular_checks :
    Exact.Interval.RationalTrig.checkSinRadian (315/1000) (3098/10000) 1 = true ∧
    Exact.Interval.RationalTrig.checkCosRadian (315/1000) (95/100) 1 = true ∧
    Exact.Interval.RationalTrig.checkSinRadian (63/100) (588/1000) 1 = true := by decide +kernel

private theorem upper_normalized_radius : (q:ℝ) ≤ 4261/1000 := by norm_num [q]

/-- The short positive angular span of an original owner chord is at most 0.624.
Both endpoint radii and the measured chord use the same normalized coordinates. -/
theorem chord_short_span_sharp {u v δ : ℝ} (hu : (q:ℝ)-1 ≤ u) (hv : (q:ℝ)-1 ≤ v)
    (hδ : δ∈Set.Icc (0:ℝ) Real.pi) (chord : u^2+v^2-2*u*v*Real.cos δ ≤ 4) :
    δ ≤ 624/1000 := by
  have mpos : 0 ≤ (q:ℝ)-1 := by norm_num [q]
  have hsin : 0 ≤ Real.sin (δ/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hδ.1]) (by linarith [hδ.2,Real.pi_pos])
  have id : Real.cos δ = 1-2*(Real.sin (δ/2))^2 := by
    have eq : δ=2*(δ/2) := by ring
    calc
      _ = Real.cos (2*(δ/2)) := congrArg Real.cos eq
      _ = _ := by
        rw [Real.cos_two_mul]
        nlinarith only [Real.sin_sq_add_cos_sq (δ/2)]
  rw [id] at chord
  have hp := mul_le_mul hu hv mpos (mpos.trans hu)
  by_contra! large
  have htr := (Exact.Interval.RationalTrig.sinRadianBounds_sound (312/1000) (3068/10000) 1 (by decide +kernel)).1
  push_cast at htr
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤312/1000)
    (by linarith [hδ.2] : δ/2 ≤ Real.pi/2) (by linarith : (312:ℝ)/1000≤δ/2)
  have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤3068/10000) (htr.trans hs)
  have lower := mul_le_mul hp hsq (by norm_num)
    (mul_nonneg (mpos.trans hu) (mpos.trans hv))
  norm_num [q] at lower
  nlinarith only [lower,chord,sq_nonneg (u-v)]

/-- The short positive angular span of an original owner chord is at most 0.63.
Both endpoint radii and the measured chord use the same normalized coordinates. -/
theorem chord_short_span {u v δ : ℝ} (hu : (q:ℝ)-1 ≤ u) (hv : (q:ℝ)-1 ≤ v)
    (hδ : δ∈Set.Icc (0:ℝ) Real.pi) (chord : u^2+v^2-2*u*v*Real.cos δ ≤ 4) :
    δ ≤ 63/100 := by
  linarith only [chord_short_span_sharp hu hv hδ chord]

/-- The root is paid once. Its price refunds both original endpoint
parameters to their adjacent ordinary edges. -/
theorem original_chord_refund {u v y z δ : ℝ}
    (hy : y∈Set.Icc (0:ℝ) (27/20)) (hz : z∈Set.Icc (0:ℝ) (27/20))
    (hu : u∈Set.Icc ((q:ℝ)-1) (q:ℝ)) (hv : v∈Set.Icc ((q:ℝ)-1) (q:ℝ))
    (huy : u^2=(q:ℝ)^2+1-2*(q:ℝ)*Real.cos y)
    (hvz : v^2=(q:ℝ)^2+1-2*(q:ℝ)*Real.cos z)
    (hδ : δ∈Set.Icc (0:ℝ) Real.pi) (chord : u^2+v^2-2*u*v*Real.cos δ ≤ 4) :
    -42/10+(86/100)*(y+z) ≤ u*v*Real.sin δ/2-11*δ := by
  let m := (q:ℝ)-1
  let g := Real.sqrt (u*v)
  have hm : 3 ≤ m := by norm_num [m,q]
  have hupos : 0 < u := by linarith [hu.1]
  have hvpos : 0 < v := by linarith [hv.1]
  have hg : 0 < g := Real.sqrt_pos.mpr (mul_pos hupos hvpos)
  have gs : g^2=u*v := Real.sq_sqrt (mul_pos hupos hvpos).le
  have gtop : g ≤ (q:ℝ) := by
    have hp := mul_le_mul hu.2 hv.2 hvpos.le (hupos.le.trans hu.2)
    by_contra! hn
    nlinarith only [gs,hp,mul_self_lt_mul_self (hupos.le.trans hu.2) hn]
  have hsym : m+(45/100)*((u-m)+(v-m)) ≤ g := by
    have a0 : 0 ≤ u-m := sub_nonneg.mpr hu.1
    have b0 : 0 ≤ v-m := sub_nonneg.mpr hv.1
    have a1 : u-m ≤ 1 := by dsimp only [m]; linarith [hu.2]
    have b1 : v-m ≤ 1 := by dsimp only [m]; linarith [hv.2]
    have square_lower (m a b : ℝ) (hm : 3 ≤ m) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
        (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
        (m + (45/100)*(a+b))^2 ≤ (m+a)*(m+b) := by
      nlinarith only [mul_nonneg ha0 hb0,mul_nonneg (sub_nonneg.mpr ha1) ha0,
        mul_nonneg (sub_nonneg.mpr hb1) hb0,mul_nonneg (sub_nonneg.mpr hm) ha0,
        mul_nonneg (sub_nonneg.mpr hm) hb0,ha0,hb0]
    have sq : (m+(45/100)*((u-m)+(v-m)))^2 ≤ g^2 := by
      rw [gs, ← show (m+(u-m))*(m+(v-m)) = u*v by ring]
      exact square_lower m (u-m) (v-m) hm a0 b0 a1 b1
    by_contra! hn
    nlinarith only [sq,mul_self_lt_mul_self hg.le hn]
  have hsums : 2*g ≤ u+v := by
    by_contra! hn
    nlinarith only [mul_self_lt_mul_self (add_nonneg hupos.le hvpos.le) hn,gs,sq_nonneg (u-v)]
  have hrecip : 2/g ≤ 1/u+1/v := by
    have e : 1/u+1/v=(u+v)/(u*v) := by field_simp; ring
    rw [e]
    apply (div_le_div_iff₀ hg (mul_pos hupos hvpos)).2
    rw [←gs]
    nlinarith only [mul_le_mul_of_nonneg_right hsums hg.le]
  have hd := chord_short_span hu.1 hv.1 hδ chord
  have s0 : 0 ≤ Real.sin (δ/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hδ.1]) (by linarith [hδ.2,Real.pi_pos])
  obtain ⟨hsi,_⟩ := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ angular_checks.1
  obtain ⟨hco,_⟩ := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ angular_checks.2.1
  push_cast at hsi hco
  have hsin := trig_price_between (a := 1017/1000) (b := 0) (t := 1) (d := 0)
    (floor := 0) (h := 315/1000) (x := δ/2) (by norm_num) (by norm_num)
    (by linarith [Real.pi_gt_three]) ⟨by linarith [hδ.1],by linarith⟩ (by simp) (by linarith)
  have hcos : 95/100 ≤ Real.cos (δ/2) := hco.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hδ.1]) (by linarith [Real.pi_gt_three]) (by linarith))
  have hc : Real.cos δ=1-2*(Real.sin (δ/2))^2 := by
    have eq : δ=2*(δ/2) := by ring
    calc
      _ = Real.cos (2*(δ/2)) := congrArg Real.cos eq
      _ = _ := by
        rw [Real.cos_two_mul]
        nlinarith only [Real.sin_sq_add_cos_sq (δ/2)]
  have expand (s : ℝ) : u^2+v^2-2*u*v*(1-2*s^2) = (u-v)^2+4*(u*v)*s^2 := by ring
  rw [hc,expand,←gs] at chord
  have hchord : Real.sin (δ/2) ≤ 1/g := by
    apply (le_div_iff₀ hg).2
    by_contra! hn
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) hn,
      gs,chord,sq_nonneg (u-v)]
  have hn : (95/100)*g^2-22*(1017/1000) ≤ 0 := by
    nlinarith only [mul_self_le_mul_self hg.le (gtop.trans upper_normalized_radius)]
  have ma := mul_le_mul_of_nonpos_left hchord hn
  have tr : u*v*Real.sin δ/2 = g^2*Real.sin (δ/2)*Real.cos (δ/2) := by
    have he : Real.sin δ=2*Real.sin (δ/2)*Real.cos (δ/2) := by
      calc
        _ = Real.sin (2*(δ/2)) := congrArg Real.sin (by ring)
        _ = _ := Real.sin_two_mul _
    rw [←gs,he]; ring
  have fac := mul_le_mul_of_nonneg_left hcos (mul_nonneg (sq_nonneg g) s0)
  have he : ((95/100)*g^2-22*(1017/1000))*(1/g)=(95/100)*g-22*(1017/1000)/g := by
    field_simp [hg.ne']
  rw [he] at ma
  have pr := ear_radius_price hy hupos.le huy
  have ps := ear_radius_price hz hvpos.le hvz
  change -21/10 ≤ (95/100)*m/2+(95/100)*(45/100)*(u-m)-11*(1017/1000)/u-(86/100)*y at pr
  change -21/10 ≤ (95/100)*m/2+(95/100)*(45/100)*(v-m)-11*(1017/1000)/v-(86/100)*z at ps
  have price := mul_le_mul_of_nonneg_left hsym (show (0:ℝ) ≤ 95/100 by norm_num)
  have saved := mul_le_mul_of_nonneg_left hrecip (show (0:ℝ) ≤ 11*(1017/1000) by norm_num)
  have ledger : -42/10+(86/100)*(y+z) ≤ (95/100)*g-22*(1017/1000)/g := by
    simp only [div_eq_mul_inv,one_mul] at saved pr ps ⊢
    linarith only [pr,ps,price,saved]
  rw [tr]
  refine ledger.trans (ma.trans ?_)
  nlinarith only [fac,hsin]

end
end DiskCovering.N26.Lower.Minimality
