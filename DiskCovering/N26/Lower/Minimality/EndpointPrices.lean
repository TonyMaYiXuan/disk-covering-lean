module

public import DiskCovering.N26.Lower.Exact.Threshold
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
meta import DiskCovering.N26.Lower.Exact.Threshold
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.EndpointPrices

open Exact.Interval.RationalTrig
noncomputable section

abbrev q : ℚ := 1000000000 / 234700091
abbrev t : ℚ := 7792 / 1000

def footprint (y : ℝ) : ℝ := Real.arctan (Real.sin y / ((q:ℝ)-Real.cos y))
def phiAt (price : ℚ) (y : ℝ) : ℝ := (q:ℝ)*Real.sin y/2 - (price:ℝ)*footprint y

def phi (y : ℝ) : ℝ := (q:ℝ)*Real.sin y/2 - (t:ℝ)*footprint y

def mid (l h : ℚ) := (l+h)/2
def err (l h : ℚ) := (h-l)/2
def sinLo (l h : ℚ) := (sinRadianBounds (mid l h)).1 - err l h
def sinHi (l h : ℚ) := (sinRadianBounds (mid l h)).2 + err l h
def cosLo (l h : ℚ) := (cosRadianBounds (mid l h)).1 - err l h
def cosHi (l h : ℚ) := (cosRadianBounds (mid l h)).2 + err l h

theorem cell_contains {l h : ℚ} {y : ℝ}
    (hm : |mid l h| ≤ 7) (hy : (l:ℝ) ≤ y ∧ y ≤ (h:ℝ)) :
    ((sinLo l h:ℝ) ≤ Real.sin y ∧ Real.sin y ≤ (sinHi l h:ℝ)) ∧
    ((cosLo l h:ℝ) ≤ Real.cos y ∧ Real.cos y ≤ (cosHi l h:ℝ)) := by
  have hrad : |y-(mid l h:ℝ)| ≤ (err l h:ℝ) := by
    rw [abs_le]; dsimp [mid,err]; push_cast; constructor <;> linarith [hy.1,hy.2]
  have hs := abs_le.mp ((Real.abs_sin_sub_sin_le y (mid l h:ℝ)).trans hrad)
  have hc := abs_le.mp ((Real.abs_cos_sub_cos_le y (mid l h:ℝ)).trans hrad)
  obtain ⟨hs₀,hs₁⟩ := sinRadian_enclosed (mid l h) hm
  obtain ⟨hc₀,hc₁⟩ := cosRadian_enclosed (mid l h) hm
  dsimp only [sinLo,sinHi,cosLo,cosHi]
  push_cast
  constructor <;> constructor <;> linarith [hs.1,hs.2,hc.1,hc.2]

/-- A proposed rational upper angle. Its validity is checked by comparing sine and
cosine on the positive tangent branch of the same footprint. -/
def upperAngle (l h price v w L : ℚ) : ℚ :=
  ((⌊((q*sinLo l h/2-v*h+w*l-L)/price)*10000000⌋ : ℤ) : ℚ)/10000000

def phiCell (price v w L l h : ℚ) : Bool :=
  let b := upperAngle l h price v w L
  let sb := (sinRadianBounds b).1
  let cb := (cosRadianBounds b).2
  decide (|mid l h| ≤ 7 ∧ 0 ≤ l ∧ h ≤ 3/2 ∧ 0 ≤ price ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ b ∧ b ≤ 1 ∧
    cosHi l h < q ∧ 0 ≤ sb ∧ sinHi l h*cb ≤ sb*(q-cosHi l h) ∧
    L ≤ q*sinLo l h/2-v*h+w*l-price*b)

private theorem phiCell_sound {price v w L l h : ℚ} (hv : phiCell price v w L l h = true)
    {y : ℝ} (hy : (l:ℝ) ≤ y ∧ y ≤ (h:ℝ)) : (L:ℝ) ≤ phiAt price y-(v:ℝ)*y+(w:ℝ)*y := by
  let b := upperAngle l h price v w L
  unfold phiCell at hv
  have hc := of_decide_eq_true hv
  change |mid l h| ≤ 7 ∧ 0 ≤ l ∧ h ≤ 3/2 ∧ 0 ≤ price ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ b ∧ b ≤ 1 ∧
    cosHi l h < q ∧ 0 ≤ (sinRadianBounds b).1 ∧
    sinHi l h*(cosRadianBounds b).2 ≤ (sinRadianBounds b).1*(q-cosHi l h) ∧
    L ≤ q*sinLo l h/2-v*h+w*l-price*b at hc
  obtain ⟨hm,hl,hh,hp0,hv0,hw0,hb0,hb1,hq,hsb,hprod,hprice⟩ := hc
  obtain ⟨⟨hsl,hsh⟩,⟨_,hch⟩⟩ := cell_contains hm hy
  have hbdom : |b| ≤ 7 := by rw [abs_of_nonneg hb0]; linarith
  have sb := (sinRadian_enclosed b hbdom).1
  have cb := (cosRadian_enclosed b hbdom).2
  have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hh' : (h:ℝ) ≤ 3/2 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hh
  have hb0' : (0:ℝ) ≤ b := by exact_mod_cast hb0
  have hb1' : (b:ℝ) ≤ 1 := by exact_mod_cast hb1
  have hq' : (cosHi l h:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hsb' : (0:ℝ) ≤ ((sinRadianBounds b).1:ℝ) := by exact_mod_cast hsb
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv0
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw0
  have hp'' : (0:ℝ) ≤ price := by exact_mod_cast hp0
  have hp' : (sinHi l h:ℝ)*((cosRadianBounds b).2:ℝ) ≤
      ((sinRadianBounds b).1:ℝ)*((q:ℝ)-(cosHi l h:ℝ)) := by exact_mod_cast hprod
  have hd : 0 < (q:ℝ)-Real.cos y := by linarith
  have hspos : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi
    (hl'.trans hy.1) (by linarith [hy.2,Real.pi_gt_three])
  have hbhalf : (b:ℝ) < Real.pi/2 := by linarith [Real.pi_gt_three]
  have hbn : -(Real.pi/2) < (b:ℝ) := by linarith [Real.pi_pos]
  have hbcos := Real.cos_pos_of_mem_Ioo ⟨hbn,hbhalf⟩
  have hangle : footprint y ≤ (b:ℝ) := by
    unfold footprint
    have hratio : Real.sin y / ((q:ℝ)-Real.cos y) ≤ Real.tan (b:ℝ) := by
      rw [Real.tan_eq_sin_div_cos]
      apply (div_le_div_iff₀ hd hbcos).2
      calc
        _ ≤ (sinHi l h:ℝ)*((cosRadianBounds b).2:ℝ) :=
          mul_le_mul hsh cb hbcos.le (hspos.trans hsh)
        _ ≤ _ := hp'
        _ ≤ Real.sin (b:ℝ)*((q:ℝ)-Real.cos y) :=
          mul_le_mul sb (by linarith) (by linarith) (hsb'.trans sb)
    have hh := Real.arctan_mono hratio
    rwa [Real.arctan_tan hbn hbhalf] at hh
  have hpr : (L:ℝ) ≤ (q:ℝ)*(sinLo l h:ℝ)/2-(v:ℝ)*(h:ℝ)+(w:ℝ)*(l:ℝ)-(price:ℝ)*(b:ℝ) := by
    exact_mod_cast hprice
  have hsin : (q : ℝ) * (sinLo l h : ℝ) / 2 ≤ (q : ℝ) * Real.sin y / 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsl (by norm_num [q] : 0 ≤ (q : ℝ))) (by norm_num)
  have hvy := mul_le_mul_of_nonneg_left hy.2 hv'
  have hwy := mul_le_mul_of_nonneg_left hy.1 hw'
  have hpy := mul_le_mul_of_nonneg_left hangle hp''
  unfold phiAt
  calc
    (L : ℝ) ≤ (q : ℝ) * (sinLo l h : ℝ) / 2 - (v : ℝ) * (h : ℝ) +
        (w : ℝ) * (l : ℝ) - (price : ℝ) * (b : ℝ) := hpr
    _ ≤ (q : ℝ) * Real.sin y / 2 - (v : ℝ) * y + (w : ℝ) * y -
        (price : ℝ) * footprint y :=
      sub_le_sub (add_le_add (sub_le_sub hsin hvy) hwy) hpy
    _ = _ := by ring

def sumCell (v w b H l h : ℚ) : Bool :=
  decide (|mid l h| ≤ 7 ∧ 0 ≤ b ∧ 0 ≤ v ∧ 0 ≤ w ∧ sinHi l h/2 + b*(1-cosLo l h)-v*l+w*h ≤ H)

private theorem sumCell_sound {v w b H l h : ℚ} (hh : sumCell v w b H l h = true)
    {s : ℝ} (hs : (l:ℝ) ≤ s ∧ s ≤ (h:ℝ)) :
    Real.sin s/2+(b:ℝ)*(1-Real.cos s)-(v:ℝ)*s+(w:ℝ)*s ≤ (H:ℝ) := by
  unfold sumCell at hh
  obtain ⟨hm,hb,hv,hw,hp⟩ := of_decide_eq_true hh
  obtain ⟨hS,hC⟩ := cell_contains hm hs
  have hprice : (sinHi l h:ℝ)/2+(b:ℝ)*(1-(cosLo l h:ℝ))-(v:ℝ)*(l:ℝ)+(w:ℝ)*(h:ℝ) ≤ (H:ℝ) := by
    exact_mod_cast hp
  have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
  linarith only [hprice,hS.2,mul_le_mul_of_nonneg_left hC.1 hb',
    mul_le_mul_of_nonneg_left hs.1 hv',mul_le_mul_of_nonneg_left hs.2 hw']

def tree (check : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => check l h
  | d+1, l, h => if check l h then true
      else tree check d l (mid l h) && tree check d (mid l h) h

theorem tree_sound {P : ℝ → Prop} {check : ℚ → ℚ → Bool}
    (hcheck : ∀ l h, check l h = true → ∀ x : ℝ, (l:ℝ) ≤ x ∧ x ≤ (h:ℝ) → P x)
    {d : ℕ} {l h : ℚ} (ht : tree check d l h = true)
    {x : ℝ} (hx : (l:ℝ) ≤ x ∧ x ≤ (h:ℝ)) : P x := by
  induction d generalizing l h with
  | zero => exact hcheck l h ht x hx
  | succ d ih =>
    by_cases hc : check l h = true
    · exact hcheck l h hc x hx
    · simp only [tree,hc,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ht
      by_cases hm : x ≤ (mid l h:ℝ)
      · exact ih ht.1 ⟨hx.1,hm⟩
      · exact ih ht.2 ⟨(lt_of_not_ge hm).le,hx.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified_cells :
    tree (phiCell t (383/1000) 0 (-32830/100000)) 17 0 (27/20) = true ∧
    tree (sumCell (383/1000) 0 (48448/100000) (39290/100000)) 17 0 (27/10) = true ∧
    tree (phiCell t (1613/10000) 0 (-1642/10000)) 17 0 (27/20) = true ∧
    tree (sumCell (1613/10000) 0 0 (274/1000)) 17 0 (27/10) = true := by
  native_decide

theorem combined_on_domain {price v w b L H Y T : ℚ} (hYT : 2*Y ≤ T)
    (hφ : tree (phiCell price v w L) 17 0 Y = true)
    (hsumCheck : tree (sumCell v w b H) 17 0 T = true)
    {y z : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (Y:ℝ)) (hz : z ∈ Set.Icc (0:ℝ) (Y:ℝ)) :
    (2:ℝ)*(L:ℝ)-(H:ℝ) ≤ phiAt price y+phiAt price z-Real.sin (y+z)/2-(b:ℝ)*(1-Real.cos (y+z)) := by
  have f (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (Y:ℝ)) : (L:ℝ) ≤ phiAt price x-(v:ℝ)*x+(w:ℝ)*x := by
    apply tree_sound (fun l h hc s hs => phiCell_sound hc hs) hφ
    simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] using (Set.mem_Icc.mp hx)
  have hsum : Real.sin (y+z)/2+(b:ℝ)*(1-Real.cos (y+z))-(v:ℝ)*(y+z)+(w:ℝ)*(y+z) ≤ (H:ℝ) := by
    apply tree_sound (fun l h hc s hs => sumCell_sound hc hs) hsumCheck
    have htop : (2:ℝ)*(Y:ℝ) ≤ (T:ℝ) := by exact_mod_cast hYT
    push_cast
    constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
  linarith only [f y hy,f z hz,hsum]

theorem combined {price v w b L H : ℚ}
    (hφ : tree (phiCell price v w L) 17 0 (27/20) = true)
    (hsumCheck : tree (sumCell v w b H) 17 0 (27/10) = true)
    {y z : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (27/20)) (hz : z ∈ Set.Icc (0:ℝ) (27/20)) :
    (2:ℝ)*(L:ℝ)-(H:ℝ) ≤ phiAt price y+phiAt price z-Real.sin (y+z)/2-(b:ℝ)*(1-Real.cos (y+z)) :=
  by
    apply combined_on_domain (by norm_num) hφ hsumCheck
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using hy
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using hz

/-- Both real endpoint inequalities hold throughout the original two-radius square. -/
theorem price_on_square {y z : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) (27/20)) (hz : z ∈ Set.Icc (0:ℝ) (27/20)) :
    (-2176:ℝ)/1000 ≤ phi y+phi z-Real.sin (y+z)/2 -
      11263/10000-(48448/100000)*(1-Real.cos (y+z)) ∧
    (-2176:ℝ)/1000 ≤ phi y+phi z-Real.sin (y+z)/2-Real.pi/2 := by
  have h₁ := combined verified_cells.1 verified_cells.2.1 hy hz
  have h₂ := combined verified_cells.2.2.1 verified_cells.2.2.2 hy hz
  change _ ≤ phi y+phi z-_ - _ at h₁ h₂
  push_cast at h₁ h₂
  constructor <;> linarith [Real.pi_lt_d20]

private def apexCell (l h : ℚ) : Bool :=
  decide (|mid l h| ≤ 7 ∧ 0 ≤ l ∧ h ≤ 5/2 ∧
    sinHi l h*(1+cosHi l h)+h/2-4*(24224/100000)*(max 0 (sinLo l h))^2 ≤ 11263/10000)

private theorem apexCell_sound {l h : ℚ} (hc : apexCell l h = true)
    {x : ℝ} (hx : (l:ℝ) ≤ x ∧ x ≤ (h:ℝ)) :
    Real.sin x*(1+Real.cos x)+x/2 - 4*(24224/100000)*(Real.sin x)^2 ≤ 11263/10000 := by
  unfold apexCell at hc
  obtain ⟨hm,hl,hh,hpriced⟩ := of_decide_eq_true hc
  obtain ⟨hS,hC⟩ := cell_contains hm hx
  have hlo : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  have hhi : (h:ℝ) ≤ 5/2 := by
    have hreal := (Rat.cast_le (K := ℝ)).2 hh
    push_cast at hreal
    exact hreal
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (hlo.trans hx.1)
    (by linarith [hx.2,Real.pi_gt_three])
  have hbot := max_le hs hS.1
  have hsq := mul_self_le_mul_self (le_max_left 0 (sinLo l h:ℝ)) hbot
  have ha := mul_le_mul hS.2 (add_le_add_left hC.2 (1:ℝ))
    (by linarith [Real.neg_one_le_cos x] : 0 ≤ Real.cos x+1) (hs.trans hS.2)
  have hh' : (sinHi l h:ℝ)*(1+(cosHi l h:ℝ))+(h:ℝ)/2 -
      4*(24224/100000)*(max 0 (sinLo l h:ℝ))^2 ≤ 11263/10000  := by
    have hreal := (Rat.cast_le (K := ℝ)).2 hpriced
    push_cast at hreal
    exact hreal
  rw [add_comm (Real.cos x), add_comm (↑(cosHi l h) : ℝ)] at ha
  nlinarith only [hh',ha,hx.2,hsq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem apex_checked : tree apexCell 17 0 (5/2) = true := by native_decide

theorem apex_price {x : ℝ} (hx : x∈Set.Icc (0:ℝ) (5/2)) :
    Real.sin x*(1+Real.cos x)+x/2-4*(24224/100000)*(Real.sin x)^2 ≤ 11263/10000 := by
  apply tree_sound (fun l h hc s hs => apexCell_sound hc hs) apex_checked
  simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] using (Set.mem_Icc.mp hx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem polygon_cell_checks :
    tree (phiCell 16 0 (22/100) (-155/100)) 17 0 (27/20) = true ∧
    tree (sumCell 0 (22/100) 0 (9/10)) 17 0 (27/10) = true ∧
    tree (phiCell (23/2) 0 0 (-78/100)) 17 0 (27/20) = true := by
  native_decide

theorem polygon_endpoint_prices {y z : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) (27/20)) (hz : z ∈ Set.Icc (0:ℝ) (27/20)) :
    -4 ≤ phiAt 16 y+phiAt 16 z-Real.sin (y+z)/2 ∧
    (-206:ℝ)/100 ≤ phiAt (23/2) y+phiAt (23/2) z-Real.sin (y+z)/2 := by
  have h₁ := combined polygon_cell_checks.1 polygon_cell_checks.2.1 hy hz
  have h₂ (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (27/20)) : (-78:ℝ)/100 ≤ phiAt (23/2) x := by
    have hq : ((-78/100:ℚ):ℝ) ≤ phiAt (23/2) x - ((0:ℚ):ℝ)*x+((0:ℚ):ℝ)*x := by
      apply tree_sound (fun l h hc s hs => phiCell_sound hc hs) polygon_cell_checks.2.2
      simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] using (Set.mem_Icc.mp hx)
    simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,zero_mul,sub_zero,add_zero] using hq
  push_cast at h₁
  constructor <;> linarith [h₂ y hy,h₂ z hz,Real.sin_le_one (y+z)]

private def radLower (l h : ℚ) : ℚ :=
  (Nat.sqrt (Int.toNat ⌊(q^2+1-2*q*cosHi l h)*10^10⌋) : ℚ)/10^5

private def rootCell (l h : ℚ) : Bool :=
  let u := radLower l h
  let m := q-1
  decide (|mid l h| ≤ 7 ∧ 0 < u ∧ u^2 ≤ q^2+1-2*q*cosHi l h ∧
    -21/10 ≤ (95/100)*m/2+(95/100)*(45/100)*(u-m)-11*(1017/1000)/u-(86/100)*h)

private theorem rootCell_sound {l h : ℚ} (hc : rootCell l h = true)
    {y : ℝ} (hy : (l:ℝ) ≤ y ∧ y ≤ (h:ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hs : r^2=(q:ℝ)^2+1-2*(q:ℝ)*Real.cos y) :
    (-21:ℝ)/10 ≤ (95/100)*((q:ℝ)-1)/2+(95/100)*(45/100)*(r-((q:ℝ)-1))
      -11*(1017/1000)/r-(86/100)*y := by
  let u := radLower l h
  unfold rootCell at hc
  obtain ⟨hm,hpos,hsq,price⟩ := of_decide_eq_true hc
  have hup : 0 < (u:ℝ) := by exact_mod_cast hpos
  have h₀ : (u:ℝ)^2 ≤ (q:ℝ)^2+1-2*(q:ℝ)*(cosHi l h:ℝ) := by exact_mod_cast hsq
  have hh := (cell_contains hm hy).2.2
  have hex : (u:ℝ)^2 ≤ r^2 := by
    nlinarith only [h₀,hs,mul_le_mul_of_nonneg_left hh (show 0≤(q:ℝ) by norm_num [q])]
  have hu : (u:ℝ) ≤ r := by
    by_contra! hbad
    nlinarith only [hex,mul_self_lt_mul_self hr hbad]
  have p : (-21:ℝ)/10 ≤ (95/100)*((q:ℝ)-1)/2+(95/100)*(45/100)*((u:ℝ)-((q:ℝ)-1))
      -11*(1017/1000)/(u:ℝ)-(86/100)*(h:ℝ)  := by
    have hreal := (Rat.cast_le (K := ℝ)).2 price
    push_cast at hreal
    simpa only [q, u, Rat.cast_div, Rat.cast_ofNat] using hreal
  have hi := div_le_div_of_nonneg_left (show (0:ℝ)≤11*(1017/1000) by norm_num) hup hu
  linarith only [p,hu,hi,hy.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem original_ear_checks :
    tree (phiCell 11 0 (65/1000) (-608/1000)) 17 0 (27/20) = true ∧
    tree (sumCell 0 (65/1000) 0 (608/1000)) 17 0 (27/10) = true ∧
    tree (phiCell 11 (83/1000) (86/100) (-142/1000)) 17 0 (27/20) = true ∧
    tree (phiCell 11 (83/1000) 0 (-742/1000)) 17 0 (27/20) = true ∧
    tree (sumCell (83/1000) 0 0 (378/1000)) 17 0 (27/10) = true ∧
    tree rootCell 17 0 (27/20) = true := by native_decide

/-- Ordinary shoelace rows at slope eleven, with an additional refund at a
named endpoint. The latter refund uses this endpoint's actual footprint parameter. -/
theorem ear_adjacent_prices {y z : ℝ} (hy : y∈Set.Icc (0:ℝ) (27/20))
    (hz : z∈Set.Icc (0:ℝ) (27/20)) :
    (-1824:ℝ)/1000 ≤ phiAt 11 y+phiAt 11 z-Real.sin (y+z)/2 ∧
    (-1262:ℝ)/1000 ≤ phiAt 11 y+phiAt 11 z-Real.sin (y+z)/2+(86/100)*y := by
  have hh := combined original_ear_checks.1 original_ear_checks.2.1 hy hz
  have hc {x : ℝ} (hx : x∈Set.Icc (0:ℝ) (27/20)) : ((0:ℚ):ℝ) ≤ x ∧ x ≤ ((27/20:ℚ):ℝ) := by
    push_cast; exact hx
  have h₁ := tree_sound (P := fun x => ((-142/1000:ℚ):ℝ) ≤ phiAt 11 x-
    ((83/1000:ℚ):ℝ)*x+((86/100:ℚ):ℝ)*x)
    (fun l h hc x hx => phiCell_sound hc hx) original_ear_checks.2.2.1 (hc hy)
  have h₂ := tree_sound (P := fun x => ((-742/1000:ℚ):ℝ) ≤ phiAt 11 x-
    ((83/1000:ℚ):ℝ)*x+((0:ℚ):ℝ)*x)
    (fun l h hc x hx => phiCell_sound hc hx) original_ear_checks.2.2.2.1 (hc hz)
  have h₃ := tree_sound (P := fun s => Real.sin s/2+
    ((0:ℚ):ℝ)*(1-Real.cos s)-((83/1000:ℚ):ℝ)*s+((0:ℚ):ℝ)*s ≤ ((378/1000:ℚ):ℝ))
    (fun l h hc s hs => sumCell_sound hc hs) original_ear_checks.2.2.2.2.1
    (x := y+z) (by push_cast; constructor <;> linarith [hy.1,hy.2,hz.1,hz.2])
  push_cast at hh h₁ h₂ h₃
  constructor <;> linarith only [hh,h₁,h₂,h₃]

theorem ear_radius_price {y r : ℝ} (hy : y∈Set.Icc (0:ℝ) (27/20))
    (hr : 0 ≤ r) (hs : r^2=(q:ℝ)^2+1-2*(q:ℝ)*Real.cos y) :
    (-21:ℝ)/10 ≤ (95/100)*((q:ℝ)-1)/2+(95/100)*(45/100)*(r-((q:ℝ)-1))-
      11*(1017/1000)/r-(86/100)*y := by
  have hh := tree_sound (P := fun x => ∀ r : ℝ,0 ≤ r → r^2=(q:ℝ)^2+1-2*(q:ℝ)*Real.cos x →
      (-21:ℝ)/10 ≤ (95/100)*((q:ℝ)-1)/2+(95/100)*(45/100)*(r-((q:ℝ)-1))-
        11*(1017/1000)/r-(86/100)*x)
    (fun l h hc x hx r hr hs => rootCell_sound hc hx hr hs) original_ear_checks.2.2.2.2.2
    (x := y) (by push_cast; exact hy)
  exact hh r hr hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eighteen_checked :
    tree (phiCell 18 0 (26/100) (-1958/1000)) 17 0 (27/20) = true ∧
    tree (sumCell 0 (26/100) 0 (979/1000)) 17 0 (27/10) = true := by native_decide

/-- Slope eighteen pays eleven ordinary edges when two original ears are removed. -/
theorem eighteen_price {y z : ℝ} (hy : y∈Set.Icc (0:ℝ) (27/20)) (hz : z∈Set.Icc (0:ℝ) (27/20)) :
    (-4895:ℝ)/1000 ≤ phiAt 18 y+phiAt 18 z-Real.sin (y+z)/2 := by
  have H := combined eighteen_checked.1 eighteen_checked.2 hy hz
  push_cast at H
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem extended_raw_checks :
    tree (phiCell 16 0 (22/100) (-155/100)) 17 0 (3/2) = true ∧
    tree (sumCell 0 (22/100) 0 (9/10)) 17 0 3 = true ∧
    tree (phiCell 18 0 (26/100) (-1958/1000)) 17 0 (3/2) = true ∧
    tree (sumCell 0 (26/100) 0 (979/1000)) 17 0 3 = true := by native_decide

/-- Prices on the entire unit-disk radius domain, without a wall at U. -/
theorem extended_raw_prices {y z : ℝ} (hy : y∈Set.Icc (0:ℝ) (3/2)) (hz : z∈Set.Icc (0:ℝ) (3/2)) :
    -4 ≤ phiAt 16 y+phiAt 16 z-Real.sin (y+z)/2 ∧
    (-4895:ℝ)/1000 ≤ phiAt 18 y+phiAt 18 z-Real.sin (y+z)/2 := by
  have hy' : y ∈ Set.Icc (0:ℝ) (((3/2:ℚ):ℝ)) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hy
  have hz' : z ∈ Set.Icc (0:ℝ) (((3/2:ℚ):ℝ)) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hz
  have a := combined_on_domain (by norm_num) extended_raw_checks.1 extended_raw_checks.2.1 hy' hz'
  have b := combined_on_domain (by norm_num) extended_raw_checks.2.2.1 extended_raw_checks.2.2.2 hy' hz' 
  push_cast at a b
  constructor <;> linarith

end
end DiskCovering.N26.Lower.Minimality.EndpointPrices
