module

public import DiskCovering.N30.Lower.Classification.ShortCapsInterior
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.Classification.ShortCapsInterior
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqDist_eq sqNorm_nonneg vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem chart (i : Fin D.B) (t : ℕ) (hU : D.rho<upperRadius) :
    let a := point D i t
    let b := point D i (t+1)
    ∃ α β : ℝ, DiskCovering.Geometry.Basic.SignedAngle.value a b=β-α ∧ 0<length a ∧ 0<length b ∧
      |α|≤11/50 ∧ |β|≤11/50 ∧ (length a)^2+1-upperRadius^2≤2*length a*Real.cos α ∧
      (length b)^2+1-upperRadius^2≤2*length b*Real.cos β := by
  simp only [point,path_step]
  exact switch_phases D hU (path D i t)

/-- Coupling of the first and last actual switch of a two- or three-step short cap.
The inner owner spends at most 11/25 radians across its two charts. -/
theorem footprint {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    (hk : k=2 ∨ k=3) (hU : D.rho < upperRadius) :
    let a := point D i 0
    let b := point D i k
    let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
    let h := Real.sqrt (length a*length b)
    h^2+1-upperRadius^2 ≤ 2*h*Real.cos (max 0 (d/2-(k-1:ℕ)*(11/50))) := by
  let a := point D i 0
  let b := point D i k
  let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
  let h := Real.sqrt (length a*length b)
  have hn : k-1+1=k := by omega
  obtain ⟨α,β,hg,ha,_,hα,hβ,hA,_⟩ := chart D i 0 hU
  obtain ⟨γ,δ,hv,_,hb,hγ,hδ,_,hB⟩ := chart D i (k-1) hU
  rw [hn] at hv hb hB
  have hmean := mean_radius_budget ha hb (hα.trans (by norm_num)) (hδ.trans (by norm_num)) hA hB
  have hshort : k≤11 := by omega
  have hj := no_jump D hU hshort P
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at hj
  rw [←Finset.sum_div] at hj
  have hh := (div_left_inj₀ (by positivity : 2*Real.pi ≠ 0)).mp hj
  have hrest : d ≤ δ-α+(k-1:ℕ)*(11/25:ℝ) := by
    rcases hk with rfl|rfl
    · norm_num [Finset.sum_range_succ] at hh hv ⊢
      dsimp [d,a,b]
      linarith only [hh,hg,hv,(abs_le.mp hβ).2,(abs_le.mp hγ).1]
    · have h₁ := (switch_angle_budget_sharp D hU (path D i 1)).1
      have hm : DiskCovering.Geometry.Basic.SignedAngle.value (point D i 1) (point D i 2) ≤ 11/25 := by
        change DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner (path D i 1)))
          (D.center (D.boundary.owner (path D i (1+1)))) ≤ 11/25
        rw [path_step D i 1]
        exact (abs_le.mp h₁).2
      norm_num [Finset.sum_range_succ] at hh hv ⊢
      dsimp [d,a,b]
      linarith only [hh,hg,hv,hm,(abs_le.mp hβ).2,(abs_le.mp hγ).1]
  have hle : max 0 (d/2-(k-1:ℕ)*(11/50:ℝ)) ≤ |(δ-α)/2| :=
    max_le (abs_nonneg _) (by linarith only [hrest,le_abs_self ((δ-α)/2)])
  have hbd : |(δ-α)/2| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hα).1,(abs_le.mp hα).2,
      (abs_le.mp hδ).1,(abs_le.mp hδ).2,Real.pi_gt_d2]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (le_max_left 0 _) hbd hle
  rw [Real.cos_abs] at hc
  exact hmean.trans (mul_le_mul_of_nonneg_left hc (by positivity))

structure RodPrice where
  span : ℕ
  slope : ℚ
  loss : ℚ

namespace RodPrice

def cosUpper (w : RodPrice) (l : ℚ) : ℚ :=
  (Exact.Interval.RationalTrig.cosRadianBounds (max 0 (l/2-(w.span-1:ℕ)*(11/50)))).2

def leaf (w : RodPrice) (l u : ℚ) : Bool :=
  let c := w.cosUpper l
  let b := DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  let z := 2*b^2*max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2)
  let y := w.loss-w.slope*u+b^2*DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor l
  decide (c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b < b^2+1-upperRadiusQ^2 ∧ 0<y ∧
    (4*upperRadiusQ^2 < y ∨ (8*upperRadiusQ^2≤z ∧ z*(4*upperRadiusQ^2-z/4)<y^2))))

def check (w : RodPrice) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => w.leaf l u
  | k+1,l,u => w.leaf l u || (check w k l ((l+u)/2) && check w k ((l+u)/2) u)

def accepted (w : RodPrice) : Bool :=
  decide (1≤w.slope ∧ 4*upperRadiusQ^2<w.loss) && w.check 18 0 (6/5)

def slots : Fin 6 → RodPrice := ![⟨2,1.31,0.72⟩,⟨2,1.107,0.54760⟩,⟨2,1,0.468⟩,
  ⟨2,1.3067,0.707⟩,⟨2,1.4216,0.815⟩,⟨3,1.4216,1.11⟩]

theorem slots_accepted (j : Fin 6) : (slots j).accepted=true := by
  revert j; native_decide

private theorem leaf_sound {w : RodPrice} {l u : ℚ} {p q : Point} {r : ℝ} (hc : w.leaf l u=true)
    (hl : 0≤l) (hu : u≤6/5) (hgl : (l:ℝ)≤DiskCovering.Geometry.Basic.SignedAngle.value p q)
    (hgu : DiskCovering.Geometry.Basic.SignedAngle.value p q≤(u:ℝ)) (hr : 0≤r) (hR : r≤upperRadius) (hm : 0≤w.slope)
    (hfoot : let h := Real.sqrt (length p*length q)
      h^2+1-upperRadius^2≤2*h*Real.cos (max 0 (DiskCovering.Geometry.Basic.SignedAngle.value p q/2-(w.span-1:ℕ)*(11/50)))) :
    Real.sqrt (sqDist p q*((2*r)^2-sqDist p q/4)) <
      (w.loss:ℝ)-(w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value p q+cross p q := by
  let d := DiskCovering.Geometry.Basic.SignedAngle.value p q
  let x := sqDist p q
  let h := Real.sqrt (length p*length q)
  let c := w.cosUpper l
  let b := DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  let z := 2*b^2*max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2)
  let y := w.loss-w.slope*u+b^2*DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor l
  have htest : c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b < b^2+1-upperRadiusQ^2 ∧ 0<y ∧
      (4*upperRadiusQ^2<y ∨ (8*upperRadiusQ^2≤z ∧ z*(4*upperRadiusQ^2-z/4)<y^2))) :=
    of_decide_eq_true hc
  have hlR : 0 ≤ (l:ℝ) := Rat.cast_nonneg.mpr hl
  have huR : (u:ℝ)≤6/5 := by simpa using (Rat.cast_le (K := ℝ)).2 hu
  have hl7 : |l|≤7 := by rw [abs_of_nonneg hl]; exact_mod_cast (show (l:ℝ)≤7 by linarith)
  let t : ℚ := max 0 (l/2-(w.span-1:ℕ)*(11/50))
  let a : ℝ := max 0 (d/2-(w.span-1:ℕ)*(11/50))
  have ht0 : (0:ℚ)≤t := le_max_left _ _
  have ht : (t:ℝ)≤a := by
    dsimp [t,a]
    push_cast
    exact max_le_max_left _ (by linarith only [hgl])
  have ha : a≤6/5 := by
    apply max_le (by norm_num)
    have hk : 0≤((w.span-1:ℕ):ℝ) := Nat.cast_nonneg _
    dsimp [d]
    linarith only [hgu,huR,hk]
  have ht7 : |t|≤7 := by rw [abs_of_nonneg ht0]; exact_mod_cast (show (t:ℝ)≤7 by linarith)
  have hcos := (Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr ht0)
    (ha.trans (by linarith [Real.pi_gt_d2])) ht).trans (Exact.Interval.RationalTrig.cosRadian_enclosed t ht7).2
  have h₀ : 0≤h := Real.sqrt_nonneg _
  have hs : h^2=length p*length q := Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have he : h^2+1-upperRadius^2 ≤ 2*h*(c:ℝ) :=
    hfoot.trans (mul_le_mul_of_nonneg_left hcos (by linarith))
  rcases htest with himp | hrow
  · have hbad : (c:ℝ)^2<1-(upperRadiusQ:ℝ)^2 := by exact_mod_cast himp
    unfold upperRadius at he
    nlinarith only [hbad,he,sq_nonneg (h-(c:ℝ))]
  have hb : 0 ≤ (b:ℝ) := Rat.cast_nonneg.mpr hrow.1
  have hbc : (b:ℝ) ≤ (c:ℝ) := Rat.cast_le.mpr hrow.2.1
  have hstrict : 2*(c:ℝ)*(b:ℝ)<(b:ℝ)^2+1-(upperRadiusQ:ℝ)^2 := by exact_mod_cast hrow.2.2.1
  have hbh : (b:ℝ)≤h := by
    by_contra! hh
    have hprod := mul_nonneg (sub_nonneg.mpr hh.le) (show 0≤2*(c:ℝ)-h-(b:ℝ) by linarith)
    change _ ≤ 2*h*(c:ℝ) at he
    unfold upperRadius at he
    nlinarith only [hprod,he,hstrict]
  have hprod : (b:ℝ)^2 ≤ length p*length q := (pow_le_pow_left₀ hb hbh 2).trans_eq hs
  have hsin := (Exact.Interval.RationalTrig.sinRadian_enclosed l hl7).1.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤(l:ℝ))
      (by linarith [Real.pi_gt_d2]) hgl)
  have hsp : (DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor l:ℝ) ≤ Real.sin d := by
    dsimp only [DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor]
    push_cast
    exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi (hlR.trans hgl) (by linarith [Real.pi_gt_d2])) hsin
  have hcross := mul_le_mul hprod hsp (Rat.cast_nonneg.mpr (le_max_left _ _))
    (mul_nonneg (length_nonneg _) (length_nonneg _))
  change _ ≤ length p*length q*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value p q) at hcross
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at hcross
  have hcost : (y:ℝ) ≤ (w.loss:ℝ)-(w.slope:ℝ)*d+cross p q := by
    dsimp only [y]
    push_cast
    linarith only [hcross,mul_le_mul_of_nonneg_left hgu (Rat.cast_nonneg.mpr hm)]
  apply lt_of_lt_of_le _ hcost
  have hx : 0 ≤ x := sqNorm_nonneg (vsub p q)
  rcases hrow.2.2.2.2 with hcheap | ⟨hzz,hprice⟩
  · have hh : 4*(upperRadiusQ:ℝ)^2<(y:ℝ) := by exact_mod_cast hcheap
    exact (DiskCovering.N30.Lower.Classification.ShortCaps.Price.lens_coarse hx hr hR).trans_lt hh
  · have hcos' := (Real.cos_le_cos_of_nonneg_of_le_pi hlR (by linarith [Real.pi_gt_d2])
        hgl).trans (Exact.Interval.RationalTrig.cosRadian_enclosed l hl7).2
    have hgap : ((max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2):ℚ):ℝ) ≤ 1-Real.cos d := by
      push_cast
      exact max_le (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith only [hcos'])
    have hp := mul_le_mul hprod hgap (Rat.cast_nonneg.mpr (le_max_left _ _))
      (mul_nonneg (length_nonneg _) (length_nonneg _))
    have hd := sqDist_eq p q
    rw [DiskCovering.Geometry.Basic.SignedAngle.gram_value,←length_sq,←length_sq] at hd
    have hzx : (z:ℝ)≤x := by
      dsimp only [z,x]
      push_cast at hp ⊢
      dsimp only [d] at hp
      nlinarith only [hp,hd,sq_nonneg (length p-length q)]
    have hzR : 8*(upperRadiusQ:ℝ)^2≤(z:ℝ) := by exact_mod_cast hzz
    have hyR : (z:ℝ)*(4*(upperRadiusQ:ℝ)^2-(z:ℝ)/4)<(y:ℝ)^2 := by exact_mod_cast hprice
    apply (Real.sqrt_lt' (Rat.cast_pos.mpr hrow.2.2.2.1)).mpr
    have hh := mul_nonneg (sub_nonneg.mpr hzx)
      (show 0≤x+(z:ℝ)-16*(upperRadiusQ:ℝ)^2 by linarith)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR 2) hx
    unfold upperRadius at hsq
    change x*((2*r)^2-x/4) < (y:ℝ)^2
    nlinarith only [hh,hsq,hyR]

theorem check_sound {w : RodPrice} (depth : ℕ) {l u : ℚ} {p q : Point} {r : ℝ}
    (hc : w.check depth l u=true) (hl : 0≤l) (hu : u≤6/5)
    (hgl : (l:ℝ)≤DiskCovering.Geometry.Basic.SignedAngle.value p q) (hgu : DiskCovering.Geometry.Basic.SignedAngle.value p q≤(u:ℝ))
    (hr : 0≤r) (hR : r≤upperRadius) (hm : 0≤w.slope)
    (hf : let h := Real.sqrt (length p*length q)
      h^2+1-upperRadius^2≤2*h*Real.cos (max 0 (DiskCovering.Geometry.Basic.SignedAngle.value p q/2-(w.span-1:ℕ)*(11/50)))) :
    Real.sqrt (sqDist p q*((2*r)^2-sqDist p q/4)) <
      (w.loss:ℝ)-(w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value p q+cross p q := by
  induction depth generalizing l u with
  | zero => exact leaf_sound hc hl hu hgl hgu hr hR hm hf
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp hc with h | h
    · exact leaf_sound h hl hu hgl hgu hr hR hm hf
    obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp h
    have hlu := Rat.cast_le.mp (hgl.trans hgu)
    by_cases hmid : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ (((l+u)/2 : ℚ):ℝ)
    · exact ih hleft hl (by linarith) hgl hmid
    · exact ih hright (by linarith) hu (le_of_not_ge hmid) hgu

theorem marked_rods {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    (hk : k=2 ∨ k=3) (hU : D.rho < upperRadius) (w : RodPrice) (hw : w.accepted=true)
    (hspan : w.span=k) :
    let a := point D i 0
    let b := point D i k
    (w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b-(w.loss:ℝ) <
      cross a (D.center P.middle)+cross (D.center P.middle) b := by
  obtain ⟨hh,hcheck⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hm,hcheap⟩ : 1≤w.slope ∧ 4*upperRadiusQ^2<w.loss := of_decide_eq_true hh
  let a := point D i 0
  let b := point D i k
  let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
  let x := sqDist a b
  have hfar := endpoint_angle D P hU
  change |d| < 6/5 at hfar
  have hle : Real.sqrt (x*((2*D.rho)^2-x/4)) < (w.loss:ℝ)-(w.slope:ℝ)*d+cross a b := by
    by_cases hd : 0≤d
    · exact check_sound 18 hcheck (by norm_num) (by norm_num) (by simpa using hd)
        (by simpa using (abs_lt.mp hfar).2.le) D.radius_nonneg hU.le (by linarith)
        (by simpa only [hspan] using footprint D P hk hU)
    · have hd' := le_of_not_ge hd
      have upper (v : Fin D.m) : length (D.center v) ≤ 1 := by
        nlinarith [D.radial_wall v,length_sq (D.center v),sq_nonneg D.rho,
          sq_nonneg (length (D.center v)-1)]
      have hab : length a*length b ≤ 1 :=
        (mul_le_mul (upper _) (upper _) (length_nonneg b) (by norm_num)).trans_eq (one_mul _)
      have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hd' (by linarith [(abs_lt.mp hfar).1,Real.pi_gt_d2])
      have hsin := Real.sin_le (neg_nonneg.mpr hd')
      rw [Real.sin_neg] at hsin
      have hcross := mul_le_mul_of_nonpos_right hab hs
      have hdet := DiskCovering.Geometry.Basic.SignedAngle.cross_value a b
      change cross a b = length a*length b*Real.sin d at hdet
      have hh' : 4*(upperRadiusQ:ℝ)^2 < (w.loss:ℝ) := by exact_mod_cast hcheap
      have hx : 0≤x := sqNorm_nonneg (vsub a b)
      have hroot := DiskCovering.N30.Lower.Classification.ShortCaps.Price.lens_coarse hx D.radius_nonneg hU.le
      change _ ≤ 4*(upperRadiusQ:ℝ)^2 at hroot
      have hm' : (1:ℝ)≤(w.slope:ℝ) := by exact_mod_cast hm
      have hneg := mul_le_mul_of_nonpos_right hm' hd'
      linarith only [hroot,hh',hcross,hdet,hsin,hneg]
  have hbridge := bridge_area D P
  dsimp only at hbridge
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at hbridge
  change cross a b - Real.sqrt (x*((2*D.rho)^2-x/4)) ≤
    cross a (D.center P.middle)+cross (D.center P.middle) b at hbridge
  dsimp only
  change (w.slope:ℝ)*d-(w.loss:ℝ) < _
  linarith only [hle,hbridge]

end RodPrice
end
end DiskCovering.N30.Lower.Classification.ShortCaps
