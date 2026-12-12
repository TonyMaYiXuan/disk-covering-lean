module

public import DiskCovering.N26.Lower.Residual.StarPrices
public import DiskCovering.Exact.Interval.InverseTrigUpper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open Geometry.Basic (cross length length_sq sqDist_eq)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.N26.Lower.Minimality Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

/-- The actual seventeen original footprints force a lower bound on their own
covering radius. In particular the radial wall tightens the upper bound on
every owner radius even when the covering radius varies below the working cap. -/
theorem radius_lower_of_le {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ<1/2) (hB : C.count≤17) : (18:ℝ)/100<ρ := by
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin C.count) _ => C.halfArc_le_arcsin h hρ i)
  rw [C.halfArc_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  by_contra! hn
  have check : Exact.Interval.InverseTrigUpper.asinCheck (18/100) (183/1000)=true := by decide +kernel
  have hasin := Exact.Interval.InverseTrigUpper.asin_sound check
    (show ρ≤((18/100:ℚ):ℝ) by simpa only [Rat.cast_div,Rat.cast_ofNat] using hn)
  push_cast at hasin
  have cg : (C.count:ℝ)≤17 := by exact_mod_cast hB
  have bound := (mul_le_mul_of_nonneg_left hasin (Nat.cast_nonneg C.count)).trans
    (mul_le_mul_of_nonneg_right cg (by norm_num : 0≤(183:ℝ)/1000))
  linarith only [ht,bound,Real.pi_gt_d20]

theorem seventeen_radius_lower {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ<1/2) (hB : C.count=17) : (18:ℝ)/100<ρ :=
  radius_lower_of_le C h hρ hB.le

theorem owner_normalized_of_le {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hB : C.count≤17) (i : Fin C.count) :
    length (c (C.owner i))/workingUpper∈Set.Icc (13/4:ℝ) (21/5) := by
  obtain ⟨lo,_⟩ := owner_bounds_at_cap C h hρ i
  have high := h.radial_wall (C.owner i)
  have low := radius_lower_of_le C h (hρ.trans_lt workingUpper_lt_half) hB
  have ℓ := length_sq (c (C.owner i))
  constructor
  · apply (le_div_iff₀ workingUpper_pos).2
    norm_num [workingUpper] at lo ⊢
    linarith
  · apply (div_le_iff₀ workingUpper_pos).2
    by_contra! hh
    have hs := mul_self_lt_mul_self (show 0≤21/5*workingUpper by positivity) hh
    have ht := mul_self_lt_mul_self (show 0≤(18:ℝ)/100 by norm_num) low
    norm_num [workingUpper] at hs
    nlinarith only [high,ℓ,hs,ht]

theorem owner_normalized_interval {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hB : C.count=17) (i : Fin C.count) :
    length (c (C.owner i))/workingUpper∈Set.Icc (13/4:ℝ) (21/5) :=
  owner_normalized_of_le C h hρ hB.le i

private theorem negative_cap_scalar {t y : ℝ} (ht : 0≤t) (circle : t^2+y^2=1) :
    t*(1+y)+(153/125)*t-(5/42)*t^3 ≤ 2*(taxT:ℝ) := by
  have tangent := mul_nonneg (sq_nonneg (t-93/100)) (show 0≤t+2*(93/100) by linarith)
  norm_num [taxT]
  nlinarith only [tangent,sq_nonneg (2*t-5*y),sq_nonneg (58800*t-53623),circle]

private theorem negative_wedge {X s c t δ : ℝ}
    (hlo : (13:ℝ)/4≤X) (hhi : X≤21/5) (hs : 0≤s) (hc : s^2+c^2=1)
    (hl : X*s≤t) (ht : t≤1) (hδ : 2*s≤δ) :
    X^2*s*c-(circlePrice:ℝ)*δ ≤ (153/125)*t-(5/42)*t^3 := by
  let b := X*s
  have hb : 0≤b := mul_nonneg (by linarith) hs
  have hbt : b≤t := hl
  have htb : 0≤t-b := sub_nonneg.mpr hbt
  have hc' : c≤1-s^2/2 := by nlinarith only [hc,sq_nonneg (1-c)]
  have hcoef : X^2-2*(circlePrice:ℝ)≤(153/125)*X := by
    norm_num [circlePrice]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0≤21/5+X-153/125 by linarith)]
  have habs : X^2*s*c-(circlePrice:ℝ)*δ ≤ (153/125)*b-(5/42)*b^3 := by
    have hC : 0≤(circlePrice:ℝ) := by norm_num [circlePrice]
    have cosine := mul_le_mul_of_nonneg_left hc' (mul_nonneg (sq_nonneg X) hs)
    have angle := mul_le_mul_of_nonneg_left hδ hC
    have linear := mul_le_mul_of_nonneg_right hcoef hs
    have cubic : (5/42)*b^3 ≤ X^2*s^3/2 := by
      calc (5/42)*b^3 = X*((5/42)*X^2*s^3) := by dsimp only [b]; ring
        _ ≤ (21/5)*((5/42)*X^2*s^3) := mul_le_mul_of_nonneg_right hhi (by positivity)
        _ = _ := by ring
    calc X^2*s*c-(circlePrice:ℝ)*δ ≤ X^2*s*(1-s^2/2)-(circlePrice:ℝ)*(2*s) :=
        sub_le_sub cosine angle
      _ = (X^2-2*(circlePrice:ℝ))*s-X^2*s^3/2 := by ring
      _ ≤ ((153/125)*X)*s-(5/42)*b^3 := sub_le_sub linear cubic
      _ = _ := by dsimp only [b]; ring
  apply habs.trans
  have h1 : b^2≤1 := by nlinarith only [mul_self_le_mul_self hb (hbt.trans ht)]
  have h2 : t^2≤1 := by nlinarith only [mul_self_le_mul_self (hb.trans hbt) ht]
  have h3 : b*t≤1 := by
    have hle := mul_le_mul (hbt.trans ht) ht (hb.trans hbt) (by norm_num : 0≤(1:ℝ))
    simpa using hle
  nlinarith only [mul_nonneg htb (show 0≤153/125-(5/42)*(b^2+b*t+t^2) by linarith only [h1,h2,h3])]

private theorem small_angle {X t δ : ℝ} (hX : (13:ℝ)/4≤X) (ht : t≤1)
    (hδ : δ∈Set.Icc (0:ℝ) Real.pi) (hl : X*Real.sin (δ/2)≤t) : δ≤2/3 := by
  by_contra! hn
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤(1:ℝ)/3 by linarith [Real.pi_pos])
    (show δ/2≤Real.pi/2 by linarith only [hδ.2]) (show (1:ℝ)/3≤δ/2 by linarith only [hn])
  have hv := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤1/3)
  have hs' : (8:ℝ)/25 ≤ Real.sin (δ/2) := by linarith only [hv,hs]
  have hh := mul_le_mul hX hs' (by norm_num) (show 0≤X by linarith)
  nlinarith only [hh,hl,ht]

private theorem positive_cap {X δ D : ℝ} (hX : (13:ℝ)/4≤X)
    (hδ : 0≤δ) (hu : δ≤2/3) (hD : D≤A) :
    D+(circlePrice:ℝ)*δ-X^2*Real.sin δ/2 ≤ 2*(taxT:ℝ) := by
  have hc := mul_nonneg hδ (mul_nonneg (sub_nonneg.mpr hu) (show 0≤2/3+δ by linarith))
  have hsin : (9/10)*δ≤Real.sin δ := by nlinarith only [hc,Real.sin_ge_sub_cube hδ,hδ]
  have hx := mul_self_le_mul_self (show 0≤(13:ℝ)/4 by norm_num) hX
  have hs := mul_le_mul hx hsin (by positivity) (mul_self_nonneg X)
  norm_num [circlePrice,taxT]
  nlinarith only [hD,area_bounds.2,hs,hu]

/-- The estimate allows either orientation of the owner chord. A backward
interior chord need not be certified as a short *positive* polar span. -/
theorem signed_chord_price {X t y δ D : ℝ}
    (hX : X∈Set.Icc (13/4:ℝ) (21/5)) (ht : t∈Set.Icc (0:ℝ) 1)
    (hcircle : t^2+y^2=1) (hδ : δ∈Set.Icc (0:ℝ) Real.pi)
    (side : X*Real.sin (δ/2)≤t) (cup : D≤t*(1+y)) (cap : D≤A) :
    D+(circlePrice:ℝ)*δ-X^2*Real.sin δ/2 ≤ 2*(taxT:ℝ) ∧
      D-(circlePrice:ℝ)*δ+X^2*Real.sin δ/2 ≤ 2*(taxT:ℝ) := by
  have hsmall := small_angle hX.1 ht.2 hδ side
  refine ⟨positive_cap hX.1 hδ.1 hsmall cap,?_⟩
  have hs : 0≤Real.sin (δ/2) := Real.sin_nonneg_of_mem_Icc ⟨by linarith [hδ.1],by linarith [hδ.2,Real.pi_pos]⟩
  have H := negative_wedge hX.1 hX.2 hs (Real.sin_sq_add_cos_sq (δ/2)) side ht.2
    (show 2*Real.sin (δ/2)≤δ by linarith only [Real.sin_le (show 0≤δ/2 by linarith [hδ.1])])
  have hh : Real.sin δ = 2*Real.sin (δ/2)*Real.cos (δ/2) := by
    rw [←Real.sin_two_mul,show 2*(δ/2)=δ by ring]
  rw [hh]
  nlinarith only [H,cup,negative_cap_scalar ht.1 hcircle]

/-- Physical version for either directed orientation of an original owner chord. -/
theorem internal_owner_face_of_le {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hB : C.count≤17)
    (i j : Fin C.count) {z : Fin n} (f : IncidentFace c z)
    (link : (oppositeLength f)^2 = sqDist (c (C.owner i)) (c (C.owner j))) :
    (circlePrice:ℝ)*Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner j)) -2*(taxT:ℝ) ≤
      cross (c (C.owner i)) (c (C.owner j))/(2*workingUpper^2)-area f.val/workingUpper^2 := by
  let p := c (C.owner i)
  let q := c (C.owner j)
  let u := length p/workingUpper
  let v := length q/workingUpper
  let X := Real.sqrt (u*v)
  let a := angle p q
  let s := Real.sin (a/2)
  let t := oppositeLength f/(2*workingUpper)
  let w := Real.arcsin t
  have hu : u∈Set.Icc (13/4:ℝ) (21/5) := owner_normalized_of_le C h hρ hB i
  have hv : v∈Set.Icc (13/4:ℝ) (21/5) := owner_normalized_of_le C h hρ hB j
  have hU := workingUpper_pos
  have hU2 := sq_pos_of_pos hU
  have hu0 : 0≤u := by linarith [hu.1]
  have hv0 : 0≤v := by linarith [hv.1]
  have hX : X^2=u*v := Real.sq_sqrt (mul_nonneg hu0 hv0)
  have hX₀ : 0≤X := Real.sqrt_nonneg _
  have hXb : X∈Set.Icc (13/4:ℝ) (21/5) := by
    have lower := mul_le_mul hu.1 hv.1 (by norm_num) hu0
    have upper := mul_le_mul hu.2 hv.2 hv0 (by norm_num)
    constructor
    · by_contra! hbad
      nlinarith only [hX,lower,mul_self_lt_mul_self hX₀ hbad]
    · by_contra! hbad
      nlinarith only [hX,upper,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤21/5) hbad]
  have ha : a∈Set.Icc (0:ℝ) Real.pi := angle_mem_Icc p q
  have ht : t∈Set.Icc (0:ℝ) 1 := normalized_chord_mem h hU hρ f
  have hsin : Real.sin w=t := Real.sin_arcsin (by linarith [ht.1]) ht.2
  have circle := Real.sin_sq_add_cos_sq w
  rw [hsin] at circle
  have hd : 4*t^2=u^2+v^2-2*u*v*Real.cos a := by
    have eq := link
    change (oppositeLength f)^2 = sqDist p q at eq
    rw [sqDist_eq,←length_sq,←length_sq,gram] at eq
    dsimp [t,u,v,a]
    field_simp [hU.ne']
    nlinarith only [eq]
  have cosh : Real.cos a=1-2*s^2 := by
    have hc := Real.cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at hc
    dsimp [s]
    nlinarith only [hc,Real.sin_sq_add_cos_sq (a/2)]
  rw [cosh] at hd
  have side : X*s≤t := by
    have square : (X*s)^2≤t^2 := by
      have hh := congrArg (fun y : ℝ => y*s^2) hX
      nlinarith only [hd,hh,sq_nonneg (u-v)]
    by_contra! hbad
    nlinarith only [square,mul_self_lt_mul_self ht.1 hbad]
  have Hf := area_from_original_chord h hρ f
  change _ ≤ workingUpper^2*(Real.sin w*(1+Real.cos w)) at Hf
  rw [hsin] at Hf
  have cup : area f.val/workingUpper^2≤t*(1+Real.cos w) :=
    (div_le_iff₀ hU2).2 (by simpa only [mul_comm] using Hf)
  have rr : ρ^2≤workingUpper^2 := by nlinarith only [mul_self_le_mul_self h.covering.1 hρ]
  have cap : area f.val/workingUpper^2≤A := by
    apply (div_le_iff₀ hU2).2
    exact (face_le_equilateral h f.val).trans
      ((mul_le_mul_of_nonneg_right rr area_bounds.1).trans_eq (mul_comm _ _))
  obtain ⟨pos,neg⟩ := signed_chord_price hXb ht circle ha side cup cap
  have hw : cross p q/(2*workingUpper^2)=X^2*Real.sin (Geometry.Basic.SignedAngle.value p q)/2 := by
    rw [Geometry.Basic.SignedAngle.cross_value,hX]
    dsimp [u,v]
    field_simp [hU.ne']
  change (circlePrice:ℝ)*Geometry.Basic.SignedAngle.value p q-2*(taxT:ℝ) ≤ cross p q/(2*workingUpper^2)-_
  rw [hw]
  by_cases hs : 0≤Geometry.Basic.SignedAngle.value p q
  · have eq := Geometry.Basic.SignedAngle.abs_value p q
    rw [abs_of_nonneg hs] at eq
    rw [eq]
    linarith only [pos]
  · have eq := Geometry.Basic.SignedAngle.abs_value p q
    rw [abs_of_neg (lt_of_not_ge hs)] at eq
    have eq' : Geometry.Basic.SignedAngle.value p q = -a := by linarith only [eq]
    rw [eq',Real.sin_neg]
    linarith only [neg]
theorem internal_owner_face_support {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hB : C.count=17)
    (i j : Fin C.count) {z : Fin n} (f : IncidentFace c z)
    (link : (oppositeLength f)^2 = sqDist (c (C.owner i)) (c (C.owner j))) :
    (circlePrice:ℝ)*Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner j)) -2*(taxT:ℝ) ≤
      cross (c (C.owner i)) (c (C.owner j))/(2*workingUpper^2)-area f.val/workingUpper^2 :=
  internal_owner_face_of_le C h hρ hB.le i j f link


end
end DiskCovering.N26.Lower.Residual.Star
