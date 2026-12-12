module

public import DiskCovering.N30.Lower.Classification.ShortCaps
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.Classification.ShortCaps
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqDist_eq sqNorm_nonneg vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.ShortSeparator
open scoped BigOperators
noncomputable section

structure Price where
  slope : ℚ
  intercept : ℚ
  turnShare : ℚ
  edges : ℚ
  faces : ℚ

namespace Price

def base (w : Price) : ℚ :=
  w.slope*(2*3.141592*w.turnShare)-w.edges*w.intercept-w.faces*DiskCovering.N30.Lower.Classification.AngleSupport.charge

def radialMin : ℚ := (1-upperRadiusQ)^2

def chordFloor (l : ℚ) : ℚ :=
  2*radialMin * max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2)

def sineFloor (l : ℚ) : ℚ := max 0 (Exact.Interval.RationalTrig.sinRadianBounds l).1

/-- For a chord squared x the exact maximum squared area defect is
x*(4*r^2-x/4). Above 8*r^2 this quadratic is decreasing. -/
def leaf (w : Price) (l u : ℚ) : Bool :=
  let z := chordFloor l
  let y := w.base - w.slope*u + radialMin*sineFloor l
  decide (0 < y ∧ (4*upperRadiusQ^2 < y ∨
    (8*upperRadiusQ^2 ≤ z ∧ z*(4*upperRadiusQ^2-z/4) < y^2)))

def check (w : Price) : ℕ → ℚ → ℚ → Bool
  | 0,l,u => leaf w l u
  | k+1,l,u => leaf w l u ||
    (check w k l ((l+u)/2) && check w k ((l+u)/2) u)

def accepted (w : Price) : Bool :=
  decide (1 ≤ w.slope ∧ 0 ≤ w.intercept ∧ 0 ≤ w.turnShare ∧ 4*upperRadiusQ^2 < w.base) &&
    DiskCovering.N30.Lower.Classification.AngleSupport.check w.slope w.intercept 16 0 (1/2) && check w 14 0 (6/5)

/-- The four single-cap charges are in original, unscaled coordinates. Each bound is
strict at the radially and angularly least favorable physical points. -/
def single : Fin 4 → Price :=
  ![⟨2.18,0.5767,1,12,38⟩, ⟨1.348,0.2312,1,13,35⟩,
    ⟨1.113,0.1411,1,14,34⟩, ⟨1,0.1006,1,15,33⟩]

/-- One half of the available angle, edge and face budgets in the two disjoint span-three case. -/
def double : Price := ⟨1.39,0.2479,1/2,5,16⟩

theorem single_accepted (i : Fin 4) : (single i).accepted = true := by
  revert i; native_decide

theorem double_accepted : double.accepted = true := by native_decide

private theorem product_floor {p q : Point} (hp : 1-upperRadius ≤ length p)
    (hq : 1-upperRadius ≤ length q) : (radialMin : ℝ) ≤ length p * length q := by
  have hm : (0:ℝ) ≤ 1-upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh := mul_le_mul hp hq hm (length_nonneg p)
  simpa [radialMin,upperRadius,pow_two] using hh

theorem chord_floor_le {l : ℚ} {p q : Point} (hl : 0 ≤ l) (hl7 : |l| ≤ 7)
    (hga : (l : ℝ) ≤ DiskCovering.Geometry.Basic.SignedAngle.value p q) (hgu : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ 6/5)
    (hp : 1-upperRadius ≤ length p) (hq : 1-upperRadius ≤ length q) :
    (chordFloor l : ℝ) ≤ sqDist p q := by
  have hc := (Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr hl)
    (hgu.trans (by linarith [Real.pi_gt_d2])) hga).trans (Exact.Interval.RationalTrig.cosRadian_enclosed l hl7).2
  have hgap : ((max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2) : ℚ) : ℝ) ≤
      1-Real.cos (DiskCovering.Geometry.Basic.SignedAngle.value p q) := by
    push_cast
    exact max_le (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith only [hc])
  have hprod := mul_le_mul (product_floor hp hq) hgap
    (Rat.cast_nonneg.mpr (le_max_left _ _)) (mul_nonneg (length_nonneg _) (length_nonneg _))
  have hd := sqDist_eq p q
  rw [DiskCovering.Geometry.Basic.SignedAngle.gram_value,←length_sq,←length_sq] at hd
  dsimp only [chordFloor]
  push_cast at hprod ⊢
  nlinarith only [hprod,hd,sq_nonneg (length p-length q)]

theorem lens_coarse {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hu : r ≤ upperRadius) :
    Real.sqrt (x*((2*r)^2-x/4)) ≤ 4*upperRadius^2 := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) hx
  nlinarith only [h,sq_nonneg (x-8*upperRadius^2)]

private theorem leaf_sound {w : Price} {l u : ℚ} {p q : Point} {r : ℝ}
    (hc : leaf w l u = true) (hl : 0 ≤ l) (hu : u ≤ 6/5)
    (hgl : (l:ℝ) ≤ DiskCovering.Geometry.Basic.SignedAngle.value p q) (hgu : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ (u:ℝ))
    (hp : 1-upperRadius ≤ length p) (hq : 1-upperRadius ≤ length q)
    (hr : 0 ≤ r) (hR : r ≤ upperRadius) (hm : 0 ≤ w.slope) :
    Real.sqrt (sqDist p q*((2*r)^2-sqDist p q/4)) <
      (w.base:ℝ) - (w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value p q + (radialMin:ℝ)*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value p q) := by
  let z := chordFloor l
  let y := w.base - w.slope*u + radialMin*sineFloor l
  let x := sqDist p q
  have hrow : 0 < y ∧ (4*upperRadiusQ^2 < y ∨
      (8*upperRadiusQ^2 ≤ z ∧ z*(4*upperRadiusQ^2-z/4) < y^2)) := of_decide_eq_true hc
  have hmax : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ 6/5 := hgu.trans (by simpa using (Rat.cast_le (K := ℝ)).2 hu)
  have hlg : (l:ℝ) ≤ 6/5 := hgl.trans hmax
  have hl7 : |l| ≤ 7 := by
    rw [abs_of_nonneg hl]
    exact_mod_cast (show (l:ℝ) ≤ 7 by linarith)
  have hlR : 0 ≤ (l : ℝ) := Rat.cast_nonneg.mpr hl
  have hs := (Exact.Interval.RationalTrig.sinRadian_enclosed l hl7).1.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ (l:ℝ))
      (by linarith [Real.pi_gt_d2]) hgl)
  have hs₀ := Real.sin_nonneg_of_nonneg_of_le_pi (hlR.trans hgl) (by linarith [Real.pi_gt_d2])
  have hsin : (sineFloor l : ℝ) ≤ Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value p q) := by
    dsimp only [sineFloor]
    push_cast
    exact max_le hs₀ hs
  have hcross := mul_le_mul_of_nonneg_left hsin (by norm_num [radialMin,upperRadiusQ] : 0≤(radialMin:ℝ))
  have hcost : (y:ℝ) ≤ (w.base:ℝ)-(w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value p q+(radialMin:ℝ)*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value p q) := by
    dsimp only [y]
    push_cast
    linarith only [hcross,mul_le_mul_of_nonneg_left hgu (Rat.cast_nonneg.mpr hm)]
  apply lt_of_lt_of_le _ hcost
  have hx : 0 ≤ x := sqNorm_nonneg (vsub p q)
  rcases hrow.2 with h | ⟨hz,ha⟩
  · have hc' : 4*(upperRadiusQ:ℝ)^2 < (y:ℝ) := by exact_mod_cast h
    exact (lens_coarse hx hr hR).trans_lt hc'
  · have hzx : (z:ℝ) ≤ x := chord_floor_le hl hl7 hgl hmax hp hq
    have hz' : 8*upperRadius^2 ≤ (z:ℝ) := by
      change 8*(upperRadiusQ:ℝ)^2 ≤ (z:ℝ)
      exact_mod_cast hz
    have ha' : (z:ℝ)*(4*upperRadius^2-(z:ℝ)/4) < (y:ℝ)^2 := by
      change (z:ℝ)*(4*(upperRadiusQ:ℝ)^2-(z:ℝ)/4) < (y:ℝ)^2
      exact_mod_cast ha
    apply (Real.sqrt_lt' (Rat.cast_pos.mpr hrow.1)).mpr
    have hh := mul_nonneg (sub_nonneg.mpr hzx)
      (show 0 ≤ x+(z:ℝ)-16*upperRadius^2 by linarith)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hR 2) hx
    change x*((2*r)^2-x/4) < (y:ℝ)^2
    nlinarith only [hh,hsq,ha']

theorem check_sound_min {w : Price} (depth : ℕ) {l u : ℚ} {p q : Point} {r : ℝ}
    (hc : check w depth l u = true) (hl : 0 ≤ l) (hu : u ≤ 6/5)
    (hgl : (l:ℝ) ≤ DiskCovering.Geometry.Basic.SignedAngle.value p q) (hgu : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ (u:ℝ))
    (hp : 1-upperRadius ≤ length p) (hq : 1-upperRadius ≤ length q)
    (hr : 0 ≤ r) (hR : r ≤ upperRadius) (hm : 0 ≤ w.slope) :
    Real.sqrt (sqDist p q*((2*r)^2-sqDist p q/4)) <
      (w.base:ℝ) - (w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value p q + (radialMin:ℝ)*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value p q) := by
  induction depth generalizing l u with
  | zero => exact leaf_sound hc hl hu hgl hgu hp hq hr hR hm
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp hc with h | h
    · exact leaf_sound h hl hu hgl hgu hp hq hr hR hm
    obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp h
    have hlu := Rat.cast_le.mp (hgl.trans hgu)
    by_cases hmid : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ (((l+u)/2 : ℚ):ℝ)
    · exact ih hleft hl (by linarith) hgl hmid
    · exact ih hright (by linarith) hu (le_of_not_ge hmid) hgu

theorem check_sound {w : Price} (depth : ℕ) {l u : ℚ} {p q : Point} {r : ℝ}
    (hc : check w depth l u = true) (hl : 0 ≤ l) (hu : u ≤ 6/5)
    (hgl : (l:ℝ) ≤ DiskCovering.Geometry.Basic.SignedAngle.value p q) (hgu : DiskCovering.Geometry.Basic.SignedAngle.value p q ≤ (u:ℝ))
    (hp : 1-upperRadius ≤ length p) (hq : 1-upperRadius ≤ length q)
    (hr : 0 ≤ r) (hR : r ≤ upperRadius) (hm : 0 ≤ w.slope) :
    Real.sqrt (sqDist p q*((2*r)^2-sqDist p q/4)) <
      (w.base:ℝ) - (w.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value p q + cross p q := by
  have tight:=check_sound_min depth hc hl hu hgl hgu hp hq hr hR hm
  have hz : 0≤DiskCovering.Geometry.Basic.SignedAngle.value p q := (Rat.cast_nonneg.mpr hl).trans hgl
  have high : DiskCovering.Geometry.Basic.SignedAngle.value p q≤6/5 := hgu.trans (by simpa using (Rat.cast_le (K := ℝ)).2 hu)
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_gt_d2])
  have cross_bound:=mul_le_mul_of_nonneg_right (product_floor hp hq) hs
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at cross_bound
  linarith only [tight,cross_bound]

theorem accepted_data {w : Price} (hw : w.accepted = true) :
    (1 ≤ w.slope ∧ 0 ≤ w.intercept ∧ 0 ≤ w.turnShare ∧ 4*upperRadiusQ^2 < w.base) ∧
    DiskCovering.N30.Lower.Classification.AngleSupport.check w.slope w.intercept 16 0 (1/2) = true ∧ check w 14 0 (6/5) = true := by
  obtain ⟨h,h₃⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h₁,h₂,h₃⟩

/-- A pointwise affine price on a genuine separator. With turnShare one half this can be
added for two different endpoint angles without imposing equality of the two gaps. -/
theorem endpoint_floor {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {i j : Fin D.B} (P : Bridge D i j) (hU : D.rho < upperRadius)
    {w : Price} (hw : w.accepted = true) :
    let a := D.center (D.boundary.owner i)
    let b := D.center (D.boundary.owner j)
    let p := D.center P.middle
    (w.faces:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) <
      (w.slope:ℝ)*(2*Real.pi*(w.turnShare:ℝ)-DiskCovering.Geometry.Basic.SignedAngle.value a b) -
        (w.edges:ℝ)*(w.intercept:ℝ) + cross a p + cross p b := by
  let a := D.center (D.boundary.owner i)
  let b := D.center (D.boundary.owner j)
  let p := D.center P.middle
  let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
  let x := sqDist a b
  obtain ⟨⟨hm,hq,ht,hcheap⟩,_,hcheck⟩ := accepted_data hw
  have hm' : (1:ℝ) ≤ (w.slope:ℝ) := by exact_mod_cast hm
  have hfar (s : Fin D.B) : 1-upperRadius ≤ length (D.center (D.boundary.owner s)) := by
    linarith [boundary_center_far D.covering (D.boundary.owner_boundary s)]
  have hout := DiskCovering.N30.Lower.Classification.ShortSeparator.endpoint_angle D P hU
  change |d| < 6/5 at hout
  have hx : 0 ≤ x := sqNorm_nonneg (vsub a b)
  have hprice : Real.sqrt (x*((2*D.rho)^2-x/4)) < (w.base:ℝ)-(w.slope:ℝ)*d+cross a b := by
    by_cases hd : 0 ≤ d
    · exact check_sound 14 hcheck (by norm_num) (by norm_num) (by simpa using hd)
        (by simpa using (abs_lt.mp hout).2.le) (hfar _) (hfar _) D.radius_nonneg hU.le (by linarith)
    · have hd' := le_of_not_ge hd
      have upper (v : Fin D.m) : length (D.center v) ≤ 1 := by
        nlinarith [D.radial_wall v,length_sq (D.center v),sq_nonneg D.rho,
          sq_nonneg (length (D.center v)-1)]
      have hab : length a * length b ≤ 1 :=
        (mul_le_mul (upper _) (upper _) (length_nonneg b) (by norm_num)).trans_eq (one_mul _)
      have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hd' (by linarith [(abs_lt.mp hout).1,Real.pi_gt_d2])
      have hsin := Real.sin_le (neg_nonneg.mpr hd')
      rw [Real.sin_neg] at hsin
      have hcross := mul_le_mul_of_nonpos_right hab hs
      have hdet := DiskCovering.Geometry.Basic.SignedAngle.cross_value a b
      change cross a b = length a*length b*Real.sin d at hdet
      have hh : 4*(upperRadiusQ:ℝ)^2 < (w.base:ℝ) := by exact_mod_cast hcheap
      have hroot := lens_coarse hx D.radius_nonneg hU.le
      change _ ≤ 4*(upperRadiusQ:ℝ)^2 at hroot
      have hneg := mul_le_mul_of_nonpos_right hm' hd'
      linarith only [hroot,hh,hcross,hdet,hsin,hneg]
  have hbridge := bridge_area D P
  dsimp only at hbridge
  rw [← DiskCovering.Geometry.Basic.SignedAngle.cross_value] at hbridge
  change cross a b - Real.sqrt (x*((2*D.rho)^2-x/4)) ≤ cross a p + cross p b at hbridge
  have ht' : 0 ≤ (w.turnShare : ℝ) := Rat.cast_nonneg.mpr ht
  have hpi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Real.pi_gt_d6.le ht')
    (show 0 ≤ (w.slope:ℝ) by linarith)
  simp only [base,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at hprice
  norm_num only [Rat.cast_ofScientific] at hprice
  change _ < (w.slope:ℝ)*(2*Real.pi*(w.turnShare:ℝ)-d) -
    (w.edges:ℝ)*(w.intercept:ℝ) + cross a p + cross p b
  linarith only [hprice,hpi,hbridge]

/-- The signed area outside a genuine cap exceeds the indicated number of face charges
for outside lengths twelve through fifteen, for every location and either orientation of
the principal endpoint turn. -/
theorem single_cap_price {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {i : Fin D.B} {k l : ℕ} (P : Bridge D i (path D i k)) (ht : k+l=D.B) (hk : k ≤ 11)
    (hU : D.rho < upperRadius) (j : Fin 4) (hl : l=12+j.val) :
    ((single j).faces:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) <
      arcCross D i k l + cross (point D i 0) (D.center P.middle) +
        cross (D.center P.middle) (point D i k) := by
  have hw := single_accepted j
  obtain ⟨⟨hm,hq,_,_⟩,hcheck,_⟩ := accepted_data hw
  have hrow (v : ℕ) :
      ((single j).slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (k+v)) (point D i (k+v+1)) ≤
        cross (point D i (k+v)) (point D i (k+v+1)) + ((single j).intercept:ℝ) := by
    obtain ⟨hg,hh,h₁,hgeo,hcross⟩ := switch_angle_budget D hU (path D i (k+v))
    simp only [point,path_step]
    exact (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support hcheck hm hq hg hh h₁ hgeo).trans_eq
      (congrArg (fun x : ℝ => x+((single j).intercept:ℝ)) hcross.symm)
  have hout := Finset.sum_le_sum (s:=Finset.range l) (fun v _ => hrow v)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hout
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hout
  change ((single j).slope:ℝ)*arcTurn D i k l ≤ arcCross D i k l +
    (l:ℝ)*((single j).intercept:ℝ) at hout
  rw [remaining_turn D P ht hk hU] at hout
  have ht₁ : (single j).turnShare = 1 := by fin_cases j <;> rfl
  have hlen : ((single j).edges : ℝ) = l := by rw [hl]; fin_cases j <;> norm_num [single]
  have hep := endpoint_floor D P hU hw
  dsimp only at hep
  rw [ht₁,Rat.cast_one,mul_one,hlen] at hep
  change _ < ((single j).slope:ℝ)*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k)) -
    (l:ℝ)*((single j).intercept:ℝ) + cross (point D i 0) (D.center P.middle) +
    cross (D.center P.middle) (point D i k) at hep
  linarith only [hep,hout]

end Price
end
end DiskCovering.N30.Lower.Classification.ShortCaps
