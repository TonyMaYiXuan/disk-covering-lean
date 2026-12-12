module

public import DiskCovering.N29.Lower.B16.Sole.ScalarExit
public import DiskCovering.Energy.Analytic.AnchoredTaylor

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
open Exact.Interval B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff

def separation (S U : Bounds) : ℚ := max 0 (max (U.lo-S.hi) (S.lo-U.hi))
def squareLower (S U A : Bounds) := (separation S U)^2+(24/25)*S.lo*U.lo*A.lo^2
def rodLower (S U A : Bounds) := lowerRoot (squareLower S U A)
def prod (S U : Bounds) := scaleBounds (mulBounds S U) (1/2)
def slope (S U : Bounds) (lam : ℚ) := subBounds (pointBounds (213/20-lam)) (prod S U)
def potential (S U A : Bounds) (lam : ℚ) :=
  addBounds (mulBounds (slope S U lam) A) ⟨0,(prod S U).hi*A.hi^3/6⟩
def piHalf : ℚ := 355/226
def hand : ℚ := 9/40
def middle (lam : ℚ) := lam*hand+(13/20)*piHalf
def endpoint (S U A : Bounds) (lam : ℚ) :=
  absUpper (potential S U A lam)+lam*hand+(13/20)*(piHalf-rodLower S U A/2)

theorem owner_half_angle {R u : ℝ} (qr : (q:ℝ)≤R) (up : 0<u) : DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u≤(hand:ℝ) := by
  have cos := cone_global up qr (z:=39/40) (by norm_num) (by norm_num [q])
  exact Exact.Interval.InverseTrigUpper.acos_sound (lower:=39/40) (angle:=hand) (by decide +kernel) (by
    change ((39/40 : ℚ) : ℝ) ≤ cone R u
    simpa only [Rat.cast_div,Rat.cast_ofNat] using cos)

theorem face_half_angle {v : ℝ} (range : v∈Set.Icc (0:ℝ) 2) : alpha v≤(piHalf:ℝ)-v/2 := by
  have z : (0:ℝ)≤v/2:=by linarith only [range.1]
  have h:=Real.abs_sin_sub_sin_le (Real.arcsin (v/2)) 0
  rw [Real.sin_arcsin (by linarith) (by linarith only [range.2]),Real.sin_zero,sub_zero,sub_zero,
    abs_of_nonneg z,abs_of_nonneg (Real.arcsin_nonneg.mpr z)] at h
  rw [alpha,Real.arccos_eq_pi_div_two_sub_arcsin];norm_num [piHalf];linarith only [Real.pi_lt_d20,h]

theorem cosine_drop {a : ℝ} (inA : a∈Set.Icc (0:ℝ) (61/100)) : (24/25)*a^2≤2*(1-Real.cos a) := by
  have tail:=DiskCovering.Energy.Analytic.AnchoredTaylor.cosine_remainder_bounds (T:=a) (t:=a) (by rw [abs_of_nonneg inA.1])
  have hi:=pow_le_pow_left₀ inA.1 inA.2 2
  have pad:=mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hi)
  nlinarith only [tail.1,pad,sq_nonneg a]

theorem rod {s u v a b : ℝ} {S U A : Bounds} (sc : Scalar s u v a b)
    (hs : Contains S s) (hu : Contains U u) (ha : Contains A a)
    (lo : 0≤S.lo ∧ 0≤U.lo ∧ 0≤A.lo) : (squareLower S U A:ℝ)≤v^2 := by
  have sl : (0:ℝ)≤S.lo:=by exact_mod_cast lo.1
  have ul : (0:ℝ)≤U.lo:=by exact_mod_cast lo.2.1
  have al : (0:ℝ)≤A.lo:=by exact_mod_cast lo.2.2
  have sep : (separation S U:ℝ)≤|u-s|:=by
    unfold separation;push_cast
    apply max_le (abs_nonneg _)
    exact max_le (by linarith only [hu.1,hs.2,le_abs_self (u-s)]) (by linarith only [hs.1,hu.2,neg_le_abs (u-s)])
  have sep0 : (0:ℝ)≤(separation S U:ℝ):=by exact_mod_cast le_max_left (0:ℚ) (max (U.lo-S.hi) (S.lo-U.hi))
  have sq:=pow_le_pow_left₀ sep0 sep 2
  rw [sq_abs] at sq
  have su:=mul_le_mul hs.1 hu.1 ul (sl.trans hs.1)
  have price:=mul_le_mul (pow_le_pow_left₀ al ha.1 2) su (mul_nonneg sl ul) (sq_nonneg a)
  have angle:=mul_le_mul_of_nonneg_right (cosine_drop sc.outer) (mul_nonneg (sl.trans hs.1) (ul.trans hu.1))
  unfold squareLower;push_cast;nlinarith only [sq,price,angle,sc.distance]

theorem offset_cap {s u v a b : ℝ} {S U A : Bounds} (lam : ℚ) (sc : Scalar s u v a b)
    (hs : Contains S s) (hu : Contains U u) (ha : Contains A a) (sp : 0≤s) (up : 0≤u) :
    |endpointValue (lam:ℝ) (13/20) s u a b|≤(absUpper (potential S U A lam):ℝ) := by
  let K:=s*u/2
  have hp : Contains (prod S U) K:=by
    convert scaleBounds_contains (mulBounds_contains hs hu) (1/2) using 1
    dsimp [prod,K]
    push_cast
    ring
  have hK : 0≤K:=by dsimp [K];positivity
  have slopeB:=subBounds_contains (pointBounds_contains (213/20-lam)) hp
  have main:=mulBounds_contains slopeB ha
  have nh:=Real.abs_sin_sub_sin_le a 0
  simp only [Real.sin_zero,sub_zero,abs_of_nonneg sc.outer.1] at nh
  have err : 0≤a-Real.sin a ∧ a-Real.sin a≤a^3/6:=⟨by linarith only [le_abs_self (Real.sin a),nh],by linarith only [Real.sin_ge_sub_cube sc.outer.1]⟩
  have hcube:=pow_le_pow_left₀ sc.outer.1 ha.2 3
  have tail : Contains ⟨0,(prod S U).hi*A.hi^3/6⟩ (K*(a-Real.sin a)):=by
    constructor
    · change ((0 : ℚ) : ℝ) ≤ K*(a-Real.sin a)
      rw [Rat.cast_zero]
      exact mul_nonneg hK err.1
    · change K*(a-Real.sin a) ≤ (((prod S U).hi*A.hi^3/6 : ℚ) : ℝ)
      push_cast
      have pay:=mul_le_mul hp.2 (err.2.trans (div_le_div_of_nonneg_right hcube (by norm_num))) err.1 (hK.trans hp.2)
      linarith only [pay]
  have all:=absUpper_sound (addBounds_contains main tail)
  have eq : endpointValue (lam:ℝ) (13/20) s u a b=(((213/20-lam:ℚ):ℝ)-K)*a+K*(a-Real.sin a):=by
    unfold endpointValue;dsimp [K];push_cast;ring
  rw [eq];exact all

theorem mid_cap {s R u v : ℝ} (lam : ℚ) (lp : 0≤lam) (domain : allowedRadii s R u v) :
    (lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(13/20)*alpha v≤(middle lam:ℝ) := by
  have up:=lt_of_lt_of_le (by norm_num [q] : (0:ℝ)<q-1) domain.2.1
  have a:=mul_le_mul_of_nonneg_left (owner_half_angle domain.1 up) (by exact_mod_cast lp : (0:ℝ)≤lam)
  have b:=face_half_angle domain.2.2.2.2.2
  unfold middle;push_cast;linarith only [a,b,domain.2.2.2.2.2.1]

theorem endpoint_cap {S U A : Bounds} {s R u v a b : ℝ} {lam : ℚ} (lp : 0≤lam)
    (domain : allowedRadii s R u v) (sc : Scalar s u v a b) (hs : Contains S s)
    (hu : Contains U u) (ha : Contains A a) (lo : 0≤S.lo ∧ 0≤U.lo ∧ 0≤A.lo)
    (sq : 0≤rodLower S U A ∧ (rodLower S U A)^2≤squareLower S U A) :
    |endpointValue (lam:ℝ) (13/20) s u a b|+(lam:ℝ)*DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice.beta R u+(13/20)*alpha v≤(endpoint S U A lam:ℝ) := by
  have z : (0:ℝ)≤(rodLower S U A:ℝ):=by exact_mod_cast sq.1
  have l : (rodLower S U A:ℝ)^2≤(squareLower S U A:ℝ):=by exact_mod_cast sq.2
  have r:= (sq_le_sq₀ z sc.chord.1).mp (l.trans (rod sc hs hu ha lo))
  have up:=lt_of_lt_of_le (by norm_num [q] : (0:ℝ)<q-1) domain.2.1
  have y:=offset_cap lam sc hs hu ha ((by exact_mod_cast lo.1 : (0:ℝ)≤S.lo).trans hs.1) up.le
  have x:=mul_le_mul_of_nonneg_left (owner_half_angle domain.1 up) (by exact_mod_cast lp : (0:ℝ)≤lam)
  have h:=face_half_angle sc.chord
  unfold endpoint;push_cast;linarith only [x,y,h,r]

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
