module

public import DiskCovering.N28.Lower.Classification.SupportBudget
public import DiskCovering.Geometry.Wheel.RegularWheelUpper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
meta import DiskCovering.N28.Lower.Classification.SupportBudget
meta import DiskCovering.Geometry.Wheel.RegularWheelUpper

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.SupportPrice
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length length_le_of_sq_le)
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators

abbrev Price := ℚ × ℚ × ℚ × ℚ
def left (k : Nat) : ℚ := 1-upperRadiusQ+upperRadiusQ*(k:ℚ)/512
def sine (x : ℚ) := x-x^3/6
def cosine (x : ℚ) := 1-2*(sine (x/2))^2

def prices : List Price :=
  [(1/5,43156/100000,63003/100000,4554/100000),
   (1/4,43541/100000,63342/100000,5693/100000),
   (3/10,44003/100000,63752/100000,6831/100000),
   (2/5,45142/100000,64763/100000,9108/100000),
   (1/2,46529/100000,66004/100000,11385/100000),
   (3/5,48117/100000,67440/100000,13662/100000),
   (7/10,49859/100000,69034/100000,15939/100000),
   (4/5,51718/100000,70755/100000,18216/100000),
   (9/10,53662/100000,72575/100000,20493/100000),
   (1,55671/100000,74474/100000,22769/100000)]

def footprint_upper (i : Fin 512) (a : ℚ) : Prop :=
  let l := left i
  let b := left (i.val+1)
  let c := cosine a
  let k := 1-upperRadiusQ^2
  c^2≤k ∨ (b≤c ∧ 2*c*b≤b^2+k) ∨ (c≤l ∧ 2*c*l≤l^2+k)

local instance (i : Fin 512) (a : ℚ) : Decidable (footprint_upper i a) := by
  dsimp only [footprint_upper]
  infer_instance

def bisect (test : ℚ → Bool) (fuel lo hi : Nat) : Nat :=
  match fuel with
  | 0 => hi
  | fuel+1 =>
    if hi≤lo+1 then hi else
      let mid := (lo+hi)/2
      if test ((mid:ℚ)/100000) then bisect test fuel lo mid else bisect test fuel mid hi

/-- Construct rational upper bounds on the two cones and on the original
footprint. Acceptance below checks the actual inequalities of each cell. -/
def bounds (i : Fin 512) : ℚ × ℚ × ℚ :=
  let search (test : ℚ → Bool) : ℚ := (bisect test 17 0 100000 : ℚ) / 100000
  (search fun x => decide (upperRadiusQ ≤ (left i-upperRadiusQ)*sine x),
    search fun x => decide (2*upperRadiusQ ≤ left i*sine x),
    search fun x => decide (footprint_upper i x))

def Valid (i : Fin 512) (t : Price) : Prop :=
  let l := left i
  let (s,m,a) := bounds i
  0≤s ∧ s≤1 ∧ 0≤m ∧ m≤1 ∧ 0≤a ∧ a≤1 ∧
  upperRadiusQ ≤ (l-upperRadiusQ)*sine s ∧ 2*upperRadiusQ ≤ l*sine m ∧
  footprint_upper i a ∧
  0≤t.1 ∧ s+t.1*a≤t.2.1 ∧ m+t.1*a≤t.2.2.1 ∧ t.1*a≤t.2.2.2

instance (i : Fin 512) (t : Price) : Decidable (Valid i t) := by
  unfold Valid
  rcases bounds i with ⟨s,m,a⟩
  dsimp only
  infer_instance

private theorem checked : ∀ i : Fin 512, ∀ t ∈ prices, Valid i t := by native_decide

theorem checked_price_nonneg (t : Price) (ht : t ∈ prices) : 0 ≤ t.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := checked 0 t ht
  exact h

noncomputable section
open scoped Classical

private theorem cosine_upper {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) :
    Real.cos a ≤ 1-2*(a/2-(a/2)^3/6)^2 := by
  have h := Real.sin_ge_sub_cube (by linarith : 0 ≤ a/2)
  have ht : 0 ≤ a/2-(a/2)^3/6 := by
    have he : a/2-(a/2)^3/6 = a*(24-a^2)/48 := by ring
    rw [he]
    have hsq : a^2 ≤ 1 := by
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr h1), h1]
    have h24 : 0 ≤ 24-a^2 := by linarith only [hsq]
    positivity
  have hs := pow_le_pow_left₀ ht h 2
  have hc := Real.cos_two_mul (a/2)
  rw [show 2*(a/2)=a by ring] at hc
  nlinarith only [hs,hc,Real.sin_sq_add_cos_sq (a/2)]

theorem in_cell {m : ℝ} (hlo : 1-upperRadius ≤ m) (hhi : m ≤ 1) :
    ∃ i : Fin 512, ((left i:ℚ):ℝ) ≤ m ∧ m ≤ ((left (i.val+1):ℚ):ℝ) := by
  let x := (m-(1-upperRadius))*512/upperRadius
  have h0 : 0 ≤ x := by dsimp [x]; exact div_nonneg (by linarith) (by norm_num [upperRadius,upperRadiusQ])
  have h1 : x ≤ (512:ℝ) := by
    dsimp [x]
    apply (div_le_iff₀ (by norm_num [upperRadius,upperRadiusQ])).mpr
    linarith
  obtain ⟨i,ha,hb⟩ := Geometry.Wheel.RegularWheel.exists_grid_cell 512 (by decide) x h0 h1
  refine ⟨i,?_⟩
  dsimp [x] at ha hb
  have U : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have he := (le_div_iff₀ U).mp ha
  have hf := (div_le_iff₀ U).mp hb
  norm_num [left,upperRadius,upperRadiusQ] at he hf ⊢
  constructor <;> linarith

private theorem sin_majorant {x a : ℝ} (hx : 0≤x) (h1 : x≤1)
    (ha : 0≤a) (ha1 : a≤1) (h : x ≤ a-a^3/6) : Real.arcsin x ≤ a :=
  (Real.arcsin_le_iff_le_sin ⟨by linarith,h1⟩
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩).mpr
    (h.trans (Real.sin_ge_sub_cube ha))

theorem angle_in_box (p : Point) (l b a : ℚ)
    (hL : (l:ℝ)≤length p) (hR : length p≤(b:ℝ)) (hpos : 0<length p)
    (ha : 0≤a) (ha1 : a≤1)
    (hc : (cosine a)^2≤1-upperRadiusQ^2 ∨
      (b≤cosine a ∧ 2*cosine a*b≤b^2+(1-upperRadiusQ^2)) ∨
      (cosine a≤l ∧ 2*cosine a*l≤l^2+(1-upperRadiusQ^2))) :
    Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius p≤(a:ℝ) := by
  let m:=length p
  let c : ℝ:=(cosine a:ℚ)
  have haa : (0:ℝ)≤(a:ℝ) ∧ (a:ℝ)≤1:=by exact_mod_cast And.intro ha ha1
  change (l:ℝ)≤m at hL
  change m≤(b:ℝ) at hR
  change 0<m at hpos
  have hco : 2*m*c ≤ m^2+1-upperRadius^2 := by
    rcases hc with hz|⟨hbc,hval⟩|⟨hcl,hval⟩
    · have hz' : c^2 ≤ 1-upperRadius^2 := by
        have h : (↑(cosine a ^ 2) : ℝ) ≤ (↑(1-upperRadiusQ^2 : ℚ) : ℝ) := Rat.cast_le.mpr hz
        simpa only [c, upperRadius, Rat.cast_sub, Rat.cast_one, Rat.cast_pow] using h
      nlinarith only [sq_nonneg (m-c),hz']
    · have hbc' : b ≤ c := Rat.cast_le.mpr hbc
      have hv : 2*c*b ≤ (b:ℝ)^2+(1-upperRadius^2) := by
        have h := (Rat.cast_le (K:=ℝ)).mpr hval
        simpa only [c, upperRadius, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_pow,
          Rat.cast_sub, Rat.cast_one] using h
      nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hR) (show 0≤2*c-b-m by linarith)]
    · have hcl' : c ≤ l := Rat.cast_le.mpr hcl
      have hv : 2*c*l ≤ (l:ℝ)^2+(1-upperRadius^2) := by
        have h := (Rat.cast_le (K:=ℝ)).mpr hval
        simpa only [c, upperRadius, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_pow,
          Rat.cast_sub, Rat.cast_one] using h
      nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hL) (show 0≤m+l-2*c by linarith)]
  have hcos : Real.cos (a:ℝ) ≤ c := by
    dsimp [c,cosine,sine]
    push_cast
    exact cosine_upper haa.1 haa.2
  change Real.arccos ((m^2+1-upperRadius^2)/(2*m)) ≤ a
  have harg : c ≤ (m^2+1-upperRadius^2)/(2*m) := by
    apply (le_div_iff₀ (by positivity : 0<2*m)).mpr
    rwa [mul_comm c]
  have hh := Real.arccos_le_arccos (hcos.trans harg)
  rwa [Real.arccos_cos haa.1 (by linarith [haa.2,Real.pi_gt_three])] at hh

/-- Three angular prices in radians. Uniform over the closed owner-radius interval
and both endpoints of each cell. No inverse trigonometric values are rounded in Lean. -/
theorem local_cost {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hn : NormalizedCover d upperRadius) (o : Fin C.count)
    (t : Price) (ht : t ∈ prices) :
    A.halfWidth o + (t.1:ℝ)*Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner o)) ≤
      if A.multiplicity o=0 then (t.2.2.2:ℝ)
      else if A.multiplicity o=1 then (t.2.1:ℝ) else (t.2.2.1:ℝ) := by
  let m := length (d (C.owner o))
  have h0 := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary o)
  have hm1 : m ≤ 1 := length_le_of_sq_le (by norm_num)
    (by nlinarith [hn.radial_wall (C.owner o),sq_nonneg upperRadius])
  obtain ⟨i,hL,hR⟩ := in_cell h0 hm1
  obtain ⟨hs,hs1,hm,hmhigh,ha,ha1,hsin,hsin',hc,hp,hp1,hp2,hp0⟩ := checked i t ht
  let s : ℝ := (bounds i).1
  let w : ℝ := (bounds i).2.1
  let a : ℝ := (bounds i).2.2
  let l : ℝ := (left i:ℚ)
  let b : ℝ := (left (i.val+1):ℚ)
  change l ≤ m at hL
  change m ≤ b at hR
  have hsa : 0 ≤ s ∧ s ≤ 1 := by
    exact ⟨Rat.cast_nonneg.mpr hs, by simpa only [s, bounds, Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hs1⟩
  have hwa : 0 ≤ w ∧ w ≤ 1 := by
    exact ⟨Rat.cast_nonneg.mpr hm, by simpa only [w, bounds, Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hmhigh⟩
  have haa : 0 ≤ a ∧ a ≤ 1 := by
    exact ⟨Rat.cast_nonneg.mpr ha, by simpa only [a, bounds, Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr ha1⟩
  have hU : 0 < upperRadius ∧ upperRadius < 1/4 := by norm_num [upperRadius,upperRadiusQ]
  change 1-upperRadius ≤ m at h0
  have hpos : 0 < m := by linarith
  have hsmall : 0 < m-upperRadius := by linarith
  have hs' : upperRadius ≤ (l-upperRadius)*(s-s^3/6) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hsin
    simpa only [l,s,bounds,upperRadius,sine,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_natCast] using h
  have hw' : 2*upperRadius ≤ l*(w-w^3/6) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hsin'
    simpa only [l,w,bounds,upperRadius,sine,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_natCast] using h
  have nonneg (z : ℝ) (hz : 0≤z ∧ z≤1) : 0 ≤ z-z^3/6 := by
    have he : z-z^3/6 = z*(6-z^2)/6 := by ring
    have hh : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2), hz.2]
    rw [he]
    exact div_nonneg (mul_nonneg hz.1 (by linarith only [hh])) (by norm_num)
  have hsingle : Real.arcsin (upperRadius/(m-upperRadius)) ≤ s := by
    apply sin_majorant (div_nonneg hU.1.le hsmall.le) ((div_le_one hsmall).mpr (by linarith))
      hsa.1 hsa.2
    apply (div_le_iff₀ hsmall).mpr
    calc
      upperRadius ≤ (l-upperRadius)*(s-s^3/6) := hs'
      _ ≤ (m-upperRadius)*(s-s^3/6) := mul_le_mul_of_nonneg_right (by linarith) (nonneg _ hsa)
      _ = _ := mul_comm _ _
  have hmulti : Real.arcsin (2*upperRadius/m) ≤ w := by
    apply sin_majorant (div_nonneg (by linarith) hpos.le) ((div_le_one hpos).mpr (by linarith))
      hwa.1 hwa.2
    apply (div_le_iff₀ hpos).mpr
    calc
      2*upperRadius ≤ l*(w-w^3/6) := hw'
      _ ≤ m*(w-w^3/6) := mul_le_mul_of_nonneg_right hL (nonneg _ hwa)
      _ = _ := mul_comm _ _
  have beta : Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner o)) ≤ a :=
    angle_in_box _ (left i) (left (i.val+1)) (bounds i).2.2 hL hR hpos ha ha1 hc
  have hp' : 0 ≤ (t.1:ℝ) := by exact_mod_cast hp
  have hh := mul_le_mul_of_nonneg_left beta hp'
  have hr0 : (t.1:ℝ)*a ≤ (t.2.2.2:ℝ) := by
    simpa only [a,bounds,Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr hp0
  have hr1 : s+(t.1:ℝ)*a ≤ (t.2.1:ℝ) := by
    simpa only [s,a,bounds,Rat.cast_add,Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr hp1
  have hr2 : w+(t.1:ℝ)*a ≤ (t.2.2.1:ℝ) := by
    simpa only [w,a,bounds,Rat.cast_add,Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr hp2
  unfold ActualCentral.Frame.halfWidth
  change _ + _ ≤ _
  split_ifs <;> dsimp only [m] at hsingle hmulti <;> linarith

end
end DiskCovering.N28.Lower.Classification.SupportPrice
