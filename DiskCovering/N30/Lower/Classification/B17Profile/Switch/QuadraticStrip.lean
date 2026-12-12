module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Grid

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile

structure Tariff where
  m : ℚ
  b : ℚ
  angle : ℚ

variable {t : Tariff} {fine : Bool}

structure Strip (t : Tariff) (fine : Bool := false) where
  a : Nat
  A : Nat
  b : Nat
  B : Nat

def slope : ℚ := 779/100
def offset : ℚ := 8369/5000

def seventeen : Tariff := ⟨slope,offset,1/2⟩

def Strip.d (r : Strip t fine) := Grid.sinLoAt fine r.a
def Strip.D (r : Strip t fine) := Grid.sinHiAt fine r.A
def Strip.w (r : Strip t fine) := q*Grid.sinLoAt fine r.b
def Strip.C (r : Strip t fine) := q*Grid.cosHiAt fine r.b
def Strip.v (r : Strip t fine) := Grid.cosHiAt fine r.a
def Strip.h (r : Strip t fine) := max 0 (q*Grid.cosLoAt fine r.B-r.v)
def Strip.price (r : Strip t fine) := max
  (r.D*(1+r.v)+t.angle*Grid.radAt fine r.A)
  (r.D*(1-Grid.cosLoAt fine r.A)+t.angle*(3141593/1000000-Grid.radAt fine r.a))
def Strip.g (r : Strip t fine) := (r.d*r.h-r.price+t.b)/t.m
def Strip.s (r : Strip t fine) := r.g-r.g^3/6+(if fine then r.g^5/192 else 0)
def Strip.c (r : Strip t fine) := 1-r.g^2/2+r.g^4/24
def Strip.p (r : Strip t fine) := max r.h (min r.C (r.D*r.c/r.s))

def Strip.ok (r : Strip t fine) : Prop :=
  4*r.d*(r.d+r.w)>r.C^2 ∨ r.d*(r.d+r.w)>r.C*r.v ∨ 1/2≤r.g ∨
   (0<r.g ∧ 0<r.s ∧ 0≤r.c ∧ r.s*(r.p^2+r.w^2-r.D^2)≥2*r.D*r.c*r.p)

instance (r : Strip t fine) : Decidable r.ok := by unfold Strip.ok; infer_instance

def smallerA (r : Strip t fine) := (r.a+r.A)/2
def smallerB (r : Strip t fine) := (r.b+r.B)/2

def checkAt : ℕ → Bool → Strip t fine → Bool
  | 0,_,r => decide r.ok
  | k+1,splitA,r =>
    if r.ok then true else if splitA then
      checkAt k false {r with A:=smallerA r} && checkAt k false {r with a:=smallerA r}
    else
      checkAt k true {r with B:=smallerB r} && checkAt k true {r with b:=smallerB r}

abbrev check {t : Tariff} (k : ℕ) (s : Bool) (r : Strip t) := checkAt k s r

/-- The split indices are genuine dyadic subinterval endpoints even if
a coordinate width has already become one. -/
theorem descend {F : Strip t fine→Prop} (localProof : ∀ r,r.ok → F r)
    (leftRight : ∀ r,F {r with A:=smallerA r} → F {r with a:=smallerA r} → F r)
    (belowAbove : ∀ r,F {r with B:=smallerB r} → F {r with b:=smallerB r} → F r)
    {k : ℕ} (s : Bool) (r : Strip t fine) (ok : checkAt k s r=true) : F r := by
  induction k generalizing r s with
  | zero => exact localProof r (of_decide_eq_true ok)
  | succ k ih =>
    by_cases h : r.ok
    · exact localProof r h
    · cases s <;> simp only [checkAt,ite_eq_right h,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true] at ok
      · exact belowAbove r (ih _ _ ok.1) (ih _ _ ok.2)
      · exact leftRight r (ih _ _ ok.1) (ih _ _ ok.2)

private theorem projection {l u x z : ℝ} (lo : l≤x) (hi : x≤u) :
    (max l (min u z)-z)^2≤(x-z)^2 := by
  by_cases h : z≤l
  · rw [min_eq_right (h.trans (lo.trans hi)),max_eq_left h]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right lo z) 2
  by_cases h' : u≤z
  · rw [min_eq_left h',max_eq_right (lo.trans hi)]
    nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr h') (sub_le_sub_left hi z) 2]
  · rw [min_eq_right (le_of_not_ge h'),max_eq_right (le_of_not_ge h)]
    simp [sq_nonneg]

theorem minimum {s c D w h l u : ℝ} (hs : 0<s) (lo : l≤h) (hi : h≤u)
    (good : 2*D*c*(max l (min u (D*c/s)))≤s*((max l (min u (D*c/s)))^2+w^2-D^2)) :
    2*D*c*h≤s*(h^2+w^2-D^2) := by
  let y:=max l (min u (D*c/s))
  have H:=mul_le_mul_of_nonneg_left (projection (z:=D*c/s) lo hi) hs.le
  have cancel : s*(D*c/s)=D*c:=by field_simp
  change 2*D*c*y≤s*(y^2+w^2-D^2) at good
  change s*(y-D*c/s)^2≤s*(h-D*c/s)^2 at H
  linear_combination good+H-2*(h-y)*cancel

theorem cos_poly {g : ℝ} (h : 0≤g) (t : g≤1/2) : Real.cos g≤1-g^2/2+g^4/24 := by
  have h₂ : (g/2)^2≤1:=by
    simpa using pow_le_pow_left₀ (by linarith : 0≤g/2) (by linarith : g/2≤1) 2
  have hlo : 0≤g/2-(g/2)^3/6:=by
    nlinarith only [h,mul_le_mul_of_nonneg_right h₂ (show 0≤g/2 by linarith)]
  have hs:=pow_le_pow_left₀ hlo (Real.sin_ge_sub_cube (show 0≤g/2 by linarith)) 2
  have H:=Real.cos_two_mul_eq_one_sub (g/2)
  rw [show 2*(g/2)=g by ring] at H
  nlinarith only [hs,H,sq_nonneg (g^3)]

theorem sine_floor (fine : Bool) {x : ℝ} (x0 : 0≤x) (x1 : x≤1/2) :
    x-x^3/6+(if fine then x^5/192 else 0)≤Real.sin x := by
  cases fine
  · simpa using Real.sin_ge_sub_cube x0
  · have non : 0≤x/2:=by linarith only [x0]
    have cap : (x/2)^2≤1:=by
      simpa using pow_le_pow_left₀ non (show x/2≤1 by linarith only [x1]) 2
    have small : 0≤x/2-(x/2)^3/6:=by
      nlinarith only [non,mul_le_mul_of_nonneg_right cap non]
    have cos0:=Real.one_sub_sq_div_two_le_cos (x:=x/2)
    have sin0:=Real.sin_ge_sub_cube non
    have product:=mul_le_mul sin0 cos0 (show 0≤1-(x/2)^2/2 by linarith only [cap])
      (small.trans sin0)
    have double:=Real.sin_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at double
    simp only [ite_true]
    nlinarith only [product,double]

end DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
