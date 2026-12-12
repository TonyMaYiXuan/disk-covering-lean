module

public import DiskCovering.N29.Lower.B17.Fan.CentralScore
public import DiskCovering.Energy.Analytic.LinearCosineEnvelope
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Scalar weighted sine and chord-square support on an entire angular box.
The compensating slope is shared by three angles whose sum equals π. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar
open Exact.Interval Exact.Interval.ScalarTrigInterval

structure Coeff where
  w : ℚ
  d : ℚ
  e : ℚ
deriving DecidableEq, Inhabited

noncomputable def val (q : Coeff) (x : ℝ) := Real.sin (2*x)/2+2*(q.w:ℝ)*(1-Real.cos (2*x))+
    (q.e:ℝ)*Real.sin x-(q.d:ℝ)*x
noncomputable def slope (q : Coeff) (x : ℝ) := Real.cos (2*x)+4*(q.w:ℝ)*Real.sin (2*x)+
    (q.e:ℝ)*Real.cos x-q.d
def errorFactor (q : Coeff) : ℚ := 1+4*|q.w|+|q.e|/2

theorem cos_err (m h : ℝ) :
    |Real.cos (m+h)-Real.cos m+Real.sin m*h|≤h^2/2 := by
  have hc := Energy.Analytic.LinearCosineEnvelope.error m h
  rw [Energy.Analytic.LinearCosineEnvelope.value,show Real.cos (m+h)-(Real.cos m-Real.sin m*h)=Real.cos (m+h)-Real.cos m+Real.sin m*h by ring,sq_abs] at hc
  exact hc

theorem sin_err (m h : ℝ) :
    |Real.sin (m+h)-Real.sin m-Real.cos m*h|≤h^2/2 := by
  have h0 := cos_err (Real.pi/2-m) (-h)
  rw [show Real.pi/2-m+-h=Real.pi/2-(m+h) by ring,Real.cos_pi_div_two_sub,Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub,neg_sq,mul_neg,←sub_eq_add_neg] at h0
  exact h0

private theorem weighted (c x d : ℝ) (h : |x|≤d) : c*x≤|c| *d := by
  exact (le_abs_self _).trans ((abs_mul c x).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)))

theorem upper_tangent (q : Coeff) (m h : ℝ) :
    val q (m+h) ≤ val q m+slope q m*h+(errorFactor q:ℝ)*h^2 := by
  have s := weighted (1/2) _ _ (sin_err (2*m) (2*h))
  have c := weighted (-2*(q.w:ℝ)) _ _ (cos_err (2*m) (2*h))
  have e := weighted (q.e:ℝ) _ _ (sin_err m h)
  rw [abs_mul,abs_neg] at c
  norm_num at s c
  dsimp only [val,slope,errorFactor]
  push_cast
  rw [show 2*(m+h)=2*m+2*h by ring]
  nlinarith only [s,c,e]

structure Trigs where
  sin : Bounds
  cos : Bounds

def Trigs.ok (t : Trigs) (u : ℚ) := Exact.Interval.RationalTrig.checkSinTurn u t.sin.lo t.sin.hi &&
    Exact.Interval.RationalTrig.checkCosTurn u t.cos.lo t.cos.hi

theorem Trigs.correct {u : ℚ} {t : Trigs} (h : t.ok u=true) :
    Contains t.sin (Real.sin (2*Real.pi*(u:ℝ))) ∧ Contains t.cos (Real.cos (2*Real.pi*(u:ℝ))) := by
  obtain ⟨s,c⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ s,Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ c⟩

/-- Width and midpoint of a box use normalized half-turn coordinates. -/
def atMid (q : Coeff) (half full : Trigs) (m : ℚ) : Bounds :=
  subBounds (addBounds (addBounds (scaleBounds full.sin (1/2))
    (scaleBounds (subBounds (pointBounds 1) full.cos) (2*q.w))) (scaleBounds half.sin q.e))
    (scaleBounds piBounds (q.d*m))

def slopeAt (q : Coeff) (half full : Trigs) : Bounds :=
  subBounds (addBounds (addBounds full.cos (scaleBounds full.sin (4*q.w))) (scaleBounds half.cos q.e)) (pointBounds q.d)

def bill (q : Coeff) (half full : Trigs) (m width l : ℚ) : ℚ :=
  let h := piBounds.hi*width/2
  (subBounds (atMid q half full m) (scaleBounds piBounds (l*m))).hi+
    absUpper (subBounds (slopeAt q half full) (pointBounds l))*h+errorFactor q*h^2

theorem mid_sound {q : Coeff} {half full : Trigs} {m : ℚ} (hh : half.ok (m/2)=true) (hf : full.ok m=true) :
    Contains (atMid q half full m) (val q (Real.pi*(m:ℝ))) ∧
    Contains (slopeAt q half full) (slope q (Real.pi*(m:ℝ))) := by
  obtain ⟨f,g⟩ := Trigs.correct hf
  obtain ⟨a,b⟩ := Trigs.correct hh
  have ea : 2*Real.pi*((m/2:ℚ):ℝ)=Real.pi*(m:ℝ) := by push_cast;ring
  have eb : 2*Real.pi*(m:ℝ)=2*(Real.pi*(m:ℝ)) := by ring
  rw [ea] at a b
  rw [eb] at f g
  have P := subBounds_contains (addBounds_contains (addBounds_contains (scaleBounds_contains f (1/2))
    (scaleBounds_contains (subBounds_contains (pointBounds_contains 1) g) (2*q.w))) (scaleBounds_contains a q.e))
    (scaleBounds_contains pi_contains (q.d*m))
  have Q := subBounds_contains (addBounds_contains (addBounds_contains g (scaleBounds_contains f (4*q.w)))
    (scaleBounds_contains b q.e)) (pointBounds_contains q.d)
  constructor
  · convert P using 1 <;> dsimp only [val,atMid]; push_cast; ring
  · convert Q using 1 <;> dsimp only [slope,slopeAt]; push_cast; ring

theorem bill_sound {q : Coeff} {half full : Trigs} {m width l : ℚ} (hh : half.ok (m/2)=true) (hf : full.ok m=true)
    {x : ℝ} (range : |x-Real.pi*(m:ℝ)|≤Real.pi*(width:ℝ)/2) :
    val q x-(l:ℝ)*x≤(bill q half full m width l:ℝ) := by
  let M := Real.pi*(m:ℝ)
  let h := x-M
  let u := (piBounds.hi:ℝ)*(width:ℝ)/2
  have wpos : (0:ℝ)≤(width:ℝ) := by
    by_contra! neg
    have prod := mul_neg_of_pos_of_neg Real.pi_pos neg
    linarith only [range,abs_nonneg (x-Real.pi*(m:ℝ)),prod]
  have hw : |h|≤u := range.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_contains.2 wpos) (by norm_num))
  obtain ⟨V,S⟩ := mid_sound hh hf (q:=q)
  have T := (subBounds_contains V (scaleBounds_contains pi_contains (l*m))).2
  have A := absUpper_sound (subBounds_contains S (pointBounds_contains l))
  have mul : (slope q M-(l:ℝ))*h ≤ (absUpper (subBounds (slopeAt q half full) (pointBounds l)):ℝ)*u := calc
    _ ≤ |(slope q M-(l:ℝ))*h| := le_abs_self _
    _ = |slope q M-(l:ℝ)| * |h| := abs_mul _ _
    _ ≤ _ := mul_le_mul A hw (abs_nonneg _) (Rat.cast_nonneg.mpr (absUpper_nonneg _))
  have sq : h^2≤u^2 := by simpa using (sq_le_sq₀ (abs_nonneg h) ((abs_nonneg h).trans hw)).mpr hw
  have ef : (0:ℝ)≤(errorFactor q:ℝ) := by dsimp [errorFactor];push_cast;positivity
  have controlled := mul_le_mul_of_nonneg_left sq ef
  have ht := upper_tangent q M h
  rw [show M+h=x by dsimp [h];ring] at ht
  dsimp only [bill]
  push_cast at T ⊢
  change _≤_+_*u+_*u^2
  dsimp only [M,h] at mul ht T controlled
  nlinarith only [T,mul,controlled,ht]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar
