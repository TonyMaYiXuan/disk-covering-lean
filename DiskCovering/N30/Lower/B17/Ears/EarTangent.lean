module

public import DiskCovering.N30.Lower.B17.BareCollar.ChordFloor
public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarTangent
open Exact.Interval BareCollar.ChordFloor

structure Sample where
  turn : ℚ
  cosine : Bounds
  sine : Bounds
  deriving DecidableEq,Repr

def Sample.check (r : Sample) := Exact.Interval.RationalTrig50.checkCosPi (2*r.turn) r.cosine &&
  Exact.Interval.RationalTrig50.checkSinPi (2*r.turn) r.sine

def value (r : Sample) := addBounds r.sine (scaleBounds (subBounds (pointBounds 1) r.cosine) (1/2))
def slopeBox (r : Sample) := mulBounds Exact.Interval.RationalTrig50.piBounds (addBounds (scaleBounds r.cosine 2) r.sine)

structure Row where
  sample : Sample
  intercept : ℚ
  slope : ℚ
  deriving DecidableEq,Repr

def allowance (r : Row) := mulBounds (subBounds (slopeBox r.sample) (pointBounds r.slope))
  ⟨-r.sample.turn,1-r.sample.turn⟩

def Row.check (r : Row) := r.sample.check && decide
  (0≤r.sample.turn ∧ r.sample.turn≤69967/1000000 ∧
    r.intercept≤(value r.sample).lo-r.slope*r.sample.turn+(allowance r).lo)

noncomputable section

theorem Sample.sound (r : Sample) (checked : r.check=true) :
    Contains r.cosine (Real.cos (2*Real.pi*(r.turn:ℝ))) ∧
    Contains r.sine (Real.sin (2*Real.pi*(r.turn:ℝ))) := by
  obtain ⟨c,s⟩:=Bool.and_eq_true_iff.mp checked
  have hc:=Exact.Interval.RationalTrig50.checkCosPi_sound c
  have hs:=Exact.Interval.RationalTrig50.checkSinPi_sound s
  push_cast at hc hs
  rw [show Real.pi*(2*(r.turn:ℝ))=2*Real.pi*(r.turn:ℝ) by ring] at hc hs
  exact ⟨hc,hs⟩

def derivative (x : ℝ) := Real.cos x/2+Real.sin x/4
theorem hasDerivative (x : ℝ) : HasDerivAt charge (derivative x) x := by
  have hd : HasDerivAt charge (Real.cos x / 2 + (0 - -Real.sin x) / 4) x :=
    ((Real.hasDerivAt_sin x).div_const 2).add
      (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).div_const 4)
  have slope : Real.cos x / 2 + (0 - -Real.sin x) / 4 = derivative x := by
    unfold derivative
    ring
  exact slope ▸ hd

theorem convex : ConvexOn ℝ (Set.Icc 0 (11/25:ℝ)) charge := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=derivative)
    (f'':=fun x=> -Real.sin x/2+Real.cos x/4) (convex_Icc _ _)
  · unfold charge;fun_prop
  · intro x _;exact (hasDerivative x).hasDerivWithinAt
  · intro x _;exact (((Real.hasDerivAt_cos x).div_const 2).add
      ((Real.hasDerivAt_sin x).div_const 4)).hasDerivWithinAt
  · intro x hx
    have dom : x∈Set.Icc (0:ℝ) (11/25):=interior_subset hx
    nlinarith only [Real.sin_le dom.1,Real.one_sub_sq_div_two_le_cos (x:=x),dom.2,
      pow_le_pow_left₀ dom.1 dom.2 2]

theorem tangent {a x : ℝ} (ha : a∈Set.Icc (0:ℝ) (11/25)) (hx : x∈Set.Icc (0:ℝ) (11/25)) :
    charge a+derivative a*(x-a)≤charge x := by
  rcases lt_trichotomy x a with lt|rfl|gt
  · have hs:=convex.slope_le_of_hasDerivAt hx ha lt (hasDerivative a)
    rw [slope_def_field] at hs
    have h:=(div_le_iff₀ (sub_pos.mpr lt)).mp hs
    linarith only [h]
  · simp
  · have hs:=convex.le_slope_of_hasDerivAt ha hx gt (hasDerivative a)
    rw [slope_def_field] at hs
    have h:=(le_div_iff₀ (sub_pos.mpr gt)).mp hs
    linarith only [h]

theorem radians {x : ℝ} (hx : 0≤x ∧ x≤69967/1000000) : 2*Real.pi*x∈Set.Icc (0:ℝ) (11/25) := by
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hx.1
  · have h:=mul_le_mul_of_nonneg_right Real.pi_lt_d6.le hx.1
    linarith only [h,hx.2]

theorem piBox : Contains Exact.Interval.RationalTrig50.piBounds Real.pi := by
  have h:=Exact.Interval.RationalTrig50.pi_sound Exact.Interval.RationalTrig50.actual_pi_check
  exact ⟨h.1.le,h.2.le⟩

theorem Row.sound (r : Row) (ok : r.check=true) {x : ℝ} (hx : 0≤x ∧ x≤69967/1000000) :
    (r.intercept:ℝ)+(r.slope:ℝ)*x≤2*charge (2*Real.pi*x) := by
  obtain ⟨sample,h⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨a0,a1,fee⟩:=of_decide_eq_true h
  let a:ℝ:=r.sample.turn
  let z:=2*Real.pi*a
  have aR : 0≤a ∧ a≤69967/1000000:=by
    dsimp only [a]
    have hl : (0 : ℝ) ≤ (r.sample.turn : ℝ) := Rat.cast_nonneg.mpr a0
    have hu : (r.sample.turn : ℝ) ≤ ((69967/1000000 : ℚ) : ℝ) := Rat.cast_le.mpr a1
    push_cast at hu
    exact ⟨hl, hu⟩
  obtain ⟨hc,hs⟩:=r.sample.sound sample
  have v:=addBounds_contains hs
    (scaleBounds_contains (subBounds_contains (pointBounds_contains 1) hc) (1/2))
  have s:=mulBounds_contains piBox (addBounds_contains (scaleBounds_contains hc 2) hs)
  change Contains (value r.sample) (Real.sin z+(((1:ℚ):ℝ)-Real.cos z)*((1/2:ℚ):ℝ)) at v
  have delta : Contains ⟨-r.sample.turn,1-r.sample.turn⟩ (x-a) := by
    simp only [Contains,Rat.cast_neg,Rat.cast_sub,Rat.cast_one]
    dsimp only [a]
    constructor <;> linarith only [hx.1,hx.2]
  have e:=mulBounds_contains (subBounds_contains s (pointBounds_contains r.slope)) delta
  change Contains (allowance r) ((Real.pi*(Real.cos z*((2:ℚ):ℝ)+Real.sin z)-(r.slope:ℝ))*(x-a)) at e
  have f : (r.intercept:ℝ)≤((value r.sample).lo:ℝ)-(r.slope:ℝ)*a+((allowance r).lo:ℝ) := by
    dsimp only [a]
    exact_mod_cast fee
  have l:=tangent (radians aR) (radians hx)
  change charge z+derivative z*(2*Real.pi*x-z)≤charge (2*Real.pi*x) at l
  norm_num [charge,derivative] at v e l ⊢
  dsimp only [z] at v e l
  nlinarith only [f,v.1,e.1,l]

end
end DiskCovering.N30.Lower.B17.Ears.EarTangent
