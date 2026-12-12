module

public import DiskCovering.Energy.Analytic.SignedCircleTangent
public import DiskCovering.Exact.Interval.IntervalArithmetic
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Phases

open Exact.Interval
open Energy.Analytic.SignedCircleTangent

structure Pair where
  i : Fin 15
  j : Fin 15
  re : Int
  im : Int
  ca : Bounds
  sa : Bounds
  cm : Bounds
  sm : Bounds
  base : Int
  slope : Int
  err : Int
  realCurve : Int
  imagCurve : Int

def cap : ℚ := 54951279/125000000

def Pair.window (p : Pair) : Bounds :=
  ⟨2*Exact.Interval.ScalarTrigInterval.piBounds.lo-(15-p.j.val+p.i.val : ℚ)*cap,
    (p.j.val-p.i.val : ℚ)*cap⟩

def BoundsMid (s : Bounds) : ℚ := (s.hi+s.lo)/2
def BoundsRad (s : Bounds) : ℚ := (s.hi-s.lo)/2
def expand (s : Bounds) (r : ℚ) : Bounds := ⟨s.lo-r,s.hi+r⟩

def Pair.constantBounds (p : Pair) : Bounds :=
  addBounds (scaleBounds p.ca (2*p.re)) (scaleBounds p.sa (-2*p.im))

def Pair.linearBounds (p : Pair) : Bounds :=
  addBounds (scaleBounds p.sa (-p.re)) (scaleBounds p.ca (-p.im))

def Pair.curveReBounds (p : Pair) : Bounds :=
  scaleBounds (expand p.cm (BoundsRad p.window)) (-p.re)

def Pair.curveImBounds (p : Pair) : Bounds :=
  scaleBounds (expand p.sm (BoundsRad p.window)) p.im

def Pair.check (p : Pair) (a : ℚ) : Bool :=
  decide (p.i<p.j ∧ p.window.lo ≤ a ∧ a ≤ p.window.hi ∧ p.window.hi-p.window.lo≤1 ∧
    (p.base : ℚ)+2*p.err ≤ p.constantBounds.lo ∧
    (p.slope : ℚ)-p.err ≤ p.linearBounds.lo ∧ p.linearBounds.hi ≤ (p.slope : ℚ)+p.err ∧
    (p.realCurve : ℚ)≤p.curveReBounds.lo ∧ (p.imagCurve : ℚ)≤p.curveImBounds.lo) &&
    (Exact.Interval.RationalTrig.checkCosRadian a p.ca.lo p.ca.hi &&
    (Exact.Interval.RationalTrig.checkSinRadian a p.sa.lo p.sa.hi &&
    (Exact.Interval.RationalTrig.checkCosRadian (BoundsMid p.window) p.cm.lo p.cm.hi &&
     Exact.Interval.RationalTrig.checkSinRadian (BoundsMid p.window) p.sm.lo p.sm.hi)))

noncomputable section

def Pair.trig (p : Pair) (x : ℝ) := 2*((p.re : ℝ)*Real.cos x-(p.im : ℝ)*Real.sin x)

def Pair.quad (p : Pair) (z : ℝ) :=
  (p.base : ℝ)+2*(p.slope : ℝ)*z+((p.realCurve : ℝ)+p.imagCurve)*z^2

theorem Pair.tangent (p : Pair) (a : ℚ) (h : p.check a=true) (x : ℝ)
    (hx : Contains p.window x) : p.quad (x-a) ≤ p.trig x := by
  obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,hlo,hhi,hw,hc,hl,hu,hr,hi⟩ := of_decide_eq_true hs
  obtain ⟨hca,hg⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hsa,hg⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hcm,hsm⟩ := Bool.and_eq_true_iff.mp hg
  have hca' : Contains p.ca (Real.cos (a : ℝ)) := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hca
  have hsa' : Contains p.sa (Real.sin (a : ℝ)) := Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hsa
  have hA : Contains p.window (a : ℝ) := ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  have allmid : BoundsMid p.window-BoundsRad p.window ≤ p.window.lo ∧
      p.window.hi ≤ BoundsMid p.window+BoundsRad p.window := by
    constructor <;> unfold BoundsMid BoundsRad <;> linarith
  have reCur (y : ℝ) (hy : Contains p.window y) : (p.realCurve : ℝ) ≤ -(p.re : ℝ)*Real.cos y := by
    have hb := Exact.Interval.ScalarTrigInterval.cos_contains (b := expand p.cm (BoundsRad p.window))
      _ _ _ _ hcm allmid ⟨le_rfl,le_rfl⟩ hy
    have rr := (scaleBounds_contains (q := -(p.re : ℚ)) hb).1
    have hh : (p.realCurve : ℝ) ≤ (p.curveReBounds.lo : ℝ) := by exact_mod_cast hr
    dsimp [Pair.curveReBounds] at hh
    push_cast at rr
    linarith
  have imCur (y : ℝ) (hy : Contains p.window y) : (p.imagCurve : ℝ) ≤ (p.im : ℝ)*Real.sin y := by
    have hb := Exact.Interval.ScalarTrigInterval.sin_contains (b := expand p.sm (BoundsRad p.window))
      _ _ _ _ hsm allmid ⟨le_rfl,le_rfl⟩ hy
    have rr := (scaleBounds_contains (q := (p.im : ℚ)) hb).1
    have hh : (p.imagCurve : ℝ) ≤ (p.curveImBounds.lo : ℝ) := by exact_mod_cast hi
    dsimp [Pair.curveImBounds] at hh
    push_cast at rr
    linarith
  have hc' := addBounds_contains (scaleBounds_contains (q := 2*(p.re : ℚ)) hca')
    (scaleBounds_contains (q := -2*(p.im : ℚ)) hsa')
  have hl' := addBounds_contains (scaleBounds_contains (q := -(p.re : ℚ)) hsa')
    (scaleBounds_contains (q := -(p.im : ℚ)) hca')
  have hconstant : (p.base : ℝ)+2*p.err ≤ (p.constantBounds.lo : ℝ) := by exact_mod_cast hc
  have hll : (p.slope : ℝ)-p.err ≤ (p.linearBounds.lo : ℝ) := by exact_mod_cast hl
  have huu : (p.linearBounds.hi : ℝ) ≤ (p.slope : ℝ)+p.err := by exact_mod_cast hu
  change Contains p.constantBounds _ at hc'
  change Contains p.linearBounds _ at hl'
  obtain ⟨hc₀,_⟩ := hc'
  obtain ⟨hl₀,hl₁⟩ := hl'
  push_cast at hc₀ hl₀ hl₁
  let l : ℝ := -(p.re : ℝ)*Real.sin a-(p.im : ℝ)*Real.cos a
  have hL : |l-p.slope| ≤ (p.err : ℝ) := by
    apply abs_le.mpr; dsimp [l]; constructor <;> linarith
  have hw' : (p.window.hi : ℝ)-p.window.lo≤1 := by exact_mod_cast hw
  have hz : |x-a|≤1 := abs_le.mpr ⟨by linarith [hx.1,hA.2],by linarith [hx.2,hA.1]⟩
  have hproduct := mul_le_mul hL hz (abs_nonneg _) ((abs_nonneg _).trans hL)
  rw [← abs_mul,mul_one] at hproduct
  have hpay := (abs_le.mp hproduct).1
  have hre := signed_pair_tangent (k := -(p.re : ℝ)) (m := (p.realCurve : ℝ)) hA hx reCur
  have hcos (y : ℝ) : Real.cos (y-Real.pi/2)=Real.sin y := by simp [Real.cos_sub]
  have hsin (y : ℝ) : Real.sin (y-Real.pi/2)= -Real.cos y := by simp [Real.sin_sub]
  have him := signed_pair_tangent (k := (p.im : ℝ)) (m := (p.imagCurve : ℝ))
    (lo := (p.window.lo : ℝ)-Real.pi/2) (hi := (p.window.hi : ℝ)-Real.pi/2)
    (a := (a : ℝ)-Real.pi/2) (x := x-Real.pi/2)
    ⟨by linarith [hA.1],by linarith [hA.2]⟩ ⟨by linarith [hx.1],by linarith [hx.2]⟩
    (fun y hy => by
      have hh := imCur (y+Real.pi/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
      simpa only [← hcos (y+Real.pi/2),add_sub_cancel_right] using hh)
  simp only [hcos,hsin,sub_sub_sub_cancel_right] at him
  dsimp [l] at hpay
  unfold Pair.quad Pair.trig
  nlinarith only [hre,him,hpay,hconstant,hc₀]

end
end DiskCovering.N30.Lower.B15.Phases
