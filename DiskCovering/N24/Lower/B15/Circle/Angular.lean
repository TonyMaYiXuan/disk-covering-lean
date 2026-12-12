module

public import DiskCovering.N24.Lower.B15.Circle.Network
public import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Angular
meta import DiskCovering.N24.Lower.B15.Circle.Network

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.Geometry.Basic (length)
open Exact.Interval Energy.Simplex.QuinticSimplex
open scoped BigOperators
noncomputable section

abbrev Pattern := Radial.SevenHessian.Pattern
abbrev tuple (i j k l n : Port) : Index := ![i,j,k,l,n]
def width : ℝ := Real.pi*(7/25)
def widthBox := scaleBounds Exact.Interval.HighPrecisionTrig.piBounds (7/25)
theorem width_mem : Contains widthBox width := by
  convert scaleBounds_contains Exact.Interval.HighPrecisionTrig.piBounds_contains (7/25) using 1 <;> norm_num [width,widthBox]
theorem width_pos : 0<width := by unfold width; positivity
def centerTurn (p : Pair) : ℚ := (distance p:ℚ)*(4/25)-7/50
def center (p : Pair) : ℝ := 2*Real.pi*(centerTurn p:ℝ)
def signShift (p : Pair) (j : Port) : ℝ := (Radial.SevenHessian.sgn (inside p j):ℝ)*width
def midpoint (p : Pair) (u : Pattern) :=
  let v:=centerTurn p
  let co : Bounds:=⟨(Exact.Interval.RationalTrig.cosTurnBounds v).1,(Exact.Interval.RationalTrig.cosTurnBounds v).2⟩
  let si : Bounds:=⟨(Exact.Interval.RationalTrig.sinTurnBounds v).1,(Exact.Interval.RationalTrig.sinTurnBounds v).2⟩
  subBounds (mulBounds co (Radial.SevenHessian.cosBox widthBox u))
    (mulBounds si (Radial.SevenHessian.sinBox widthBox u))
def remainderBox := scaleBounds (nonnegativePowBounds widthBox 6) (1/720)
def alphaTest (p : Pair) (u : Pattern) := decide
  ((chord p (Radial.SevenHessian.tally u):ℚ)/coeffScale ≤ 2*(1-(midpoint p u).hi-remainderBox.hi))

private theorem domain : ∀ p,0≤centerTurn p ∧ centerTurn p≤1 := by native_decide
private theorem valid : ∀ p u,alphaTest p u=true := by native_decide

theorem table_lower (p : Pair) (u : Pattern) :
    (chord p (Radial.SevenHessian.tally u):ℝ)/coeffScale ≤
    2*(1-(Real.cos (center p)*Radial.SevenHessian.cosPolar width u-
      Real.sin (center p)*Radial.SevenHessian.sinPolar width u)-width^6/720) := by
  have b:=Radial.SevenHessian.polar_boxes width_mem (by native_decide : 0≤widthBox.lo) u
  have c:=Exact.Interval.RationalTrig.cosTurn_enclosed _ (domain p)
  have s:=Exact.Interval.RationalTrig.sinTurn_enclosed _ (domain p)
  let C : Bounds:=⟨(Exact.Interval.RationalTrig.cosTurnBounds (centerTurn p)).1,(Exact.Interval.RationalTrig.cosTurnBounds (centerTurn p)).2⟩
  let S : Bounds:=⟨(Exact.Interval.RationalTrig.sinTurnBounds (centerTurn p)).1,(Exact.Interval.RationalTrig.sinTurnBounds (centerTurn p)).2⟩
  have hc : Contains C (Real.cos (center p)):=c
  have hs : Contains S (Real.sin (center p)):=s
  have mid:=subBounds_contains (mulBounds_contains hc b.1) (mulBounds_contains hs b.2)
  change Contains (midpoint p u) _ at mid
  have rem:=scaleBounds_contains (nonnegativePowBounds_contains (by native_decide : 0≤widthBox.lo) width_mem 6) (1/720)
  have rb : width^6/720≤(remainderBox.hi:ℝ) := by
    convert rem.2 using 1 <;> norm_num [remainderBox]; ring
  have chk:=of_decide_eq_true (valid p u)
  change (chord p (Radial.SevenHessian.tally u):ℚ)/coeffScale≤2*(1-(midpoint p u).hi-remainderBox.hi) at chk
  have chk' : (chord p (Radial.SevenHessian.tally u):ℝ)/coeffScale≤
      2*(1-((midpoint p u).hi:ℝ)-(remainderBox.hi:ℝ)) := by exact_mod_cast chk
  linarith [mid.2]

def mode (x : Port → ℝ) (p : Pair) := Real.cos (center p+∑ i,x i*signShift p i)

theorem bounded_chord {I : Type} [Fintype I] (mask : I → Bool)
    (width c : ℝ) (width_pos : 0<width) (A0 : ℕ → ℝ)
    (known : ∀ u : Pattern, A0 (Radial.SevenHessian.tally u) ≤ 2*(1-
      (Real.cos c*Radial.SevenHessian.cosPolar width u-Real.sin c*Radial.SevenHessian.sinPolar width u)-width^6/720))
    (x : I → ℝ) (hn : ∀ i,0≤x i) (hs : ∑ i,x i=1) :
    average5 x (fun i j k l n => A0 (Radial.SevenHessian.tally ![mask i,mask j,mask k,mask l,mask n]))≤
      2*(1-Real.cos (c+∑ i,x i*((Radial.SevenHessian.sgn (mask i):ℝ)*width))) := by
  let z := fun i => (Radial.SevenHessian.sgn (mask i):ℝ)*width
  let P:=polar5 z (1*Real.cos c) (-1*Real.sin c) (-1*Real.cos c/2)
    (1*Real.sin c/6) (1*Real.cos c/24) (-1*Real.sin c/120)
  let A:=fun i j k l n => A0 (Radial.SevenHessian.tally ![mask i,mask j,mask k,mask l,mask n])
  have per (i j k l n : I) : A i j k l n≤2*(1-P i j k l n-width^6/720) := by
    have eq := Radial.SevenHessian.polar_sign_identity mask width c i j k l n
    change A0 (Radial.SevenHessian.tally ![mask i,mask j,mask k,mask l,mask n])≤2*(1-P i j k l n-width^6/720)
    rw [show P i j k l n=_ from eq]
    exact known _
  let C : ℝ:=2*(1-width^6/720)
  have low:=average5_mono x hn A (fun i j k l n => C+(-2)*P i j k l n)
    (fun i j k l n => by dsimp only [C]; linarith [per i j k l n])
  rw [average5_add,average5_const x hs,average5_smul] at low
  have rep:=cosine5_representation x z hs 1 c
  change average5 x P=1*cosine5 c (∑ i,x i*z i) at rep
  rw [rep] at low
  have phase:=phase_abs_le x z hn hs width (fun i=>by
    cases h : mask i <;> simp [z,h,Radial.SevenHessian.sgn,abs_of_nonneg width_pos.le])
  have err:=(abs_le.mp (cosine5_error c (∑ i,x i*z i))).2
  have power:=pow_le_pow_left₀ (abs_nonneg _) phase 6
  change average5 x A≤2*(1-Real.cos (c+∑ i,x i*z i))
  dsimp only [C] at low
  linarith


theorem chord_lower (x : Port → ℝ) (hn : ∀ i,0≤x i) (hs : ∑ i,x i=1) (p : Pair) :
    average5 x (fun i j k l n => (chord p (count (tuple i j k l n) p):ℝ)/coeffScale)≤2*(1-mode x p) := by
  have cnt (i j k l n : Port) : count (tuple i j k l n) p=Radial.SevenHessian.tally ![(inside p) i,(inside p) j,(inside p) k,(inside p) l,(inside p) n] := by
      change ((List.ofFn (tuple i j k l n)).filter (inside p)).length=_
      simp only [tuple,Radial.SevenHessian.tally,List.ofFn_succ,List.ofFn_zero,
        Matrix.cons_val_zero,Matrix.cons_val_succ]
      cases h1 : (inside p) i <;> cases h2 : (inside p) j <;> cases h3 : (inside p) k <;> cases h4 : (inside p) l <;>
        cases h5 : (inside p) n <;> simp [h1,h2,h3,h4,h5]
  simpa only [cnt,mode,signShift] using bounded_chord (inside p) width (center p) width_pos
    (fun n=>(chord p n:ℝ)/coeffScale) (table_lower p) x hn hs

end
end DiskCovering.N24.Lower.B15.Circle
