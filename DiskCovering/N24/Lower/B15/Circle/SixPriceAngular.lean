module

public import DiskCovering.N24.Lower.B15.Circle.SixPriceData
public import DiskCovering.N24.Lower.B15.Circle.SixGuardFrame
meta import DiskCovering.N24.Lower.B15.Circle.SixPriceData
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardFrame

@[expose] public section

namespace DiskCovering.N24.B15.Circle.SixPrice
open SixGuardEnergy DiskCovering.Interval QuinticSimplex
open scoped BigOperators
noncomputable section

abbrev Idx := Fin 5 → Fin 6
def distance (p : PairId) := (ends p).2.val-(ends p).1.val
def inside (p : PairId) (j : Fin 6) := decide ((ends p).1≤j ∧ j<(ends p).2)
def chord (p : PairId) (k : ℕ) := SixPriceData.chords.getD (6*(distance p-1)+k) 0
def count (v : Idx) (p : PairId) := Radial.SevenHessian.tally ![inside p (v 0),inside p (v 1),inside p (v 2),inside p (v 3),inside p (v 4)]
def width : ℝ := Real.pi*(6*(GuardAngles.cap:ℝ)-1)
def widthBox := scaleBounds HighPrecisionTrig.piBounds (6*GuardAngles.cap-1)
theorem width_mem : Contains widthBox width := by
  convert scaleBounds_contains HighPrecisionTrig.piBounds_contains (6*GuardAngles.cap-1) using 1 <;> norm_num [width,widthBox,GuardAngles.cap]
theorem width_pos : 0<width := by unfold width; norm_num [GuardAngles.cap]; positivity
def centerTurn (p : PairId) : ℚ := (distance p:ℚ)*GuardAngles.cap-(6*GuardAngles.cap-1)/2
def center (p : PairId) : ℝ := 2*Real.pi*(centerTurn p:ℝ)
def signShift (p : PairId) (j : Fin 6) : ℝ := (Radial.SevenHessian.sgn (inside p j):ℝ)*width
def midpoint (p : PairId) (u : Pattern) :=
  let v:=centerTurn p
  let co : Bounds:=⟨(RationalTrig.cosTurnBounds v).1,(RationalTrig.cosTurnBounds v).2⟩
  let si : Bounds:=⟨(RationalTrig.sinTurnBounds v).1,(RationalTrig.sinTurnBounds v).2⟩
  subBounds (mulBounds co (Radial.SevenHessian.cosBox widthBox u))
    (mulBounds si (Radial.SevenHessian.sinBox widthBox u))
def remainderBox := scaleBounds (nonnegativePowBounds widthBox 6) (1/720)
def alphaTest (p : PairId) (u : Pattern) := decide
  ((chord p (Radial.SevenHessian.tally u):ℚ)/coeffScale ≤ 2*(1-(midpoint p u).hi-remainderBox.hi))

private theorem domain : ∀ p : PairId,0≤centerTurn p ∧ centerTurn p≤1 := by native_decide
private theorem valid : ∀ p u,alphaTest p u=true := by native_decide

theorem table_lower (p : PairId) (u : Pattern) :
    (chord p (Radial.SevenHessian.tally u):ℝ)/coeffScale ≤
    2*(1-(Real.cos (center p)*Radial.SevenHessian.cosPolar width u-
      Real.sin (center p)*Radial.SevenHessian.sinPolar width u)-width^6/720) := by
  have b:=Radial.SevenHessian.polar_boxes width_mem (by native_decide : 0≤widthBox.lo) u
  have c:=RationalTrig.cosTurn_enclosed _ (domain p)
  have s:=RationalTrig.sinTurn_enclosed _ (domain p)
  let C : Bounds:=⟨(RationalTrig.cosTurnBounds (centerTurn p)).1,(RationalTrig.cosTurnBounds (centerTurn p)).2⟩
  let S : Bounds:=⟨(RationalTrig.sinTurnBounds (centerTurn p)).1,(RationalTrig.sinTurnBounds (centerTurn p)).2⟩
  have hc : Contains C (Real.cos (center p)):=c
  have hs : Contains S (Real.sin (center p)):=s
  have mid:=subBounds_contains (mulBounds_contains hc b.1) (mulBounds_contains hs b.2)
  change Contains (midpoint p u) _ at mid
  have rem:=scaleBounds_contains (nonnegativePowBounds_contains (by native_decide : 0≤widthBox.lo) width_mem 6) (1/720)
  have rb : width^6/720≤(remainderBox.hi:ℝ) := by
    convert rem.2 using 1 <;> norm_num [remainderBox, div_eq_mul_inv]
  have chk:=of_decide_eq_true (valid p u)
  change (chord p (Radial.SevenHessian.tally u):ℚ)/coeffScale≤2*(1-(midpoint p u).hi-remainderBox.hi) at chk
  have chk' : (chord p (Radial.SevenHessian.tally u):ℝ)/coeffScale≤
      2*(1-((midpoint p u).hi:ℝ)-(remainderBox.hi:ℝ)) := by exact_mod_cast chk
  linarith [mid.2]

def mode (x : Fin 6 → ℝ) (p : PairId) := Real.cos (center p+∑ i,x i*signShift p i)

theorem chord_lower (x : Fin 6 → ℝ) (hn : ∀ i,0≤x i) (hs : ∑ i,x i=1) (p : PairId) :
    average5 x (fun i j k l n => (chord p (count ![i,j,k,l,n] p):ℝ)/coeffScale)≤2*(1-mode x p) := by
  exact Circle.bounded_chord (inside p) width (center p) width_pos
    (fun n=>(chord p n:ℝ)/coeffScale) (table_lower p) x hn hs

end
end DiskCovering.N24.B15.Circle.SixPrice
