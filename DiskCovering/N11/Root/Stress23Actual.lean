module

public import DiskCovering.N11.Root.Stress23Checks

@[expose] public section

/-!
Geometric binding of the fixed rational stress gates and the exact real
linear solution. Matrix/graph semantics and finite arithmetic are imported
from their checked providers rather than re-elaborated in this proof body.
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace DiskCovering.N11.Root.RootStress23Actual11
open Geometry.Basic (vadd vsmul vsub)
open Geometry.Circle (circleDenominator)
open Energy.Graph (divergence scalarDivergence weightedForce)
open scoped BigOperators
open Lower.Candidate DiskCovering.N11.Root.RootJet11 DiskCovering.N11.Root.RootStress23 DiskCovering.N11.Root.RootFinish11 DiskCovering.N11.Root.RootAdapter11 DiskCovering.N11.Root.RootBalance11
noncomputable section

private theorem ySqrtCheck (checks : Checks) : sqrtCheck yInputBox yBox := checks.ySqrtCheck

private theorem eDenominatorPositive (checks : Checks) : 0 < eDenominatorBox.lo := checks.eDenominatorPositive

private theorem eComputedSubset (checks : Checks) : Exact.Interval.CheckSubset eComputedBox eBox := checks.eComputedSubset

private theorem fSqrtCheck (checks : Checks) : sqrtCheck fInputBox fBox := checks.fSqrtCheck

private theorem xShapeRatioDataCheck_true (checks : Checks) : xShapeRatioDataCheck = true := checks.xShapeRatioDataCheck_true

private theorem bShapeRatioDataCheck_true (checks : Checks) : bShapeRatioDataCheck = true := checks.bShapeRatioDataCheck_true

private theorem rShapeRatioDataCheck_true (checks : Checks) : rShapeRatioDataCheck = true := checks.rShapeRatioDataCheck_true

private theorem q0DenPositive (checks : Checks) : 0 < q0DenBox.lo := checks.q0DenPositive

private theorem q1DenPositive (checks : Checks) : 0 < q1DenBox.lo := checks.q1DenPositive

private theorem q2DenPositive (checks : Checks) : 0 < q2DenBox.lo := checks.q2DenPositive

private theorem q3HeightPositive (checks : Checks) : 0 < q3Box.y.lo := checks.q3HeightPositive

private theorem normalizedTableCheck_true (checks : Checks) : normalizedTableCheck := checks.normalizedTableCheck_true

private theorem sourceIntervalArrayDimensions (checks : Checks) : DiskCovering.N11.Root.RootStress23Data11.shapeIntervals.size = 3 ∧
    DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals.size = 29 ∧
    (∀ v : Node, (DiskCovering.N11.Root.RootStress23Data11.normalizedNodeIntervals[v.val]!).size = 2) := checks.sourceIntervalArrayDimensions

private theorem matrixPerturbationCheck_true (checks : Checks) : matrixPerturbationCheck := checks.matrixPerturbationCheck_true

private theorem sourceMatrixDataDimensions (checks : Checks) : DiskCovering.N11.Root.RootStress23Data11.matrixCenter.size = 23 ∧
    DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner.size = 23 ∧
    (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.matrixCenter[i.val]!).size = 23) ∧
    (∀ i : Fin 23, (DiskCovering.N11.Root.RootStress23Data11.rationalPreconditioner[i.val]!).size = 23) ∧
    DiskCovering.N11.Root.RootStress23Data11.untrustedWeightProposal.size = 23 ∧
    DiskCovering.N11.Root.RootStress23Data11.rhs.size = 23 := checks.sourceMatrixDataDimensions

private theorem stressRationalChecks_true (checks : Checks) : stressRationalChecks := checks.stressRationalChecks_true

theorem bconst_contains (q : ℚ) :
    Exact.Interval.Contains (bconst q) (q : ℝ) :=
  Exact.Interval.constant q

private theorem bconst_nat_contains (n : ℕ) :
    Exact.Interval.Contains (bconst (n : ℚ)) (n : ℝ) := by
  constructor <;> norm_num [Exact.Interval.Contains,bconst]

private theorem bconst_zero_contains :
    Exact.Interval.Contains (bconst (0 : ℚ)) (0 : ℝ) := by
  simpa [bconst] using bconst_contains (0 : ℚ)

private theorem bconst_neg_one_contains :
    Exact.Interval.Contains (bconst (-1 : ℚ)) (-1 : ℝ) := by
  simpa [bconst] using bconst_contains (-1 : ℚ)

theorem badd_check (a b : B) : Exact.Interval.CheckAdd a b (badd a b) := by
  simp [Exact.Interval.CheckAdd,badd]

theorem bneg_check (a : B) : Exact.Interval.CheckNeg a (bneg a) := by
  simp [Exact.Interval.CheckNeg,bneg]

theorem bmul_check (a b : B) : Exact.Interval.CheckMul a b (bmul a b) := by
  simp [Exact.Interval.CheckMul,bmul,bmin4,bmax4]

theorem badd_contains {a b : B} {x y : ℝ}
    (ha : Exact.Interval.Contains a x)
    (hb : Exact.Interval.Contains b y) :
    Exact.Interval.Contains (badd a b) (x+y) :=
  Exact.Interval.add (badd_check a b) ha hb

theorem bneg_contains {a : B} {x : ℝ}
    (ha : Exact.Interval.Contains a x) :
    Exact.Interval.Contains (bneg a) (-x) :=
  Exact.Interval.neg (bneg_check a) ha

theorem bsub_contains {a b : B} {x y : ℝ}
    (ha : Exact.Interval.Contains a x)
    (hb : Exact.Interval.Contains b y) :
    Exact.Interval.Contains (bsub a b) (x-y) := by
  simpa [bsub,sub_eq_add_neg] using badd_contains ha (bneg_contains hb)

theorem bmul_contains {a b : B} {x y : ℝ}
    (ha : Exact.Interval.Contains a x)
    (hb : Exact.Interval.Contains b y) :
    Exact.Interval.Contains (bmul a b) (x*y) :=
  Exact.Interval.mul (bmul_check a b) ha hb

theorem binv_contains {a : B} {x : ℝ}
    (hpos : 0 < a.lo)
    (ha : Exact.Interval.Contains a x) :
    Exact.Interval.Contains (binv a) x⁻¹ := by
  have hi : Exact.Interval.CheckInv a (binv a) := by
    simp [Exact.Interval.CheckInv,binv,hpos]
  exact Exact.Interval.inv hi ha

theorem bsqrt_contains {a c : B} {x : ℝ}
    (hc : sqrtCheck a c)
    (ha : Exact.Interval.Contains a x) :
    Exact.Interval.Contains c (Real.sqrt x) :=
  Exact.Interval.sqrt hc ha

theorem padd_contains {p q : PBox} {x y : DiskCovering.Point}
    (hp : PContains p x) (hq : PContains q y) :
    PContains (padd p q) (Geometry.Basic.vadd x y) := by
  exact ⟨badd_contains hp.1 hq.1,badd_contains hp.2 hq.2⟩

theorem pneg_contains {p : PBox} {x : DiskCovering.Point}
    (hp : PContains p x) : PContains (pneg p) (-x.1,-x.2) := by
  exact ⟨bneg_contains hp.1,bneg_contains hp.2⟩

theorem psub_contains {p q : PBox} {x y : DiskCovering.Point}
    (hp : PContains p x) (hq : PContains q y) :
    PContains (psub p q) (Geometry.Basic.vsub x y) := by
  exact ⟨bsub_contains hp.1 hq.1,bsub_contains hp.2 hq.2⟩

theorem pscale_contains {a : B} {r : ℝ} {p : PBox} {x : DiskCovering.Point}
    (ha : Exact.Interval.Contains a r) (hp : PContains p x) :
    PContains (pscale a p) (Geometry.Basic.vsmul r x) := by
  exact ⟨bmul_contains ha hp.1,bmul_contains ha hp.2⟩

theorem pdot_contains {p q : PBox} {x y : DiskCovering.Point}
    (hp : PContains p x) (hq : PContains q y) :
    Exact.Interval.Contains (pdot p q) (Geometry.Basic.dot x y) := by
  simpa [pdot,Geometry.Basic.dot] using badd_contains
    (bmul_contains hp.1 hq.1) (bmul_contains hp.2 hq.2)

theorem pmirror_contains {p : PBox} {x : DiskCovering.Point}
    (hp : PContains p x) :
    PContains (pmirror p) (Geometry.Circle.mirror x) := by
  exact ⟨hp.1,bneg_contains hp.2⟩

theorem pturn_contains {p : PBox} {x : DiskCovering.Point}
    (hp : PContains p x) :
    PContains (pturn p) (DiskCovering.N11.Root.RootBalance11.quarterTurn x) := by
  exact ⟨bneg_contains hp.2,hp.1⟩

theorem pcircleDen_contains {r : B} {R : ℝ} {q u : PBox}
    {x y : DiskCovering.Point}
    (hr : Exact.Interval.Contains r R)
    (hq : PContains q x) (hu : PContains u y) :
    Exact.Interval.Contains (pcircleDen r q u)
      (Geometry.Circle.circleDenominator R x y) := by
  simpa [pcircleDen,Geometry.Circle.circleDenominator,Geometry.Basic.dot,pow_two] using
    bsub_contains
      (badd_contains (bmul_contains hr hr)
        (bconst_contains 1))
      (bmul_contains (bconst_contains 2) (pdot_contains hq hu))

theorem potherCircle_contains {r den : B} {R : ℝ}
    {q u : PBox} {x y : DiskCovering.Point}
    (hr : Exact.Interval.Contains r R)
    (hdenpos : 0 < den.lo)
    (hden : Exact.Interval.Contains den (Geometry.Circle.circleDenominator R x y))
    (hq : PContains q x) (hu : PContains u y) :
    PContains (potherCircle r q u den) (Geometry.Circle.otherCirclePoint R x y) := by
  have hratio : Exact.Interval.Contains
      (bmul (bsub (bmul r r) (bconst 1)) (binv den))
      ((R^2-1)/(Geometry.Circle.circleDenominator R x y)) := by
    have hnum := bsub_contains (bmul_contains hr hr)
      (bconst_contains 1)
    have hinv := binv_contains hdenpos hden
    simpa [div_eq_mul_inv,pow_two] using bmul_contains hnum hinv
  have hdiff := psub_contains hq hu
  have hscale := pscale_contains hratio hdiff
  simpa [potherCircle,Geometry.Circle.otherCirclePoint,
    Geometry.Basic.vsub,Geometry.Basic.vsmul,div_eq_mul_inv,pow_two] using
      psub_contains hscale hu

private theorem inverseRadiusDerivative_ne :
    Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
      inverseRadius ≠ 0 := by
  have hc := DiskCovering.N11.Root.RootCertificate11.actual_check
  have hd := DiskCovering.N11.Root.RootCertificate11.derivativeEvaluation_of_check DiskCovering.N11.Root.RootCertificate11.actual hc
  have hparts : DiskCovering.N11.Root.RootCertificate11.rootInputCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.xPolynomialCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.bPolynomialCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.derivativePolynomialCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.xRatioCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.bRatioCheck DiskCovering.N11.Root.RootCertificate11.actual = true := by
    simpa only [DiskCovering.N11.Root.RootCertificate11.checkRoot11,Bool.and_eq_true,and_assoc] using hc
  have hfacts : DiskCovering.N11.Root.RootCertificate11.ratioFacts
      DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
      DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701
      DiskCovering.N11.Root.RootCertificate11.xBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.xBoxLowerDenominator
      DiskCovering.N11.Root.RootCertificate11.xBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.xBoxUpperDenominator := by
    have hratio : DiskCovering.N11.Root.RootCertificate11.ratioCheck
        DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
        DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701
        DiskCovering.N11.Root.RootCertificate11.xBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.xBoxLowerDenominator
        DiskCovering.N11.Root.RootCertificate11.xBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.xBoxUpperDenominator = true := by
      simpa only [DiskCovering.N11.Root.RootCertificate11.xRatioCheck] using hparts.2.2.2.2.1
    have hdec : decide (DiskCovering.N11.Root.RootCertificate11.ratioFacts
        DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
        DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701
        DiskCovering.N11.Root.RootCertificate11.xBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.xBoxLowerDenominator
        DiskCovering.N11.Root.RootCertificate11.xBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.xBoxUpperDenominator) = true := by
      simpa only [DiskCovering.N11.Root.RootCertificate11.ratioCheck] using hratio
    exact of_decide_eq_true hdec
  have hdl : (0 : ℝ) <
      (DiskCovering.N11.Root.RootCertificate11.denominatorLower
        DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701 : ℝ) := by
    exact_mod_cast hfacts.2.1
  have hdu : (DiskCovering.N11.Root.RootCertificate11.denominatorLower
      DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701 : ℝ) ≤
      1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
          inverseRadius) := by
    dsimp [DiskCovering.N11.Root.RootCertificate11.denominatorLower]
    push_cast
    have hn := neg_le_neg hd.2
    nlinarith
  have hactual : 0 < 1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
      Exact.Interval.IntervalHorner.eval (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
        inverseRadius) := lt_of_lt_of_le hdl hdu
  intro hz
  rw [hz] at hactual
  norm_num at hactual

private theorem positive_ratio_enclosure {nlo n nhi dlo d dhi : ℝ}
    (hnlo : 0 < nlo) (hdlo : 0 < dlo)
    (hn : nlo ≤ n ∧ n ≤ nhi) (hd : dlo ≤ d ∧ d ≤ dhi) :
    nlo/dhi ≤ n/d ∧ n/d ≤ nhi/dlo := by
  have hn0 : 0 ≤ n := le_trans hnlo.le hn.1
  have hnhi : 0 ≤ nhi := le_trans hn0 hn.2
  have hdpos : 0 < d := lt_of_lt_of_le hdlo hd.1
  have hdhi : 0 < dhi := lt_of_lt_of_le hdpos hd.2
  have hlow : nlo*d ≤ n*dhi := by
    calc
      nlo*d ≤ n*d := mul_le_mul_of_nonneg_right hn.1 hdpos.le
      _ ≤ n*dhi := mul_le_mul_of_nonneg_left hd.2 hn0
  have hupp : n*dlo ≤ nhi*d := by
    calc
      n*dlo ≤ nhi*dlo := mul_le_mul_of_nonneg_right hn.2 hdlo.le
      _ ≤ nhi*d := mul_le_mul_of_nonneg_left hd.1 hnhi
  constructor
  · exact (div_le_div_iff₀ hdhi hdpos).2 hlow
  · exact (div_le_div_iff₀ hdpos hdlo).2 hupp

private theorem source_shape_enclosures (checks : Checks) :
    xShapeContained ∧ bShapeContained ∧ rShapeContained := by
  have hc := DiskCovering.N11.Root.RootCertificate11.actual_check
  have hx := DiskCovering.N11.Root.RootCertificate11.xEvaluation_of_check DiskCovering.N11.Root.RootCertificate11.actual hc
  have hb := DiskCovering.N11.Root.RootCertificate11.bEvaluation_of_check DiskCovering.N11.Root.RootCertificate11.actual hc
  have hd := DiskCovering.N11.Root.RootCertificate11.derivativeEvaluation_of_check DiskCovering.N11.Root.RootCertificate11.actual hc
  have hscale : 0 < (DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) := by
    exact_mod_cast DiskCovering.N11.Root.RootCertificate11.intervalScale_pos
  have hxNInt :
      (DiskCovering.N11.Root.RootCertificate11.numeratorLower DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds : ℝ) ≤
        -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ∧
      -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ≤
        (DiskCovering.N11.Root.RootCertificate11.numeratorUpper DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds : ℝ) := by
    constructor <;>
      simp only [DiskCovering.N11.Root.RootCertificate11.numeratorLower,DiskCovering.N11.Root.RootCertificate11.numeratorUpper,
        Int.cast_neg] <;> nlinarith [hx.1,hx.2]
  have hbNInt :
      (DiskCovering.N11.Root.RootCertificate11.numeratorLower DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds : ℝ) ≤
        -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ∧
      -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ≤
        (DiskCovering.N11.Root.RootCertificate11.numeratorUpper DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds : ℝ) := by
    constructor <;>
      simp only [DiskCovering.N11.Root.RootCertificate11.numeratorLower,DiskCovering.N11.Root.RootCertificate11.numeratorUpper,
        Int.cast_neg] <;> nlinarith [hb.1,hb.2]
  have hxDInt :
      (DiskCovering.N11.Root.RootCertificate11.denominatorLower DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701 : ℝ) ≤
        1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval
            (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ∧
      1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval
            (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ≤
        (DiskCovering.N11.Root.RootCertificate11.denominatorUpper DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701 : ℝ) := by
    constructor <;>
      simp only [DiskCovering.N11.Root.RootCertificate11.denominatorLower,DiskCovering.N11.Root.RootCertificate11.denominatorUpper,
        Int.cast_mul,Int.cast_neg,Int.cast_ofNat] <;>
      nlinarith [hd.1,hd.2,hscale]
  have hbDInt :
      (DiskCovering.N11.Root.RootCertificate11.denominatorLower DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105 : ℝ) ≤
        105 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval
            (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ∧
      105 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval
            (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ≤
        (DiskCovering.N11.Root.RootCertificate11.denominatorUpper DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105 : ℝ) := by
    constructor <;>
      simp only [DiskCovering.N11.Root.RootCertificate11.denominatorLower,DiskCovering.N11.Root.RootCertificate11.denominatorUpper,
        Int.cast_mul,Int.cast_neg,Int.cast_ofNat] <;>
      nlinarith [hd.1,hd.2,hscale]
  have hxs : (xNumeratorLoQ : ℝ) ≤
      -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ∧
      -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ≤ (xNumeratorHiQ : ℝ) := by
    simpa [xNumeratorLoQ,xNumeratorHiQ] using hxNInt
  have hbs : (bNumeratorLoQ : ℝ) ≤
      -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ∧
      -(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ≤ (bNumeratorHiQ : ℝ) := by
    simpa [bNumeratorLoQ,bNumeratorHiQ] using hbNInt
  have hxd : (xDenominatorLoQ : ℝ) ≤
      1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ∧
      1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ≤
        (xDenominatorHiQ : ℝ) := by
    simpa [xDenominatorLoQ,xDenominatorHiQ] using hxDInt
  have hbd : (bDenominatorLoQ : ℝ) ≤
      105 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ∧
      105 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ≤
        (bDenominatorHiQ : ℝ) := by
    simpa [bDenominatorLoQ,bDenominatorHiQ] using hbDInt
  have hparts : DiskCovering.N11.Root.RootCertificate11.rootInputCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.xPolynomialCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.bPolynomialCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.derivativePolynomialCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.xRatioCheck DiskCovering.N11.Root.RootCertificate11.actual = true ∧
      DiskCovering.N11.Root.RootCertificate11.bRatioCheck DiskCovering.N11.Root.RootCertificate11.actual = true := by
    simpa only [DiskCovering.N11.Root.RootCertificate11.checkRoot11,Bool.and_eq_true,and_assoc] using hc
  have hfacts : DiskCovering.N11.Root.RootCertificate11.ratioFacts
      DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
      DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701
      DiskCovering.N11.Root.RootCertificate11.xBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.xBoxLowerDenominator
      DiskCovering.N11.Root.RootCertificate11.xBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.xBoxUpperDenominator := by
    have hratio : DiskCovering.N11.Root.RootCertificate11.ratioCheck
        DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
        DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701
        DiskCovering.N11.Root.RootCertificate11.xBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.xBoxLowerDenominator
        DiskCovering.N11.Root.RootCertificate11.xBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.xBoxUpperDenominator = true := by
      simpa only [DiskCovering.N11.Root.RootCertificate11.xRatioCheck] using hparts.2.2.2.2.1
    have hdec : decide (DiskCovering.N11.Root.RootCertificate11.ratioFacts
        DiskCovering.N11.Root.RootCertificate11.actual.xNumeratorBounds
        DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 1701
        DiskCovering.N11.Root.RootCertificate11.xBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.xBoxLowerDenominator
        DiskCovering.N11.Root.RootCertificate11.xBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.xBoxUpperDenominator) = true := by
      simpa only [DiskCovering.N11.Root.RootCertificate11.ratioCheck] using hratio
    exact of_decide_eq_true hdec
  have hnloQ : (0 : ℚ) < xNumeratorLoQ := by
    unfold xNumeratorLoQ
    exact_mod_cast hfacts.1
  have hdloQ : (0 : ℚ) < xDenominatorLoQ := by
    unfold xDenominatorLoQ
    exact_mod_cast hfacts.2.1
  have hnlo : 0 < (xNumeratorLoQ : ℝ) := by exact_mod_cast hnloQ
  have hdlo : 0 < (xDenominatorLoQ : ℝ) := by exact_mod_cast hdloQ
  have hxf := positive_ratio_enclosure hnlo hdlo hxs hxd
  have hxdata : (shapeX.lo : ℝ) ≤
      (xNumeratorLoQ : ℝ)/(xDenominatorHiQ : ℝ) ∧
      (xNumeratorHiQ : ℝ)/(xDenominatorLoQ : ℝ) ≤ shapeX.hi := by
    have hc' := of_decide_eq_true (xShapeRatioDataCheck_true checks)
    exact_mod_cast hc'
  have hxparam : candidateParameters.x =
      (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
        Exact.Interval.IntervalHorner.eval shapeXCoeffs
          inverseRadius) /
       (1701 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval
            (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
            inverseRadius)) := by
    simp only [candidateParameters]
    field_simp [show (DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) ≠ 0 by
      exact_mod_cast ne_of_gt DiskCovering.N11.Root.RootCertificate11.intervalScale_pos,
      inverseRadiusDerivative_ne]
  refine ⟨?_,?_,?_⟩
  · change (shapeX.lo : ℝ) ≤ candidateParameters.x ∧
      candidateParameters.x ≤ shapeX.hi
    rw [hxparam]
    exact ⟨hxdata.1.trans hxf.1,hxf.2.trans hxdata.2⟩
  · have hbrfacts : DiskCovering.N11.Root.RootCertificate11.ratioFacts
        DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds
        DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105
        DiskCovering.N11.Root.RootCertificate11.bBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.bBoxLowerDenominator
        DiskCovering.N11.Root.RootCertificate11.bBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.bBoxUpperDenominator := by
      have hratio : DiskCovering.N11.Root.RootCertificate11.ratioCheck
          DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds
          DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105
          DiskCovering.N11.Root.RootCertificate11.bBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.bBoxLowerDenominator
          DiskCovering.N11.Root.RootCertificate11.bBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.bBoxUpperDenominator = true := by
        simpa only [DiskCovering.N11.Root.RootCertificate11.bRatioCheck] using hparts.2.2.2.2.2
      have hdec : decide (DiskCovering.N11.Root.RootCertificate11.ratioFacts
          DiskCovering.N11.Root.RootCertificate11.actual.bNumeratorBounds
          DiskCovering.N11.Root.RootCertificate11.actual.derivativeBounds 105
          DiskCovering.N11.Root.RootCertificate11.bBoxLowerNumerator DiskCovering.N11.Root.RootCertificate11.bBoxLowerDenominator
          DiskCovering.N11.Root.RootCertificate11.bBoxUpperNumerator DiskCovering.N11.Root.RootCertificate11.bBoxUpperDenominator) = true := by
        simpa only [DiskCovering.N11.Root.RootCertificate11.ratioCheck] using hratio
      exact of_decide_eq_true hdec
    have hbnloQ : (0 : ℚ) < bNumeratorLoQ := by
      unfold bNumeratorLoQ
      exact_mod_cast hbrfacts.1
    have hbdloQ : (0 : ℚ) < bDenominatorLoQ := by
      unfold bDenominatorLoQ
      exact_mod_cast hbrfacts.2.1
    have hbnlo : 0 < (bNumeratorLoQ : ℝ) := by exact_mod_cast hbnloQ
    have hbdlo : 0 < (bDenominatorLoQ : ℝ) := by exact_mod_cast hbdloQ
    have hbr := positive_ratio_enclosure hbnlo hbdlo hbs hbd
    have hbdata : (shapeB.lo : ℝ) ≤
        (bNumeratorLoQ : ℝ)/(bDenominatorHiQ : ℝ) ∧
        (bNumeratorHiQ : ℝ)/(bDenominatorLoQ : ℝ) ≤ shapeB.hi := by
      exact_mod_cast of_decide_eq_true (bShapeRatioDataCheck_true checks)
    have hbparam : candidateParameters.b =
        (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
          Exact.Interval.IntervalHorner.eval shapeBCoeffs
            inverseRadius) /
         (105 * (-(DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) *
            Exact.Interval.IntervalHorner.eval
              (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
              inverseRadius)) := by
      simp only [candidateParameters]
      field_simp [show (DiskCovering.N11.Root.RootCertificate11.intervalScale : ℝ) ≠ 0 by
        exact_mod_cast ne_of_gt DiskCovering.N11.Root.RootCertificate11.intervalScale_pos,
        inverseRadiusDerivative_ne]
    change (shapeB.lo : ℝ) ≤ candidateParameters.b ∧
      candidateParameters.b ≤ shapeB.hi
    rw [hbparam]
    exact ⟨hbdata.1.trans hbr.1,hbr.2.trans hbdata.2⟩
  · have hr := DiskCovering.N11.Root.RootCertificate11.rootBox_of_check DiskCovering.N11.Root.RootCertificate11.actual hc
    have hdataQ := of_decide_eq_true (rShapeRatioDataCheck_true checks)
    have hdataCast :
        (shapeR.lo : ℝ) ≤
          (((DiskCovering.N11.Root.RootCertificate11.actual.lower : ℚ) /
            (DiskCovering.N11.Root.RootCertificate11.actual.denominator : ℚ) : ℚ) : ℝ) ∧
        (((DiskCovering.N11.Root.RootCertificate11.actual.upper : ℚ) /
            (DiskCovering.N11.Root.RootCertificate11.actual.denominator : ℚ) : ℚ) : ℝ) ≤ shapeR.hi := by
      exact_mod_cast hdataQ
    have hdata :
        (shapeR.lo : ℝ) ≤ DiskCovering.N11.Root.RootCertificate11.intervalLower DiskCovering.N11.Root.RootCertificate11.actual ∧
        DiskCovering.N11.Root.RootCertificate11.intervalUpper DiskCovering.N11.Root.RootCertificate11.actual ≤ shapeR.hi := by
      simpa [DiskCovering.N11.Root.RootCertificate11.intervalLower,DiskCovering.N11.Root.RootCertificate11.intervalUpper] using
        hdataCast
    change (shapeR.lo : ℝ) ≤ candidateParameters.R ∧
      candidateParameters.R ≤ shapeR.hi
    simpa [candidateParameters] using
      ⟨hdata.1.trans hr.1,hr.2.trans hdata.2⟩

private theorem source_y_enclosure (checks : Checks) :
    Exact.Interval.Contains yBox candidateParameters.y := by
  have hsx := (source_shape_enclosures checks)
  have hyInput : Exact.Interval.Contains yInputBox
      (1-candidateParameters.x^2) := by
    change Exact.Interval.Contains
      (bsub (bconst 1) (bmul shapeX shapeX)) _
    simpa [bconst,pow_two] using
      bsub_contains (bconst_contains 1)
        (bmul_contains hsx.1 hsx.1)
  have hy := bsqrt_contains (ySqrtCheck checks) hyInput
  simpa [candidateParameters,DiskCovering.N11.Root.Parameters.y] using hy

private theorem source_e_enclosure (checks : Checks) :
    Exact.Interval.Contains eBox candidateParameters.e := by
  have hs := (source_shape_enclosures checks)
  have hnum : Exact.Interval.Contains eNumeratorBox
      (candidateParameters.R^2-candidateParameters.b^2-1) := by
    change Exact.Interval.Contains
      (bsub (bsub (bmul shapeR shapeR) (bmul shapeB shapeB)) (bconst 1)) _
    simpa [bconst,pow_two] using
      bsub_contains
        (bsub_contains (bmul_contains hs.2.2 hs.2.2)
          (bmul_contains hs.2.1 hs.2.1))
        (bconst_contains 1)
  have hden : Exact.Interval.Contains eDenominatorBox
      (2*candidateParameters.b) := by
    change Exact.Interval.Contains (bmul twoB shapeB) _
    simpa [twoB,bconst] using
      bmul_contains (bconst_contains 2) hs.2.1
  have hratio : Exact.Interval.Contains eComputedBox
      ((candidateParameters.R^2-candidateParameters.b^2-1)/
        (2*candidateParameters.b)) := by
    have hinv := binv_contains (eDenominatorPositive checks) hden
    simpa [eComputedBox,div_eq_mul_inv,pow_two] using bmul_contains hnum hinv
  have he := Exact.Interval.subset (eComputedSubset checks) hratio
  simpa [candidateParameters,DiskCovering.N11.Root.Parameters.e] using he

private theorem source_f_enclosure (checks : Checks) :
    Exact.Interval.Contains fBox candidateParameters.f := by
  have he := (source_e_enclosure checks)
  have hinput : Exact.Interval.Contains fInputBox
      (1-candidateParameters.e^2) := by
    change Exact.Interval.Contains
      (bsub (bconst 1) (bmul eBox eBox)) _
    simpa [bconst,pow_two] using
      bsub_contains (bconst_contains 1) (bmul_contains he he)
  have hf := bsqrt_contains (fSqrtCheck checks) hinput
  simpa [candidateParameters,DiskCovering.N11.Root.Parameters.f] using hf

private theorem source_chart_boxes (checks : Checks) :
    PContains uMinusBox candidateParameters.uMinus ∧
    PContains uPlusBox candidateParameters.uPlus ∧
    PContains q0Box candidateParameters.q0 ∧
    PContains c3Box candidateParameters.c3 ∧
    PContains q1Box candidateParameters.q1 ∧
    Exact.Interval.Contains hBox candidateParameters.h ∧
    Exact.Interval.Contains dBox candidateParameters.d ∧
    PContains uLastBox candidateParameters.uLast ∧
    PContains c5Box candidateParameters.c5 ∧
    PContains q2Box candidateParameters.q2 ∧
    PContains c7Box candidateParameters.c7 ∧
    PContains q3Box candidateParameters.q3 := by
  have hs := (source_shape_enclosures checks)
  have hy := (source_y_enclosure checks)
  have he := (source_e_enclosure checks)
  have hf := (source_f_enclosure checks)
  have huMinus : PContains uMinusBox candidateParameters.uMinus := by
    exact ⟨hs.1,bneg_contains hy⟩
  have huPlus : PContains uPlusBox candidateParameters.uPlus := by
    exact ⟨hs.1,hy⟩
  have hq0 : PContains q0Box candidateParameters.q0 := by
    exact ⟨badd_contains hs.2.1 he,hf⟩
  have hc3 : PContains c3Box candidateParameters.c3 := by
    simpa [c3Box,DiskCovering.N11.Root.Parameters.c3] using psub_contains hq0 huMinus
  have hq0d : Exact.Interval.Contains q0DenBox
      (Geometry.Circle.circleDenominator candidateParameters.R
        candidateParameters.q0 candidateParameters.uMinus) :=
    pcircleDen_contains hs.2.2 hq0 huMinus
  have hq1 : PContains q1Box candidateParameters.q1 := by
    simpa [q1Box,DiskCovering.N11.Root.Parameters.q1] using potherCircle_contains hs.2.2
      (q0DenPositive checks) hq0d hq0 huMinus
  have hh : Exact.Interval.Contains hBox candidateParameters.h := by
    simpa [hBox,DiskCovering.N11.Root.Parameters.h] using bsub_contains hc3.1 hq1.1
  have hd : Exact.Interval.Contains dBox candidateParameters.d := by
    simpa [dBox,DiskCovering.N11.Root.Parameters.d] using bsub_contains hq1.2 hc3.2
  have huLast : PContains uLastBox candidateParameters.uLast := by
    change Exact.Interval.Contains hBox candidateParameters.h ∧
      Exact.Interval.Contains dBox candidateParameters.d
    exact ⟨hh,hd⟩
  have hc5 : PContains c5Box candidateParameters.c5 := by
    simpa [c5Box,DiskCovering.N11.Root.Parameters.c5] using psub_contains hq1 huPlus
  have hq1d : Exact.Interval.Contains q1DenBox
      (Geometry.Circle.circleDenominator candidateParameters.R
        candidateParameters.q1 candidateParameters.uPlus) :=
    pcircleDen_contains hs.2.2 hq1 huPlus
  have hq2 : PContains q2Box candidateParameters.q2 := by
    simpa [q2Box,DiskCovering.N11.Root.Parameters.q2] using potherCircle_contains hs.2.2
      (q1DenPositive checks) hq1d hq1 huPlus
  have hc7 : PContains c7Box candidateParameters.c7 := by
    simpa [c7Box,DiskCovering.N11.Root.Parameters.c7] using psub_contains hq2 huLast
  have hq2d : Exact.Interval.Contains q2DenBox
      (Geometry.Circle.circleDenominator candidateParameters.R
        candidateParameters.q2 candidateParameters.uLast) :=
    pcircleDen_contains hs.2.2 hq2 huLast
  have hq3 : PContains q3Box candidateParameters.q3 := by
    simpa [q3Box,DiskCovering.N11.Root.Parameters.q3] using potherCircle_contains hs.2.2
      (q2DenPositive checks) hq2d hq2 huLast
  exact ⟨huMinus,huPlus,hq0,hc3,hq1,hh,hd,huLast,hc5,hq2,hc7,hq3⟩

private theorem source_extra_boxes (checks : Checks) :
    Exact.Interval.Contains aBox candidateParameters.a ∧
    Exact.Interval.Contains cBox candidateParameters.c ∧
    Exact.Interval.Contains leftBox candidateParameters.left ∧
    Exact.Interval.Contains gBox candidateParameters.g ∧
    Exact.Interval.Contains vBox candidateParameters.v ∧
    PContains c0Box candidateParameters.c0 ∧
    PContains c1Box candidateParameters.c1 ∧
    PContains c2Box candidateParameters.c2 ∧
    PContains c9Box candidateParameters.c9 ∧
    PContains p0Box candidateParameters.p0 ∧
    PContains p2Box candidateParameters.p2 ∧
    PContains p4Box candidateParameters.p4 ∧
    PContains p6Box candidateParameters.p6 ∧
    PContains p8Box candidateParameters.p8 := by
  have hs := (source_shape_enclosures checks)
  rcases (source_chart_boxes checks) with
    ⟨huMinus,huPlus,hq0,hc3,hq1,hh,hd,huLast,hc5,hq2,hc7,hq3⟩
  have htwo : Exact.Interval.Contains twoB (2 : ℝ) := by
    simpa [twoB] using bconst_contains 2
  have ha : Exact.Interval.Contains aBox candidateParameters.a := by
    simpa [aBox,DiskCovering.N11.Root.Parameters.a] using
      bsub_contains hs.2.1 (bmul_contains htwo hs.1)
  have hcc : Exact.Interval.Contains cBox candidateParameters.c := by
    simpa [cBox,DiskCovering.N11.Root.Parameters.c] using
      bsub_contains ha (bmul_contains htwo hh)
  have hl : Exact.Interval.Contains leftBox candidateParameters.left := by
    simpa [leftBox,DiskCovering.N11.Root.Parameters.left,oneB] using
      bsub_contains hcc (bconst_contains 1)
  have hinvtwo : Exact.Interval.Contains (binv twoB) ((2 : ℝ)⁻¹) :=
    binv_contains (by norm_num [twoB,bconst]) htwo
  have hg : Exact.Interval.Contains gBox candidateParameters.g := by
    simpa [gBox,DiskCovering.N11.Root.Parameters.g,div_eq_mul_inv] using
      bmul_contains (bsub_contains hl hs.2.2) hinvtwo
  have hv : Exact.Interval.Contains vBox candidateParameters.v := by
    have hsum : Exact.Interval.Contains (badd q3Box.x shapeR)
        (candidateParameters.q3.1+candidateParameters.R) :=
      badd_contains hq3.1 hs.2.2
    have hyInv : Exact.Interval.Contains (binv q3Box.y)
        (candidateParameters.q3.2)⁻¹ :=
      binv_contains (q3HeightPositive checks) hq3.2
    have hmul := bmul_contains (bmul_contains hg hsum) hyInv
    simpa [vBox,DiskCovering.N11.Root.Parameters.v,div_eq_mul_inv] using bneg_contains hmul
  have hc0 : PContains c0Box candidateParameters.c0 := by
    change Exact.Interval.Contains aBox candidateParameters.a ∧
      Exact.Interval.Contains (bconst 0) (0 : ℝ)
    exact ⟨ha,bconst_zero_contains⟩
  have hc1 : PContains c1Box candidateParameters.c1 := by
    change Exact.Interval.Contains shapeB candidateParameters.b ∧
      Exact.Interval.Contains (bconst 0) (0 : ℝ)
    exact ⟨hs.2.1,bconst_zero_contains⟩
  have hc2 : PContains c2Box candidateParameters.c2 := by
    change Exact.Interval.Contains cBox candidateParameters.c ∧
      Exact.Interval.Contains (bconst 0) (0 : ℝ)
    exact ⟨hcc,bconst_zero_contains⟩
  have hc9 : PContains c9Box candidateParameters.c9 := by
    exact ⟨hg,hv⟩
  have hp0 : PContains p0Box candidateParameters.p0 := by
    exact ⟨badd_contains ha hs.1,(source_y_enclosure checks)⟩
  have hp2 : PContains p2Box candidateParameters.p2 := by
    exact ⟨bsub_contains ha hh,hd⟩
  have hp4 : PContains p4Box candidateParameters.p4 := by
    exact ⟨badd_contains ha ((source_e_enclosure checks)),(source_f_enclosure checks)⟩
  have hp6 : PContains p6Box candidateParameters.p6 := by
    exact ⟨badd_contains hcc ((source_e_enclosure checks)),(source_f_enclosure checks)⟩
  have hp8 : PContains p8Box candidateParameters.p8 := by
    change Exact.Interval.Contains leftBox candidateParameters.left ∧
      Exact.Interval.Contains (bconst 0) (0 : ℝ)
    exact ⟨hl,bconst_zero_contains⟩
  exact ⟨ha,hcc,hl,hg,hv,hc0,hc1,hc2,hc9,hp0,hp2,hp4,hp6,hp8⟩

private theorem sourceNodeBoxes_sound (checks : Checks) (v : Node) :
    PContains (sourceNodeBoxes v) (candidateParameters.nodes v) := by
  rcases (source_chart_boxes checks) with
    ⟨huMinus,huPlus,hq0,hc3,hq1,hh,hd,huLast,hc5,hq2,hc7,hq3⟩
  rcases (source_extra_boxes checks) with
    ⟨ha,hc,hleft,hg,hv,hc0,hc1,hc2,hc9,hp0,hp2,hp4,hp6,hp8⟩
  have hs := (source_shape_enclosures checks)
  have h4 : PContains ⟨bneg shapeR,bconst 0⟩
      (-candidateParameters.R,0) :=
    by simpa [PContains] using
      (show Exact.Interval.Contains (bneg shapeR) (-candidateParameters.R) ∧
          Exact.Interval.Contains (bconst 0) (0 : ℝ) from
        ⟨bneg_contains hs.2.2,bconst_zero_contains⟩)
  have hzero : Exact.Interval.Contains (bconst 0) (0 : ℝ) :=
    bconst_zero_contains
  have hq0m := pmirror_contains hq0
  have hq1m := pmirror_contains hq1
  have hq2m := pmirror_contains hq2
  have hq3m := pmirror_contains hq3
  have hc3m := pmirror_contains hc3
  have hc5m := pmirror_contains hc5
  have hc7m := pmirror_contains hc7
  have hc9m := pmirror_contains hc9
  have hp0m := pmirror_contains hp0
  have hp2m := pmirror_contains hp2
  have hp4m := pmirror_contains hp4
  have hp6m := pmirror_contains hp6
  fin_cases v <;>
    simp_all [sourceNodeBoxes,DiskCovering.N11.Root.Parameters.nodes,Geometry.Circle.mirror]

private theorem actualNodeIntervals (checks : Checks) (v : Node) :
    PContains (normalizedTableNode v) (DiskCovering.N11.Root.RootJet11.scalarSourceNodes v) := by
  have hs := (source_shape_enclosures checks)
  have hp := (sourceNodeBoxes_sound checks) v
  have hinv := binv_contains (by
      have : 0 < shapeR.lo := checks.shapeRPositive
      exact this) hs.2.2
  have hnorm : PContains (normalizedNodeBoxes v)
      (DiskCovering.N11.Root.RootJet11.scalarSourceNodes v) := by
    by_cases hv : v = 4
    · subst v
      have h4 : DiskCovering.N11.Root.RootJet11.scalarSourceNodes 4 = (-1,0) := by
        rw [DiskCovering.N11.Root.RootJet11.scalarSourceNodes]
        have hnode : candidateParameters.nodes (4 : Node) =
            (-candidateParameters.R,0) := by
          simp [DiskCovering.N11.Root.Parameters.nodes]
        rw [hnode,Geometry.Basic.vsmul]
        apply Prod.ext
        · field_simp [ne_of_gt candidate_outer_radius_positive]
        · simp
      have hpneg : PContains (pconst (-1 : ℚ) 0) (-1,0) :=
        ⟨bconst_neg_one_contains,bconst_zero_contains⟩
      simpa [PContains,pconst,normalizedNodeBoxes,h4] using hpneg
    · have h := pscale_contains hinv hp
      simpa [normalizedNodeBoxes,hv,DiskCovering.N11.Root.RootJet11.scalarSourceNodes,
        one_div] using h
  exact ⟨Exact.Interval.subset (normalizedTableCheck_true checks v).1 hnorm.1,
    Exact.Interval.subset (normalizedTableCheck_true checks v).2 hnorm.2⟩

theorem bsum_contains {ι : Type*} [Fintype ι]
    (f : ι → B) (x : ι → ℝ)
    (h : ∀ i, Exact.Interval.Contains (f i) (x i)) :
    Exact.Interval.Contains (bsum f) (∑ i, x i) := by
  dsimp [Exact.Interval.Contains,bsum]
  constructor
  · simpa only [Rat.cast_sum] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).1))
  · simpa only [Rat.cast_sum] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (h i).2))

theorem psum_contains {ι : Type*} [Fintype ι]
    (f : ι → PBox) (x : ι → DiskCovering.Point)
    (h : ∀ i, PContains (f i) (x i)) :
    PContains (psum f) (∑ i, x i) := by
  constructor
  · simpa [psum,Prod.fst_sum] using
      (bsum_contains (fun i => (f i).x) (fun i => (x i).1)
        (fun i => (h i).1))
  · simpa [psum,Prod.snd_sum] using
      (bsum_contains (fun i => (f i).y) (fun i => (x i).2)
        (fun i => (h i).2))

private theorem zeroP_contains : PContains zeroP (0,0) := by
  simpa [PContains,zeroP,zeroB] using
    (show Exact.Interval.Contains (bconst 0) (0 : ℝ) ∧
        Exact.Interval.Contains (bconst 0) (0 : ℝ) from
      ⟨bconst_zero_contains,bconst_zero_contains⟩)

private theorem edgeBasisForceBox_sound (checks : Checks) (k : Fin 23) (e : Edge) :
    PContains (edgeBasisForceBox k e)
      (Energy.Graph.weightedForce Lower.Candidate.edges
        (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e) := by
  by_cases hok : DiskCovering.N11.Root.RootStress23.edgeOrbit e = k
  · simp [edgeBasisForceBox,hok,Energy.Graph.weightedForce,
      DiskCovering.N11.Root.RootStress23.basisWeights,Geometry.Basic.vsmul]
    exact psub_contains (actualNodeIntervals checks (Lower.Candidate.edges e).1)
      (actualNodeIntervals checks (Lower.Candidate.edges e).2)
  · simpa [edgeBasisForceBox,hok,Energy.Graph.weightedForce,
      DiskCovering.N11.Root.RootStress23.basisWeights,Geometry.Basic.vsmul,zeroP] using zeroP_contains

private theorem forceBox_sound (checks : Checks) (k : Fin 23) (v : Node) :
    PContains (forceBox k v)
      (DiskCovering.N11.Root.RootAdapter11.force (DiskCovering.N11.Root.RootStress23.basisWeights k)
        DiskCovering.N11.Root.RootJet11.scalarSourceNodes v) := by
  have hsource : PContains
      (psum (fun e : Edge =>
        if (Lower.Candidate.edges e).1 = v then edgeBasisForceBox k e else zeroP))
      (∑ e : Edge, if (Lower.Candidate.edges e).1 = v then
        Energy.Graph.weightedForce Lower.Candidate.edges
          (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e else (0,0)) := by
    apply psum_contains
    intro e
    by_cases he : (Lower.Candidate.edges e).1 = v
    · simpa [he] using (edgeBasisForceBox_sound checks) k e
    · simpa [he,zeroP] using zeroP_contains
  have htarget : PContains
      (psum (fun e : Edge =>
        if (Lower.Candidate.edges e).2 = v then edgeBasisForceBox k e else zeroP))
      (∑ e : Edge, if (Lower.Candidate.edges e).2 = v then
        Energy.Graph.weightedForce Lower.Candidate.edges
          (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e else (0,0)) := by
    apply psum_contains
    intro e
    by_cases he : (Lower.Candidate.edges e).2 = v
    · simpa [he] using (edgeBasisForceBox_sound checks) k e
    · simpa [he,zeroP] using zeroP_contains
  have hsourceFst :
      (∑ e : Edge, if (Lower.Candidate.edges e).1 = v then
        Energy.Graph.weightedForce Lower.Candidate.edges
          (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e else (0,0)).1 =
        ∑ e : Edge, if (Lower.Candidate.edges e).1 = v then
          (Energy.Graph.weightedForce Lower.Candidate.edges
            (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e).1 else 0 :=
    sum_if_point_fst _ _
  have hsourceSnd :
      (∑ e : Edge, if (Lower.Candidate.edges e).1 = v then
        Energy.Graph.weightedForce Lower.Candidate.edges
          (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e else (0,0)).2 =
        ∑ e : Edge, if (Lower.Candidate.edges e).1 = v then
          (Energy.Graph.weightedForce Lower.Candidate.edges
            (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e).2 else 0 :=
    sum_if_point_snd _ _
  have htargetFst :
      (∑ e : Edge, if (Lower.Candidate.edges e).2 = v then
        Energy.Graph.weightedForce Lower.Candidate.edges
          (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e else (0,0)).1 =
        ∑ e : Edge, if (Lower.Candidate.edges e).2 = v then
          (Energy.Graph.weightedForce Lower.Candidate.edges
            (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e).1 else 0 :=
    sum_if_point_fst _ _
  have htargetSnd :
      (∑ e : Edge, if (Lower.Candidate.edges e).2 = v then
        Energy.Graph.weightedForce Lower.Candidate.edges
          (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e else (0,0)).2 =
        ∑ e : Edge, if (Lower.Candidate.edges e).2 = v then
          (Energy.Graph.weightedForce Lower.Candidate.edges
            (DiskCovering.N11.Root.RootStress23.basisWeights k) DiskCovering.N11.Root.RootJet11.scalarSourceNodes e).2 else 0 :=
    sum_if_point_snd _ _
  have h := psub_contains hsource htarget
  have hx := h.1
  have hy := h.2
  simp only [Geometry.Basic.vsub] at hx hy
  rw [hsourceFst,htargetFst] at hx
  rw [hsourceSnd,htargetSnd] at hy
  constructor
  · simpa [forceBox,DiskCovering.N11.Root.RootAdapter11.force,Energy.Graph.divergence,
      Energy.Graph.scalarDivergence] using hx
  · simpa [forceBox,DiskCovering.N11.Root.RootAdapter11.force,Energy.Graph.divergence,
      Energy.Graph.scalarDivergence] using hy

private theorem forceRowBox_contains (checks : Checks) (row : Fin 22) (k : Fin 23) :
    Exact.Interval.Contains (forceRowBox row k)
      (DiskCovering.N11.Root.RootStress23.rowValue row
        (DiskCovering.N11.Root.RootAdapter11.force (DiskCovering.N11.Root.RootStress23.basisWeights k)
          DiskCovering.N11.Root.RootJet11.scalarSourceNodes)) := by
  have hv := (forceBox_sound checks) k (DiskCovering.N11.Root.RootStress23.rowVertex row)
  have hp := (actualNodeIntervals checks) (DiskCovering.N11.Root.RootStress23.rowVertex row)
  by_cases h0 : DiskCovering.N11.Root.RootStress23.rowComponent row = 0
  · simp [forceRowBox,DiskCovering.N11.Root.RootStress23.rowValue,h0]
    exact hv.1
  by_cases h1 : DiskCovering.N11.Root.RootStress23.rowComponent row = 1
  · simp [forceRowBox,DiskCovering.N11.Root.RootStress23.rowValue,h1]
    exact hv.2
  · have ht := pdot_contains hv (pturn_contains hp)
    simpa [forceRowBox,DiskCovering.N11.Root.RootStress23.rowValue,h0,h1,
      DiskCovering.N11.Root.RootBalance11.quarterTurn] using ht


private theorem orbitMultiplicity_matrix_row (k : Fin 23) :
    DiskCovering.N11.Root.RootStress23.matrix 22 k = (orbitMultiplicity k : ℝ) := by
  simp [DiskCovering.N11.Root.RootStress23.matrix,DiskCovering.N11.Root.RootStress23.basisWeights,orbitMultiplicity]

private theorem actualMatrixEntry_contains (checks : Checks) (i k : Fin 23) :
    Exact.Interval.Contains (matrixEntryBox i k)
      (DiskCovering.N11.Root.RootStress23.matrix i k) := by
  by_cases hi : i.val < 22
  · simp [matrixEntryBox,hi,DiskCovering.N11.Root.RootStress23.matrix]
    exact (forceRowBox_contains checks) ⟨i.val,hi⟩ k
  · have hi22 : i = 22 := Fin.ext (by omega)
    subst i
    have hrow := orbitMultiplicity_matrix_row k
    have hbox : matrixEntryBox (22 : Fin 23) k = bconst (orbitMultiplicity k : ℚ) := rfl
    rw [hbox,hrow]
    exact bconst_nat_contains (orbitMultiplicity k)

theorem actualMatrixEntry_close (checks : Checks) (i k : Fin 23) :
    |DiskCovering.N11.Root.RootStress23.matrix i k - (matrixCenterQ i k : ℝ)| ≤
      (DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit : ℝ) := by
  have hbox := (actualMatrixEntry_contains checks) i k
  have hcheck := (matrixPerturbationCheck_true checks) i k
  have hlo : (matrixCenterQ i k : ℝ) -
      (DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit : ℝ) ≤
        (matrixEntryBox i k).lo := by exact_mod_cast hcheck.1
  have hhi : (matrixEntryBox i k).hi ≤
      (matrixCenterQ i k : ℝ) +
        (DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit : ℝ) := by exact_mod_cast hcheck.2
  apply abs_le.mpr
  constructor <;> dsimp [Exact.Interval.Contains] at hbox <;> linarith

def preconditionerR (i k : Fin 23) : ℝ := (preconditionerQ i k : ℝ)
def proposalR (k : Fin 23) : ℝ := (proposalQ k : ℝ)
def matrixCenterR (i k : Fin 23) : ℝ := (matrixCenterQ i k : ℝ)
def rhsR (i : Fin 23) : ℝ := (rhsQ i : ℝ)

def centerResidualR (i j : Fin 23) : ℝ :=
  (if i = j then 1 else 0) -
    ∑ k : Fin 23, preconditionerR i k * matrixCenterR k j

def actualResidualR (i j : Fin 23) : ℝ :=
  (if i = j then 1 else 0) -
    ∑ k : Fin 23, preconditionerR i k * DiskCovering.N11.Root.RootStress23.matrix k j

def centerResidualRowNormR (i : Fin 23) : ℝ :=
  ∑ j : Fin 23, |centerResidualR i j|

def preconditionerRowNormR (i : Fin 23) : ℝ :=
  ∑ k : Fin 23, |preconditionerR i k|

def stressL1 (x : Fin 23 → ℝ) : ℝ := ∑ i : Fin 23, |x i|

private theorem sum_abs_mul_bound (a x : Fin 23 → ℝ) {A X : ℝ}
    (ha : (∑ i : Fin 23, |a i|) ≤ A)
    (hx : ∀ i, |x i| ≤ X) (hX : 0 ≤ X) :
    |∑ i : Fin 23, a i * x i| ≤ A * X := by
  calc
    |∑ i : Fin 23, a i*x i| ≤ ∑ i : Fin 23, |a i*x i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 23, |a i| * |x i| := by simp [abs_mul]
    _ ≤ ∑ i : Fin 23, |a i| * X :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
    _ = (∑ i : Fin 23, |a i|) * X := by rw [Finset.sum_mul]
    _ ≤ A * X := mul_le_mul_of_nonneg_right ha hX

private theorem stressL1_coord (x : Fin 23 → ℝ) (i : Fin 23) :
    |x i| ≤ stressL1 x := by
  simpa [stressL1] using
    (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))

private theorem centerResidual_cast (i j : Fin 23) :
    centerResidualR i j = (inverseResidualEntryQ i j : ℝ) := by
  by_cases h : i = j <;>
    simp [centerResidualR,inverseResidualEntryQ,preconditionerR,matrixCenterR,
      preconditionerQ,matrixCenterQ,h]

private theorem centerResidualRowNorm_cast (i : Fin 23) :
    centerResidualRowNormR i = (inverseResidualRowNormQ i : ℝ) := by
  simp [centerResidualRowNormR,inverseResidualRowNormQ,centerResidual_cast]

private theorem preconditionerRowNorm_cast (i : Fin 23) :
    preconditionerRowNormR i = (preconditionerRowNormQ i : ℝ) := by
  simp [preconditionerRowNormR,preconditionerRowNormQ,preconditionerR,
    preconditionerQ]

private theorem centerResidualRowNorm_bound (checks : Checks) (i : Fin 23) :
    centerResidualRowNormR i < 1/10^57 := by
  have h := (stressRationalChecks_true checks).2.1 i
  have h' : (inverseResidualRowNormQ i : ℝ) <
      (DiskCovering.N11.Root.RootStress23Data11.inverseResidualLimit : ℝ) := by exact_mod_cast h
  have heq : (DiskCovering.N11.Root.RootStress23Data11.inverseResidualLimit : ℝ) = 1/10^57 := by
    norm_num [DiskCovering.N11.Root.RootStress23Data11.inverseResidualLimit]
  rw [centerResidualRowNorm_cast]
  rw [heq] at h'
  exact h'

private theorem preconditionerRowNorm_bound (checks : Checks) (i : Fin 23) :
    preconditionerRowNormR i < 49 := by
  have h := (stressRationalChecks_true checks).1 i
  have h' : (preconditionerRowNormQ i : ℝ) <
      (DiskCovering.N11.Root.RootStress23Data11.preconditionerNormLimit : ℝ) := by exact_mod_cast h
  simpa [DiskCovering.N11.Root.RootStress23Data11.preconditionerNormLimit] using
    (preconditionerRowNorm_cast i).symm ▸ h'

private theorem rhsR_binding (i : Fin 23) : rhsR i = DiskCovering.N11.Root.RootStress23.rhs i := by
  fin_cases i <;>
    simp [rhsR,rhsQ,DiskCovering.N11.Root.RootStress23.rhs,DiskCovering.N11.Root.RootStress23Data11.rhs]

private theorem responseWeightQ_binding (e : Edge) :
    Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e =
      (responseWeightQ e : ℝ) := by
  simp [Lower.Candidate.CandidateResponse11.weights,Lower.Candidate.CandidateResponse11.q,
    Lower.Candidate.CandidateResponse11.actual,responseWeightQ,
    Lower.Candidate.CandidateWitness11.weights,Lower.Candidate.CandidateWitness11.scale]

def centerProposalResidualR (i : Fin 23) : ℝ :=
  |(∑ k : Fin 23, matrixCenterR i k * proposalR k) - rhsR i|

private theorem centerProposalResidual_cast (i : Fin 23) :
    centerProposalResidualR i = (proposalResidualQ i : ℝ) := by
  simp [centerProposalResidualR,proposalResidualQ,matrixCenterR,proposalR,rhsR,
    matrixCenterQ,proposalQ,rhsQ]

private theorem centerProposalResidual_bound (checks : Checks) (i : Fin 23) :
    centerProposalResidualR i < 1/10^55 := by
  have h := (stressRationalChecks_true checks).2.2.1 i
  have h' : (proposalResidualQ i : ℝ) <
      (DiskCovering.N11.Root.RootStress23Data11.proposalResidualLimit : ℝ) := by exact_mod_cast h
  have heq : (DiskCovering.N11.Root.RootStress23Data11.proposalResidualLimit : ℝ) = 1/10^55 := by
    norm_num [DiskCovering.N11.Root.RootStress23Data11.proposalResidualLimit]
  rw [centerProposalResidual_cast]
  rw [heq] at h'
  exact h'

def proposalMagnitudeCheck : Prop := ∀ k : Fin 23, |proposalQ k| < 1

instance : Decidable proposalMagnitudeCheck := by
  unfold proposalMagnitudeCheck
  infer_instance

theorem proposalMagnitudeCheck_true (checks : Checks) : proposalMagnitudeCheck := checks.proposalMagnitudeCheck_true

private theorem proposalR_abs_lt_one (checks : Checks) (k : Fin 23) : |proposalR k| < 1 := by
  have h := (proposalMagnitudeCheck_true checks) k
  have hR : |(proposalQ k : ℝ)| < (1 : ℝ) := by exact_mod_cast h
  simpa [proposalR] using hR

def matrixPerturbationReal : ℝ := DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit

private theorem matrixPerturbationReal_eq : matrixPerturbationReal = 1/10^55 := by
  norm_num [matrixPerturbationReal,DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit]

private theorem actualMatrixClose (checks : Checks) (i k : Fin 23) :
    |DiskCovering.N11.Root.RootStress23.matrix i k - matrixCenterR i k| ≤ matrixPerturbationReal := by
  have h := (actualMatrixEntry_close checks) i k
  simpa [matrixCenterR,matrixPerturbationReal] using h

def preconditionerMatrix : Matrix (Fin 23) (Fin 23) ℝ := fun i j =>
  preconditionerR i j

def residualMatrix : Matrix (Fin 23) (Fin 23) ℝ :=
  1 - preconditionerMatrix * DiskCovering.N11.Root.RootStress23.matrix

private theorem residualMatrix_entry (i j : Fin 23) :
    residualMatrix i j = actualResidualR i j := by
  simp [residualMatrix,preconditionerMatrix,actualResidualR,
    preconditionerR,Matrix.mul_apply,Matrix.one_apply]

private theorem residualEntry_close (checks : Checks) (i j : Fin 23) :
    |actualResidualR i j| < 1/10^53 := by
  have hEq : actualResidualR i j = centerResidualR i j +
      ∑ k : Fin 23, preconditionerR i k *
        (matrixCenterR k j - DiskCovering.N11.Root.RootStress23.matrix k j) := by
    unfold actualResidualR centerResidualR
    have hsum :
        (∑ k : Fin 23, preconditionerR i k * DiskCovering.N11.Root.RootStress23.matrix k j) =
          (∑ k : Fin 23, preconditionerR i k * matrixCenterR k j) -
            ∑ k : Fin 23, preconditionerR i k *
              (matrixCenterR k j-DiskCovering.N11.Root.RootStress23.matrix k j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum]
    ring
  have hcenter : |centerResidualR i j| ≤ centerResidualRowNormR i := by
    simpa [centerResidualRowNormR] using
      (Finset.single_le_sum (fun k _ => abs_nonneg (centerResidualR i k))
        (Finset.mem_univ j))
  have hdiff : ∀ k : Fin 23,
      |matrixCenterR k j - DiskCovering.N11.Root.RootStress23.matrix k j| ≤ matrixPerturbationReal := by
    intro k
    rw [abs_sub_comm]
    exact (actualMatrixClose checks) k j
  have hmix : |∑ k : Fin 23, preconditionerR i k *
      (matrixCenterR k j-DiskCovering.N11.Root.RootStress23.matrix k j)| ≤
        49 * matrixPerturbationReal := by
    apply sum_abs_mul_bound (fun k => preconditionerR i k)
      (fun k => matrixCenterR k j-DiskCovering.N11.Root.RootStress23.matrix k j)
      (A := 49) (X := matrixPerturbationReal)
    · exact (preconditionerRowNorm_bound checks i).le
    · intro k
      exact hdiff k
    · have hp : 0 < matrixPerturbationReal := by
        norm_num [matrixPerturbationReal,DiskCovering.N11.Root.RootStress23Data11.matrixPerturbationLimit]
      exact hp.le
  rw [hEq]
  calc
    |centerResidualR i j +
        ∑ k : Fin 23, preconditionerR i k *
          (matrixCenterR k j-DiskCovering.N11.Root.RootStress23.matrix k j)| ≤
      |centerResidualR i j| +
        |∑ k : Fin 23, preconditionerR i k *
          (matrixCenterR k j-DiskCovering.N11.Root.RootStress23.matrix k j)| := abs_add_le _ _
    _ ≤ centerResidualRowNormR i + 49*matrixPerturbationReal :=
      add_le_add hcenter hmix
    _ < 1/10^53 := by
      rw [matrixPerturbationReal_eq]
      have h := (centerResidualRowNorm_bound checks) i
      norm_num at h ⊢
      linarith

def residualRowNormR (i : Fin 23) : ℝ :=
  ∑ j : Fin 23, |actualResidualR i j|

private theorem residualRowNorm_bound (checks : Checks) (i : Fin 23) :
    residualRowNormR i < 1/10^50 := by
  calc
    residualRowNormR i ≤ ∑ j : Fin 23, (1/10^53 : ℝ) :=
      Finset.sum_le_sum (fun j _ => (residualEntry_close checks i j).le)
    _ = (23 : ℝ)/10^53 := by simp; ring
    _ < 1/10^50 := by norm_num

private theorem actualProposalResidualR (checks : Checks) (i : Fin 23) :
    |(∑ k : Fin 23, DiskCovering.N11.Root.RootStress23.matrix i k * proposalR k) -
        DiskCovering.N11.Root.RootStress23.rhs i| < 1/10^53 := by
  have hcenter : centerProposalResidualR i < 1/10^55 :=
    (centerProposalResidual_bound checks) i
  have hpertRow :
      (∑ k : Fin 23, |DiskCovering.N11.Root.RootStress23.matrix i k - matrixCenterR i k|) ≤
        (23 : ℝ)*matrixPerturbationReal := by
    calc
      _ ≤ ∑ k : Fin 23, matrixPerturbationReal :=
        Finset.sum_le_sum (fun k _ => (actualMatrixClose checks) i k)
      _ = (23 : ℝ)*matrixPerturbationReal := by simp
  have hpert :
      |∑ k : Fin 23,
        (DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k)*proposalR k| ≤
          (23 : ℝ)*matrixPerturbationReal := by
    have h := sum_abs_mul_bound
      (fun k => DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k) proposalR
      (A := (23 : ℝ)*matrixPerturbationReal) (X := 1)
      hpertRow (fun k => (proposalR_abs_lt_one checks k).le) (by norm_num)
    simpa using h
  have hdecomp :
      (∑ k : Fin 23, DiskCovering.N11.Root.RootStress23.matrix i k * proposalR k) -
        DiskCovering.N11.Root.RootStress23.rhs i =
      ((∑ k : Fin 23, matrixCenterR i k * proposalR k)-rhsR i) +
        ∑ k : Fin 23,
          (DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k)*proposalR k := by
    rw [← rhsR_binding i]
    calc
      (∑ k : Fin 23, DiskCovering.N11.Root.RootStress23.matrix i k * proposalR k) - rhsR i =
          (∑ k : Fin 23,
            (matrixCenterR i k*proposalR k +
              (DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k)*proposalR k))-
              rhsR i := by
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = ((∑ k : Fin 23, matrixCenterR i k*proposalR k)-rhsR i) +
          ∑ k : Fin 23,
            (DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k)*proposalR k := by
            rw [Finset.sum_add_distrib]
            ring
  have hcenterAbs :
      |(∑ k : Fin 23, matrixCenterR i k*proposalR k)-rhsR i| < 1/10^55 := by
    simpa [centerProposalResidualR] using hcenter
  rw [hdecomp]
  calc
    |((∑ k : Fin 23, matrixCenterR i k*proposalR k)-rhsR i) +
       ∑ k : Fin 23,
         (DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k)*proposalR k| ≤
      |(∑ k : Fin 23, matrixCenterR i k*proposalR k)-rhsR i| +
         |∑ k : Fin 23,
         (DiskCovering.N11.Root.RootStress23.matrix i k-matrixCenterR i k)*proposalR k| := abs_add_le _ _
    _ < 1/10^53 := by
      rw [matrixPerturbationReal_eq] at hpert
      norm_num at hcenterAbs hpert ⊢
      linarith

private theorem forcingVector_bound (checks : Checks) (i : Fin 23) :
    |∑ k : Fin 23, preconditionerR i k *
      (DiskCovering.N11.Root.RootStress23.rhs k - ∑ j : Fin 23,
        DiskCovering.N11.Root.RootStress23.matrix k j * proposalR j)| < 1/10^50 := by
  have hrhs : ∀ k : Fin 23,
      |DiskCovering.N11.Root.RootStress23.rhs k - ∑ j : Fin 23,
        DiskCovering.N11.Root.RootStress23.matrix k j * proposalR j| < 1/10^53 := by
    intro k
    have h := (actualProposalResidualR checks) k
    simpa [abs_sub_comm] using h
  have hbound : |∑ k : Fin 23, preconditionerR i k *
      (DiskCovering.N11.Root.RootStress23.rhs k - ∑ j : Fin 23,
        DiskCovering.N11.Root.RootStress23.matrix k j * proposalR j)| ≤
        49*(1/10^53 : ℝ) := by
    apply sum_abs_mul_bound (fun k => preconditionerR i k)
      (fun k => DiskCovering.N11.Root.RootStress23.rhs k - ∑ j : Fin 23,
        DiskCovering.N11.Root.RootStress23.matrix k j * proposalR j)
    · exact (preconditionerRowNorm_bound checks i).le
    · intro k
      exact (hrhs k).le
    · norm_num
  calc
    _ ≤ 49*(1/10^53 : ℝ) := hbound
    _ < 1/10^50 := by norm_num

private theorem residual_matrix_mulVec_bound (checks : Checks) (x : Fin 23 → ℝ) (i : Fin 23) :
    |residualMatrix.mulVec x i| ≤ (1/10^50 : ℝ)*stressL1 x := by
  have hrow : (∑ j : Fin 23, |residualMatrix i j|) ≤ (1/10^50 : ℝ) := by
    simpa [residualRowNormR,residualMatrix_entry] using (residualRowNorm_bound checks i).le
  change |∑ j : Fin 23, residualMatrix i j*x j| ≤ _
  exact sum_abs_mul_bound (fun j => residualMatrix i j) x hrow
    (fun j => stressL1_coord x j) (Finset.sum_nonneg fun j _ => abs_nonneg _)

private theorem matrix_mulVec_null (checks : Checks) (x : Fin 23 → ℝ)
    (hx : DiskCovering.N11.Root.RootStress23.matrix.mulVec x = 0) : x = 0 := by
  have hYA : (preconditionerMatrix * DiskCovering.N11.Root.RootStress23.matrix).mulVec x = 0 := by
    calc
      (preconditionerMatrix * DiskCovering.N11.Root.RootStress23.matrix).mulVec x =
          preconditionerMatrix.mulVec (DiskCovering.N11.Root.RootStress23.matrix.mulVec x) :=
        (Matrix.mulVec_mulVec x preconditionerMatrix DiskCovering.N11.Root.RootStress23.matrix).symm
      _ = preconditionerMatrix.mulVec 0 := congrArg preconditionerMatrix.mulVec hx
      _ = 0 := by simp
  have hE : residualMatrix.mulVec x = x := by
    simp [residualMatrix,Matrix.sub_mulVec,Matrix.one_mulVec,hYA]
  have hcoords : ∀ i : Fin 23,
      |x i| ≤ (1/10^50 : ℝ)*stressL1 x := by
    intro i
    have hi := congrFun hE i
    rw [← hi]
    exact (residual_matrix_mulVec_bound checks) x i
  have hsum : stressL1 x ≤ (23 : ℝ)*(1/10^50)*stressL1 x := by
    unfold stressL1
    calc
      (∑ i : Fin 23, |x i|) ≤
          ∑ i : Fin 23, ((1/10^50 : ℝ)*stressL1 x) :=
        Finset.sum_le_sum (fun i _ => hcoords i)
      _ = (23 : ℝ)*(1/10^50)*stressL1 x := by simp; ring
  have hnonneg : 0 ≤ stressL1 x := by
    unfold stressL1
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hlzero : stressL1 x = 0 := by
    have hcoeff : (23 : ℝ)*(1/10^50) < 1 := by norm_num
    nlinarith
  funext i
  have hi := stressL1_coord x i
  have habs : |x i| = 0 := by
    have hle : |x i| ≤ 0 := by simpa [hlzero] using hi
    exact le_antisymm hle (abs_nonneg _)
  exact abs_eq_zero.mp habs

private theorem matrix_mulVec_injective (checks : Checks) :
    Function.Injective DiskCovering.N11.Root.RootStress23.matrix.mulVec := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply (matrix_mulVec_null checks) (x-y)
  rw [Matrix.mulVec_sub,hxy]
  simp

private theorem exactStressSolution (checks : Checks) :
    ∃ u : Fin 23 → ℝ,
      ∀ i : Fin 23, ∑ k : Fin 23, DiskCovering.N11.Root.RootStress23.matrix i k*u k =
        DiskCovering.N11.Root.RootStress23.rhs i := by
  have hinj : Function.Injective DiskCovering.N11.Root.RootStress23.matrix.mulVecLin := by
    intro x y hxy
    apply (matrix_mulVec_injective checks)
    simpa [Matrix.mulVecLin_apply] using hxy
  have hsurj : Function.Surjective DiskCovering.N11.Root.RootStress23.matrix.mulVecLin :=
    LinearMap.surjective_of_injective hinj
  obtain ⟨u,hu⟩ := hsurj DiskCovering.N11.Root.RootStress23.rhs
  refine ⟨u,?_⟩
  intro i
  have hi := congrFun hu i
  simpa [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using hi

private def proposalResidualVector : Fin 23 → ℝ := fun i =>
  DiskCovering.N11.Root.RootStress23.rhs i - ∑ k : Fin 23, DiskCovering.N11.Root.RootStress23.matrix i k*proposalR k

private theorem exactSolutionDelta (checks : Checks) (u : Fin 23 → ℝ)
    (hsolve : ∀ i : Fin 23,
      ∑ k : Fin 23, DiskCovering.N11.Root.RootStress23.matrix i k*u k = DiskCovering.N11.Root.RootStress23.rhs i) :
    ∀ i : Fin 23,
      |u i-proposalR i| < 1/10^45 := by
  let delta : Fin 23 → ℝ := fun k => u k-proposalR k
  have hsolveVec : DiskCovering.N11.Root.RootStress23.matrix.mulVec u = DiskCovering.N11.Root.RootStress23.rhs := by
    funext i
    simpa [Matrix.mulVec,dotProduct] using hsolve i
  have hAΔ : DiskCovering.N11.Root.RootStress23.matrix.mulVec delta = proposalResidualVector := by
    funext i
    change DiskCovering.N11.Root.RootStress23.matrix.mulVec (u-proposalR) i = _
    rw [Matrix.mulVec_sub]
    rw [show DiskCovering.N11.Root.RootStress23.matrix.mulVec u = DiskCovering.N11.Root.RootStress23.rhs from hsolveVec]
    simp [proposalResidualVector,Matrix.mulVec,dotProduct]
  have hYA : (preconditionerMatrix*DiskCovering.N11.Root.RootStress23.matrix).mulVec delta =
      preconditionerMatrix.mulVec proposalResidualVector := by
    calc
      (preconditionerMatrix*DiskCovering.N11.Root.RootStress23.matrix).mulVec delta =
          preconditionerMatrix.mulVec (DiskCovering.N11.Root.RootStress23.matrix.mulVec delta) :=
        (Matrix.mulVec_mulVec delta preconditionerMatrix DiskCovering.N11.Root.RootStress23.matrix).symm
      _ = preconditionerMatrix.mulVec proposalResidualVector :=
        congrArg preconditionerMatrix.mulVec hAΔ
  have hdecomp : delta = residualMatrix.mulVec delta+
      preconditionerMatrix.mulVec proposalResidualVector := by
    have hE : residualMatrix.mulVec delta =
        delta-preconditionerMatrix.mulVec proposalResidualVector := by
      simp [residualMatrix,Matrix.sub_mulVec,Matrix.one_mulVec,hYA]
    funext i
    have hi := congrFun hE i
    change residualMatrix.mulVec delta i =
      delta i-preconditionerMatrix.mulVec proposalResidualVector i at hi
    change delta i = residualMatrix.mulVec delta i+
      preconditionerMatrix.mulVec proposalResidualVector i
    linarith
  have hcoords : ∀ i : Fin 23,
      |delta i| ≤ (1/10^50 : ℝ)*stressL1 delta + 1/10^50 := by
    intro i
    have hi := congrFun hdecomp i
    change delta i = residualMatrix.mulVec delta i+
      preconditionerMatrix.mulVec proposalResidualVector i at hi
    calc
      |delta i| = |residualMatrix.mulVec delta i+
          preconditionerMatrix.mulVec proposalResidualVector i| := by rw [hi]
      _ ≤ |residualMatrix.mulVec delta i|+
          |preconditionerMatrix.mulVec proposalResidualVector i| := abs_add_le _ _
      _ ≤ (1/10^50)*stressL1 delta+1/10^50 :=
        add_le_add (residual_matrix_mulVec_bound checks delta i)
          (forcingVector_bound checks i).le
  have hsum : stressL1 delta ≤
      (23 : ℝ)*(1/10^50)*stressL1 delta+(23 : ℝ)*(1/10^50) := by
    unfold stressL1
    calc
      (∑ i : Fin 23, |delta i|) ≤
          ∑ i : Fin 23,
            ((1/10^50 : ℝ)*stressL1 delta+1/10^50) :=
        Finset.sum_le_sum (fun i _ => hcoords i)
      _ = (23 : ℝ)*(1/10^50)*stressL1 delta+(23 : ℝ)*(1/10^50) := by
        simp
        ring
  have hnonneg : 0 ≤ stressL1 delta := by
    unfold stressL1
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hlbound : stressL1 delta ≤ 46*(1/10^50 : ℝ) := by
    have hcoeff : (23 : ℝ)*(1/10^50) ≤ 1/2 := by norm_num
    nlinarith
  intro i
  have hi := stressL1_coord delta i
  have hfinal : |delta i| < 1/10^45 := by
    calc
      |delta i| ≤ stressL1 delta := hi
      _ ≤ 46*(1/10^50 : ℝ) := hlbound
      _ < 1/10^45 := by norm_num
  simpa [delta] using hfinal

theorem actualSolve_of_checks (checks : Checks) : DiskCovering.N11.Root.RootStress23.ActualSolveGoal := by
  obtain ⟨u,hsolve⟩ := (exactStressSolution checks)
  refine ⟨u,hsolve,?_,?_⟩
  · intro e
    have hd := (exactSolutionDelta checks) u hsolve (DiskCovering.N11.Root.RootStress23.edgeOrbit e)
    have hbudgetQ := checks.responseBudget e
    have hbudgetCast :
        ((|proposalQ (DiskCovering.N11.Root.RootStress23.edgeOrbit e) - responseWeightQ e| +
          (1 : ℚ)/10^45 : ℚ) : ℝ) ≤ (((1 : ℚ)/10^35 : ℚ) : ℝ) := by
      exact_mod_cast hbudgetQ
    have hbudget : |proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-
        Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e| + 1/10^45 ≤ 1/10^35 := by
      push_cast at hbudgetCast
      simpa only [proposalR,responseWeightQ_binding e] using hbudgetCast
    have hsplit : DiskCovering.N11.Root.RootStress23.weights u e-
        Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e =
      (u (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e))+
      (proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-
        Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e) := by
      simp [DiskCovering.N11.Root.RootStress23.weights]
    rw [hsplit]
    calc
      |(u (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e))+
          (proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-
            Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e)| ≤
        |u (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e)|+
          |proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-
            Lower.Candidate.CandidateResponse11.weights Lower.Candidate.CandidateResponse11.actual e| := abs_add_le _ _
      _ ≤ 1/10^35 := by
        have hdelta := hd.le
        linarith only [hdelta,hbudget]
  · intro e
    have hpQ := (stressRationalChecks_true checks).2.2.2.1 (DiskCovering.N11.Root.RootStress23.edgeOrbit e)
    have hp : (29:ℝ)/10000 < proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e) := by
      have hcast : (DiskCovering.N11.Root.RootStress23Data11.edgeWeightLowerLimit : ℝ) <
          (proposalQ (DiskCovering.N11.Root.RootStress23.edgeOrbit e) : ℝ) := by exact_mod_cast hpQ
      simpa [DiskCovering.N11.Root.RootStress23Data11.edgeWeightLowerLimit,proposalR] using hcast
    have hd := (exactSolutionDelta checks) u hsolve (DiskCovering.N11.Root.RootStress23.edgeOrbit e)
    have hlow : -1/10^45 ≤
        u (DiskCovering.N11.Root.RootStress23.edgeOrbit e)-proposalR (DiskCovering.N11.Root.RootStress23.edgeOrbit e) :=
      by simpa only [neg_div] using (abs_le.mp hd.le).1
    change 0 < u (DiskCovering.N11.Root.RootStress23.edgeOrbit e)
    linarith

end
end DiskCovering.N11.Root.RootStress23Actual11
