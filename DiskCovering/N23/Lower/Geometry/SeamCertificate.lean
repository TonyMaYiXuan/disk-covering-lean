module

public import DiskCovering.N23.Lower.Geometry.SeamSupport
public import DiskCovering.N23.Lower.Geometry.StarPriceCertificate
public import DiskCovering.Exact.Interval.IntervalPositiveInverse
public import DiskCovering.Energy.Graph.IntervalMatrixPositive

@[expose] public section

/-! Fixed rational cuts for the B13 seam objectives. The certificate records
only trigonometric enclosures and two inverse-angle endpoints. In particular
it contains no assumed stationary equation and no stored real function. -/
namespace DiskCovering.N23.Lower.Geometry.SeamCertificate
open Root (U upperRadiusQ)

open Exact.Interval Energy.Graph.IntervalMatrixPositive
open scoped BigOperators

def piBounds : Bounds := ⟨DiskCovering.N23.Lower.Geometry.StarPrice.piLower,DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper⟩
def pQ : ℚ := 4412536/10^7
def qQ : ℚ := 7230559/10^7
def lambdaQ : ℚ := 23/20

structure Trig where
  turn : ℚ
  sin : Bounds
  cos : Bounds

def Trig.check (T : Trig) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn T.turn T.sin.lo T.sin.hi &&
  Exact.Interval.RationalTrig.checkCosTurn T.turn T.cos.lo T.cos.hi

def Trig.angleBounds (T : Trig) : Bounds := scaleBounds piBounds (2*T.turn)

noncomputable def Trig.angle (T : Trig) : ℝ := 2*Real.pi*(T.turn : ℝ)

theorem pi_contains : Contains piBounds Real.pi := by
  constructor
  · change (DiskCovering.N23.Lower.Geometry.StarPrice.piLower : ℝ)≤Real.pi
    norm_num [DiskCovering.N23.Lower.Geometry.StarPrice.piLower]
    linarith [Real.pi_gt_d20]
  · change Real.pi≤(DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper : ℝ)
    norm_num [DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper]
    linarith [Real.pi_lt_d20]

theorem Trig.angle_contains (T : Trig) : Contains T.angleBounds T.angle := by
  unfold Trig.angleBounds
  convert scaleBounds_contains pi_contains (2*T.turn) using 1
  unfold Trig.angle
  push_cast
  ring

theorem Trig.sound (T : Trig) (ht : T.check=true) :
    Contains T.sin (Real.sin T.angle) ∧ Contains T.cos (Real.cos T.angle) := by
  have h := Bool.and_eq_true_iff.mp ht
  exact ⟨Exact.Interval.RationalTrig.sinTurnBounds_sound T.turn T.sin.lo T.sin.hi h.1,
    Exact.Interval.RationalTrig.cosTurnBounds_sound T.turn T.cos.lo T.cos.hi h.2⟩

structure Point where
  theta : Trig
  phaseLo : Trig
  phaseHi : Trig

def Point.smallDen (P : Point) : Bounds :=
  subBounds (pointBounds 1) (scaleBounds P.theta.cos upperRadiusQ)

def Point.bigDen (P : Point) : Bounds :=
  subBounds (pointBounds (1+upperRadiusQ^2)) (scaleBounds P.theta.cos (2*upperRadiusQ))

def Point.numerator (P : Point) : Bounds := scaleBounds P.theta.sin upperRadiusQ

def Point.lowResidual (P : Point) : Bounds :=
  subBounds (mulBounds P.phaseLo.sin P.smallDen)
    (mulBounds P.numerator P.phaseLo.cos)

def Point.highResidual (P : Point) : Bounds :=
  subBounds (mulBounds P.numerator P.phaseHi.cos)
    (mulBounds P.phaseHi.sin P.smallDen)

def Point.phaseBounds (P : Point) : Bounds :=
  ⟨P.phaseLo.angleBounds.lo,P.phaseHi.angleBounds.hi⟩

def Point.firstBounds (P : Point) : Bounds :=
  scaleBounds (mulBounds (subBounds P.theta.cos (pointBounds upperRadiusQ))
    (positiveInvBounds P.bigDen)) upperRadiusQ

def Point.check (P : Point) : Bool :=
  P.theta.check && P.phaseLo.check && P.phaseHi.check &&
  decide (0≤P.theta.turn ∧ P.theta.turn<1/4 ∧ upperRadiusQ/2≤P.theta.cos.lo ∧
    0≤P.phaseLo.turn ∧ P.phaseLo.turn≤P.phaseHi.turn ∧ P.phaseHi.turn<1/4 ∧
    0<P.phaseLo.cos.lo ∧ 0<P.phaseHi.cos.lo ∧
    0<P.smallDen.lo ∧ 0<P.bigDen.lo ∧
    P.lowResidual.hi≤0 ∧ P.highResidual.hi≤0)

noncomputable section

theorem Point.sound (P : Point) (checked : P.check=true) :
    P.theta.angle∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain ∧
    Contains P.theta.sin (Real.sin P.theta.angle) ∧
    Contains P.theta.cos (Real.cos P.theta.angle) ∧
    Contains P.phaseBounds (DiskCovering.N23.Lower.Geometry.SeamSupport.angle P.theta.angle) ∧
    Contains P.firstBounds (DiskCovering.N23.Lower.Geometry.SeamSupport.angleFirst P.theta.angle) := by
  have hc : P.theta.check=true ∧ P.phaseLo.check=true ∧ P.phaseHi.check=true ∧
      (0≤P.theta.turn ∧ P.theta.turn<1/4 ∧ upperRadiusQ/2≤P.theta.cos.lo ∧
       0≤P.phaseLo.turn ∧ P.phaseLo.turn≤P.phaseHi.turn ∧ P.phaseHi.turn<1/4 ∧
       0<P.phaseLo.cos.lo ∧ 0<P.phaseHi.cos.lo ∧
       0<P.smallDen.lo ∧ 0<P.bigDen.lo ∧
       P.lowResidual.hi≤0 ∧ P.highResidual.hi≤0) := by
    simpa only [Point.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  rcases hc with ⟨ht,hl,hh,hshape⟩
  rcases hshape with ⟨ht0,ht1,hcos,hl0,hlh,hh1,hcl,hch,hsmall,hbig,hrl,hrh⟩
  have ts := P.theta.sound ht
  have ls := P.phaseLo.sound hl
  have hs := P.phaseHi.sound hh
  have thetaRange : 0≤P.theta.angle ∧ P.theta.angle<Real.pi/2 := by
    have h0 : (0 : ℝ)≤P.theta.turn := by exact_mod_cast ht0
    have h1 : (P.theta.turn : ℝ)<1/4 := by simpa using (Rat.cast_lt (K := ℝ)).mpr ht1
    constructor <;> unfold Trig.angle <;> nlinarith [Real.pi_pos]
  have lowerRange : -(Real.pi/2)<P.phaseLo.angle ∧ P.phaseLo.angle<Real.pi/2 := by
    have h0 : (0 : ℝ)≤P.phaseLo.turn := by exact_mod_cast hl0
    have h1 : (P.phaseLo.turn : ℝ)<1/4 := by simpa using (Rat.cast_lt (K := ℝ)).mpr (hlh.trans_lt hh1)
    constructor <;> unfold Trig.angle <;> nlinarith [Real.pi_pos]
  have upperRange : -(Real.pi/2)<P.phaseHi.angle ∧ P.phaseHi.angle<Real.pi/2 := by
    have h0 : (0 : ℝ)≤P.phaseHi.turn := by exact_mod_cast hl0.trans hlh
    have h1 : (P.phaseHi.turn : ℝ)<1/4 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hh1
    constructor <;> unfold Trig.angle <;> nlinarith [Real.pi_pos]
  have domain : P.theta.angle∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain := by
    refine ⟨thetaRange.1,?_⟩
    have hcr : U/2≤Real.cos P.theta.angle := by
      have hq : U/2≤(P.theta.cos.lo : ℝ) := by simpa [U] using (Rat.cast_le (K := ℝ)).mpr hcos
      exact hq.trans ts.2.1
    have hanti := Real.arccos_le_arccos hcr
    rwa [Real.arccos_cos thetaRange.1 (by linarith [thetaRange.2,Real.pi_pos])] at hanti
  have den : Contains P.smallDen (1-U*Real.cos P.theta.angle) := by
    unfold Point.smallDen
    convert subBounds_contains (pointBounds_contains 1)
      (scaleBounds_contains ts.2 upperRadiusQ) using 1
    unfold U
    push_cast
    ring
  have bigden : Contains P.bigDen (DiskCovering.N23.Lower.Geometry.SeamSupport.denominator P.theta.angle) := by
    unfold Point.bigDen
    convert subBounds_contains (pointBounds_contains (1+upperRadiusQ^2))
      (scaleBounds_contains ts.2 (2*upperRadiusQ)) using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.denominator U
    push_cast
    ring
  have num : Contains P.numerator (U*Real.sin P.theta.angle) := by
    unfold Point.numerator
    convert scaleBounds_contains ts.1 upperRadiusQ using 1
    unfold U
    ring
  have low := subBounds_contains (mulBounds_contains ls.1 den) (mulBounds_contains num ls.2)
  have high := subBounds_contains (mulBounds_contains num hs.2) (mulBounds_contains hs.1 den)
  have lowle : Real.sin P.phaseLo.angle*(1-U*Real.cos P.theta.angle)≤
      U*Real.sin P.theta.angle*Real.cos P.phaseLo.angle := by
    have hr : (P.lowResidual.hi : ℝ)≤0 := by exact_mod_cast hrl
    have hl' : _ ≤ (P.lowResidual.hi : ℝ) := low.2
    linarith
  have highle : U*Real.sin P.theta.angle*Real.cos P.phaseHi.angle≤
      Real.sin P.phaseHi.angle*(1-U*Real.cos P.theta.angle) := by
    have hr : (P.highResidual.hi : ℝ)≤0 := by exact_mod_cast hrh
    have hh' : _ ≤ (P.highResidual.hi : ℝ) := high.2
    linarith
  have cosl : 0<Real.cos P.phaseLo.angle := by
    have hr : (0 : ℝ)<P.phaseLo.cos.lo := by exact_mod_cast hcl
    exact hr.trans_le ls.2.1
  have cosh : 0<Real.cos P.phaseHi.angle := by
    have hr : (0 : ℝ)<P.phaseHi.cos.lo := by exact_mod_cast hch
    exact hr.trans_le hs.2.1
  have lowerTan : Real.tan P.phaseLo.angle≤U*Real.sin P.theta.angle/(1-U*Real.cos P.theta.angle) := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_le_div_iff₀ cosl (DiskCovering.N23.Lower.Geometry.SeamSupport.angle_den_pos _)).mpr lowle
  have upperTan : U*Real.sin P.theta.angle/(1-U*Real.cos P.theta.angle)≤Real.tan P.phaseHi.angle := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_le_div_iff₀ (DiskCovering.N23.Lower.Geometry.SeamSupport.angle_den_pos _) cosh).mpr highle
  have phase : Contains P.phaseBounds (DiskCovering.N23.Lower.Geometry.SeamSupport.angle P.theta.angle) := by
    have hlow := Real.arctan_mono lowerTan
    have hhigh := Real.arctan_mono upperTan
    rw [Real.arctan_tan lowerRange.1 lowerRange.2] at hlow
    rw [Real.arctan_tan upperRange.1 upperRange.2] at hhigh
    exact ⟨P.phaseLo.angle_contains.1.trans hlow,hhigh.trans P.phaseHi.angle_contains.2⟩
  have first : Contains P.firstBounds (DiskCovering.N23.Lower.Geometry.SeamSupport.angleFirst P.theta.angle) := by
    have hinv := positiveInvBounds_contains hbig bigden
    have hn := subBounds_contains ts.2 (pointBounds_contains upperRadiusQ)
    unfold Point.firstBounds
    convert scaleBounds_contains (mulBounds_contains hn hinv) upperRadiusQ using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.angleFirst U
    ring
  exact ⟨domain,ts.1,ts.2,phase,first⟩

end

def hBounds (P : Point) (mu : ℚ) : Bounds :=
  subBounds (scaleBounds P.theta.sin (upperRadiusQ/2)) (scaleBounds P.phaseBounds mu)

def hFirstBounds (P : Point) (mu : ℚ) : Bounds :=
  subBounds (scaleBounds P.theta.cos (upperRadiusQ/2)) (scaleBounds P.firstBounds mu)

structure JetBounds where
  value : Bounds
  left : Bounds
  right : Bounds

def mlBounds (A B : Point) (S : Trig) : JetBounds where
  value := addBounds
    (addBounds
      (subBounds (addBounds (hBounds A (lambdaQ+qQ*upperRadiusQ^2)) (hBounds B lambdaQ))
        (scaleBounds S.sin (upperRadiusQ^2/2)))
      (scaleBounds (addBounds (scaleBounds A.theta.angleBounds (pQ-qQ))
        (scaleBounds B.theta.angleBounds (pQ+qQ))) (upperRadiusQ^2/2)))
    (scaleBounds piBounds (qQ*upperRadiusQ^2/2))
  left := addBounds
    (subBounds (hFirstBounds A (lambdaQ+qQ*upperRadiusQ^2)) (scaleBounds S.cos (upperRadiusQ^2/2)))
    (pointBounds (upperRadiusQ^2/2*(pQ-qQ)))
  right := addBounds
    (subBounds (hFirstBounds B lambdaQ) (scaleBounds S.cos (upperRadiusQ^2/2)))
    (pointBounds (upperRadiusQ^2/2*(pQ+qQ)))

def llBounds (A B : Point) (S : Trig) : JetBounds where
  value := subBounds (addBounds (hBounds A lambdaQ) (hBounds B lambdaQ))
    (scaleBounds S.sin (upperRadiusQ^2/2))
  left := subBounds (hFirstBounds A lambdaQ) (scaleBounds S.cos (upperRadiusQ^2/2))
  right := subBounds (hFirstBounds B lambdaQ) (scaleBounds S.cos (upperRadiusQ^2/2))

def specialBounds (A B : Point) (S H : Trig) : JetBounds :=
  let L := llBounds A B S
  let V := addBounds (addBounds H.sin (scaleBounds S.sin (1/2))) (scaleBounds H.angleBounds (1/2))
  let F := addBounds (addBounds H.cos S.cos) (pointBounds (1/2))
  ⟨subBounds L.value (scaleBounds V (upperRadiusQ^2)),
   subBounds L.left (scaleBounds F (upperRadiusQ^2/2)),
   subBounds L.right (scaleBounds F (upperRadiusQ^2/2))⟩

structure EdgeCert (n : ℕ) where
  edge : DiskCovering.N23.Lower.Geometry.SeamSupport.Edge n
  sum : Trig
  half : Trig

def EdgeCert.check {n : ℕ} (E : EdgeCert n) (P : Fin n→Point) : Bool :=
  E.sum.check && E.half.check &&
    decide (E.sum.turn=(P E.edge.left).theta.turn+(P E.edge.right).theta.turn ∧
      2*E.half.turn=E.sum.turn)

def EdgeCert.bounds {n : ℕ} (E : EdgeCert n) (P : Fin n→Point) : JetBounds :=
  let A := P E.edge.left
  let B := P E.edge.right
  match E.edge.kind with
  | .mlLeft => mlBounds A B E.sum
  | .mlRight => let J := mlBounds B A E.sum; ⟨J.value,J.right,J.left⟩
  | .ll => llBounds A B E.sum
  | .special => specialBounds A B E.sum E.half

noncomputable section

private theorem h_contains (P : Point) (hp : P.check=true) (mu : ℚ) :
    Contains (hBounds P mu) (DiskCovering.N23.Lower.Geometry.SeamSupport.h (mu : ℝ) P.theta.angle) := by
  have hs := P.sound hp
  unfold hBounds
  convert subBounds_contains (scaleBounds_contains hs.2.1 (upperRadiusQ/2))
    (scaleBounds_contains hs.2.2.2.1 mu) using 1
  unfold DiskCovering.N23.Lower.Geometry.SeamSupport.h U
  push_cast
  ring

private theorem hFirst_contains (P : Point) (hp : P.check=true) (mu : ℚ) :
    Contains (hFirstBounds P mu) (DiskCovering.N23.Lower.Geometry.SeamSupport.hFirst (mu : ℝ) P.theta.angle) := by
  have hs := P.sound hp
  unfold hFirstBounds
  convert subBounds_contains (scaleBounds_contains hs.2.2.1 (upperRadiusQ/2))
    (scaleBounds_contains hs.2.2.2.2 mu) using 1
  unfold DiskCovering.N23.Lower.Geometry.SeamSupport.hFirst U
  push_cast
  ring

private theorem ml_contains (A B : Point) (S : Trig)
    (ha : A.check=true) (hb : B.check=true)
    (hs : Contains S.sin (Real.sin (A.theta.angle+B.theta.angle)))
    (hc : Contains S.cos (Real.cos (A.theta.angle+B.theta.angle))) :
    Contains (mlBounds A B S).value (DiskCovering.N23.Lower.Geometry.SeamSupport.ml A.theta.angle B.theta.angle) ∧
    Contains (mlBounds A B S).left (DiskCovering.N23.Lower.Geometry.SeamSupport.mlLeft A.theta.angle B.theta.angle) ∧
    Contains (mlBounds A B S).right (DiskCovering.N23.Lower.Geometry.SeamSupport.mlRight A.theta.angle B.theta.angle) := by
  have hv := addBounds_contains
    (addBounds_contains
      (subBounds_contains (addBounds_contains (h_contains A ha (lambdaQ+qQ*upperRadiusQ^2))
        (h_contains B hb lambdaQ)) (scaleBounds_contains hs (upperRadiusQ^2/2)))
      (scaleBounds_contains (addBounds_contains
        (scaleBounds_contains A.theta.angle_contains (pQ-qQ))
        (scaleBounds_contains B.theta.angle_contains (pQ+qQ))) (upperRadiusQ^2/2)))
    (scaleBounds_contains pi_contains (qQ*upperRadiusQ^2/2))
  have hl := addBounds_contains
    (subBounds_contains (hFirst_contains A ha (lambdaQ+qQ*upperRadiusQ^2))
      (scaleBounds_contains hc (upperRadiusQ^2/2)))
    (pointBounds_contains (upperRadiusQ^2/2*(pQ-qQ)))
  have hr := addBounds_contains
    (subBounds_contains (hFirst_contains B hb lambdaQ) (scaleBounds_contains hc (upperRadiusQ^2/2)))
    (pointBounds_contains (upperRadiusQ^2/2*(pQ+qQ)))
  unfold mlBounds
  refine ⟨?_,?_,?_⟩
  · convert hv using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.ml DiskCovering.N23.Lower.Geometry.SeamSupport.h DiskCovering.N23.Lower.Geometry.SeamSupport.lambda DiskCovering.N23.Lower.Geometry.B13FanPrice.p DiskCovering.N23.Lower.Geometry.B13FanPrice.q U pQ qQ lambdaQ
    push_cast
    ring
  · convert hl using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.mlLeft DiskCovering.N23.Lower.Geometry.SeamSupport.hFirst DiskCovering.N23.Lower.Geometry.SeamSupport.lambda DiskCovering.N23.Lower.Geometry.B13FanPrice.p DiskCovering.N23.Lower.Geometry.B13FanPrice.q U pQ qQ lambdaQ
    push_cast
    ring
  · convert hr using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.mlRight DiskCovering.N23.Lower.Geometry.SeamSupport.hFirst DiskCovering.N23.Lower.Geometry.SeamSupport.lambda DiskCovering.N23.Lower.Geometry.B13FanPrice.p DiskCovering.N23.Lower.Geometry.B13FanPrice.q U pQ qQ lambdaQ
    push_cast
    ring

private theorem ll_contains (A B : Point) (S : Trig)
    (ha : A.check=true) (hb : B.check=true)
    (hs : Contains S.sin (Real.sin (A.theta.angle+B.theta.angle)))
    (hc : Contains S.cos (Real.cos (A.theta.angle+B.theta.angle))) :
    Contains (llBounds A B S).value (DiskCovering.N23.Lower.Geometry.SeamSupport.ll A.theta.angle B.theta.angle) ∧
    Contains (llBounds A B S).left (DiskCovering.N23.Lower.Geometry.SeamSupport.llLeft A.theta.angle B.theta.angle) ∧
    Contains (llBounds A B S).right (DiskCovering.N23.Lower.Geometry.SeamSupport.llRight A.theta.angle B.theta.angle) := by
  have hv := subBounds_contains (addBounds_contains (h_contains A ha lambdaQ) (h_contains B hb lambdaQ))
    (scaleBounds_contains hs (upperRadiusQ^2/2))
  have hl := subBounds_contains (hFirst_contains A ha lambdaQ) (scaleBounds_contains hc (upperRadiusQ^2/2))
  have hr := subBounds_contains (hFirst_contains B hb lambdaQ) (scaleBounds_contains hc (upperRadiusQ^2/2))
  unfold llBounds
  refine ⟨?_,?_,?_⟩
  · convert hv using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.ll DiskCovering.N23.Lower.Geometry.SeamSupport.h DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U lambdaQ
    push_cast
    ring
  · convert hl using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.llLeft DiskCovering.N23.Lower.Geometry.SeamSupport.hFirst DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U lambdaQ
    push_cast
    ring
  · convert hr using 1
    unfold DiskCovering.N23.Lower.Geometry.SeamSupport.llRight DiskCovering.N23.Lower.Geometry.SeamSupport.hFirst DiskCovering.N23.Lower.Geometry.SeamSupport.lambda U lambdaQ
    push_cast
    ring

theorem EdgeCert.sound {n : ℕ} (E : EdgeCert n) (P : Fin n→Point)
    (hp : ∀ i,(P i).check=true) (he : E.check P=true) :
    Contains (E.bounds P).value
      (DiskCovering.N23.Lower.Geometry.SeamSupport.value E.edge.kind (P E.edge.left).theta.angle (P E.edge.right).theta.angle) ∧
    Contains (E.bounds P).left
      (DiskCovering.N23.Lower.Geometry.SeamSupport.gradLeft E.edge.kind (P E.edge.left).theta.angle (P E.edge.right).theta.angle) ∧
    Contains (E.bounds P).right
      (DiskCovering.N23.Lower.Geometry.SeamSupport.gradRight E.edge.kind (P E.edge.left).theta.angle (P E.edge.right).theta.angle) := by
  have checked : E.sum.check=true ∧ E.half.check=true ∧
      (E.sum.turn=(P E.edge.left).theta.turn+(P E.edge.right).theta.turn ∧
       2*E.half.turn=E.sum.turn) := by
    simpa only [EdgeCert.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using he
  have hsum : E.sum.angle=(P E.edge.left).theta.angle+(P E.edge.right).theta.angle := by
    unfold Trig.angle
    rw [checked.2.2.1]
    push_cast
    ring
  have hhalf : E.half.angle=((P E.edge.left).theta.angle+(P E.edge.right).theta.angle)/2 := by
    have heq : 2*E.half.angle=E.sum.angle := by
      have hq : (2 : ℝ)*(E.half.turn : ℝ)=E.sum.turn := by exact_mod_cast checked.2.2.2
      calc 2 * E.half.angle = 2 * Real.pi * (2 * (E.half.turn : ℝ)) := by
            unfold Trig.angle; ring
        _ = E.sum.angle := by rw [hq]; rfl
    linarith
  have hs := E.sum.sound checked.1
  rw [hsum] at hs
  let A := P E.edge.left
  let B := P E.edge.right
  cases hk : E.edge.kind with
  | mlLeft =>
    simpa only [EdgeCert.bounds,hk,DiskCovering.N23.Lower.Geometry.SeamSupport.value,DiskCovering.N23.Lower.Geometry.SeamSupport.gradLeft,DiskCovering.N23.Lower.Geometry.SeamSupport.gradRight]
      using ml_contains A B E.sum (hp _) (hp _) hs.1 hs.2
  | mlRight =>
    have hh := ml_contains B A E.sum (hp _) (hp _)
      (by simpa only [add_comm] using hs.1) (by simpa only [add_comm] using hs.2)
    simpa only [EdgeCert.bounds,hk,DiskCovering.N23.Lower.Geometry.SeamSupport.value,DiskCovering.N23.Lower.Geometry.SeamSupport.gradLeft,DiskCovering.N23.Lower.Geometry.SeamSupport.gradRight]
      using And.intro hh.1 (And.intro hh.2.2 hh.2.1)
  | ll =>
    simpa only [EdgeCert.bounds,hk,DiskCovering.N23.Lower.Geometry.SeamSupport.value,DiskCovering.N23.Lower.Geometry.SeamSupport.gradLeft,DiskCovering.N23.Lower.Geometry.SeamSupport.gradRight]
      using ll_contains A B E.sum (hp _) (hp _) hs.1 hs.2
  | special =>
    simp only [EdgeCert.bounds,hk,DiskCovering.N23.Lower.Geometry.SeamSupport.value,DiskCovering.N23.Lower.Geometry.SeamSupport.gradLeft,DiskCovering.N23.Lower.Geometry.SeamSupport.gradRight]
    have hl := ll_contains A B E.sum (hp _) (hp _) hs.1 hs.2
    have hh := E.half.sound checked.2.1
    have hb := E.half.angle_contains
    rw [hhalf] at hh hb
    have hv := addBounds_contains (addBounds_contains hh.1 (scaleBounds_contains hs.1 (1/2)))
      (scaleBounds_contains hb (1/2))
    have hf := addBounds_contains (addBounds_contains hh.2 hs.2) (pointBounds_contains (1/2))
    have hv' : Contains
        (addBounds (addBounds E.half.sin (scaleBounds E.sum.sin (1/2)))
          (scaleBounds E.half.angleBounds (1/2)))
        (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 ((A.theta.angle+B.theta.angle)/2)) := by
      convert hv using 1
      dsimp only [A, B]
      unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1
      rw [DiskCovering.N23.Lower.Geometry.StarPrice.F_sine]
      norm_num
      ring_nf
    have hf' : Contains (addBounds (addBounds E.half.cos E.sum.cos) (pointBounds (1/2)))
        (DiskCovering.N23.Lower.Geometry.SeamSupport.H1First ((A.theta.angle+B.theta.angle)/2)) := by
      convert hf using 1
      dsimp only [A, B]
      unfold DiskCovering.N23.Lower.Geometry.SeamSupport.H1First
      rw [show 2 * (((P E.edge.left).theta.angle + (P E.edge.right).theta.angle) / 2) =
        (P E.edge.left).theta.angle + (P E.edge.right).theta.angle by ring]
      norm_num
    dsimp only [specialBounds, A, B]
    refine ⟨?_,?_,?_⟩
    · have hc := subBounds_contains hl.1 (scaleBounds_contains hv' (upperRadiusQ^2))
      rwa [show DiskCovering.N23.Lower.Geometry.SeamSupport.ll (P E.edge.left).theta.angle (P E.edge.right).theta.angle -
          DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (((P E.edge.left).theta.angle + (P E.edge.right).theta.angle) / 2) *
            ↑(upperRadiusQ ^ 2) =
          DiskCovering.N23.Lower.Geometry.SeamSupport.special (P E.edge.left).theta.angle (P E.edge.right).theta.angle by
        unfold DiskCovering.N23.Lower.Geometry.SeamSupport.special U; push_cast; ring] at hc
    · have hc := subBounds_contains hl.2.1 (scaleBounds_contains hf' (upperRadiusQ^2/2))
      rwa [show DiskCovering.N23.Lower.Geometry.SeamSupport.llLeft A.theta.angle B.theta.angle -
          DiskCovering.N23.Lower.Geometry.SeamSupport.H1First ((A.theta.angle + B.theta.angle) / 2) *
            ((upperRadiusQ ^ 2 / 2 : ℚ) : ℝ) =
          DiskCovering.N23.Lower.Geometry.SeamSupport.specialLeft A.theta.angle B.theta.angle by
        unfold DiskCovering.N23.Lower.Geometry.SeamSupport.specialLeft U; push_cast; ring] at hc
    · have hc := subBounds_contains hl.2.2 (scaleBounds_contains hf' (upperRadiusQ^2/2))
      rwa [show DiskCovering.N23.Lower.Geometry.SeamSupport.llRight A.theta.angle B.theta.angle -
          DiskCovering.N23.Lower.Geometry.SeamSupport.H1First ((A.theta.angle + B.theta.angle) / 2) *
            ((upperRadiusQ ^ 2 / 2 : ℚ) : ℝ) =
          DiskCovering.N23.Lower.Geometry.SeamSupport.specialRight A.theta.angle B.theta.angle by
        unfold DiskCovering.N23.Lower.Geometry.SeamSupport.specialRight U; push_cast; ring] at hc

end

structure Cert (n m : ℕ) where
  point : Fin n→Point
  edge : Fin m→EdgeCert n
  floor : ℚ

def Cert.edges {n m : ℕ} (D : Cert n m) : Fin m→DiskCovering.N23.Lower.Geometry.SeamSupport.Edge n := fun e=>(D.edge e).edge

def Cert.totalBounds {n m : ℕ} (D : Cert n m) : Bounds :=
  sumBounds (fun e=>((D.edge e).bounds D.point).value)

def Cert.gradientBounds {n m : ℕ} (D : Cert n m) (i : Fin n) : Bounds :=
  sumBounds (fun e=>addBounds
    (if (D.edge e).edge.left=i then ((D.edge e).bounds D.point).left else pointBounds 0)
    (if (D.edge e).edge.right=i then ((D.edge e).bounds D.point).right else pointBounds 0))

def Cert.lower {n m : ℕ} (D : Cert n m) : ℚ :=
  D.totalBounds.lo-DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper/2*(∑ i,absUpper (D.gradientBounds i))

def Cert.check {n m : ℕ} (D : Cert n m) : Bool :=
  decide (∀ i,(D.point i).check=true) &&
  decide (∀ e,(D.edge e).check D.point=true) && decide (D.floor≤D.lower)

noncomputable section

/-- A finite successful gate entails the inequality on the entire real box,
including nonstationary reference cuts and independently varying radii. -/
theorem Cert.sound {n m : ℕ} (D : Cert n m) (checked : D.check=true)
    (x : Fin n→ℝ) (hx : ∀ i,x i∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain) :
    (D.floor : ℝ)≤DiskCovering.N23.Lower.Geometry.SeamSupport.total D.edges x := by
  have h : (∀ i,(D.point i).check=true) ∧
      (∀ e,(D.edge e).check D.point=true) ∧ D.floor≤D.lower := by
    simpa only [Cert.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  let a : Fin n→ℝ := fun i=>(D.point i).theta.angle
  have ha : ∀ i,a i∈DiskCovering.N23.Lower.Geometry.SeamSupport.domain := fun i=>((D.point i).sound (h.1 i)).1
  have hes := fun e=>(D.edge e).sound D.point h.1 (h.2.1 e)
  have hv : Contains D.totalBounds (DiskCovering.N23.Lower.Geometry.SeamSupport.total D.edges a) :=
    sumBounds_contains (fun e=>(hes e).1)
  have hg (i : Fin n) : Contains (D.gradientBounds i) (DiskCovering.N23.Lower.Geometry.SeamSupport.gradient D.edges a i) := by
    apply sumBounds_contains
    intro e
    apply addBounds_contains
    · by_cases hleft : (D.edge e).edge.left = i
      · rw [ite_eq_left hleft, ite_eq_left (show (D.edges e).left = i from hleft)]; exact (hes e).2.1
      · rw [ite_eq_right hleft, ite_eq_right (show (D.edges e).left ≠ i from hleft)]
        simpa using pointBounds_contains 0
    · by_cases hright : (D.edge e).edge.right = i
      · rw [ite_eq_left hright, ite_eq_left (show (D.edges e).right = i from hright)]; exact (hes e).2.2
      · rw [ite_eq_right hright, ite_eq_right (show (D.edges e).right ≠ i from hright)]
        simpa using pointBounds_contains 0
  have habs : (∑ i,|DiskCovering.N23.Lower.Geometry.SeamSupport.gradient D.edges a i|)≤
      ((∑ i,absUpper (D.gradientBounds i) : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    exact Finset.sum_le_sum (fun i _=>absUpper_sound (hg i))
  have hsum0 : (0 : ℝ)≤((∑ i,absUpper (D.gradientBounds i) : ℚ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (fun i _=>absUpper_nonneg (D.gradientBounds i))
  have hpi : Real.pi / 2 * ((∑ i,absUpper (D.gradientBounds i) : ℚ) : ℝ) ≤
      (DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper : ℝ) / 2 * ((∑ i,absUpper (D.gradientBounds i) : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by simpa only [piBounds] using pi_contains.2) (by norm_num))
      hsum0
  have hmul := mul_le_mul_of_nonneg_left habs (show (0 : ℝ)≤Real.pi/2 by positivity)
  have hf : (D.floor : ℝ)≤(D.totalBounds.lo : ℝ)-
      (DiskCovering.N23.Lower.Geometry.TrianglePrice.piUpper : ℝ)/2*((∑ i,absUpper (D.gradientBounds i) : ℚ) : ℝ) := by
    exact_mod_cast h.2.2
  have hbox := DiskCovering.N23.Lower.Geometry.SeamSupport.whole_box_lower D.edges a x ha hx
  linarith [hv.1,hmul,hpi]

end
end DiskCovering.N23.Lower.Geometry.SeamCertificate
