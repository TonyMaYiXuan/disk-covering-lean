module

public import DiskCovering.N11.Root.ImportAdapter
public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Tactic

public import DiskCovering.N11.Root.CertificateData.Block000
public import DiskCovering.N11.Root.CertificateData.Block001
public import DiskCovering.N11.Root.CertificateData.Block002

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! A compact exact isolator for the inverse of the existing `N11.radius`.
The input is one adjacent dyadic interval. Its polynomial endpoint signs are
checked by integer arithmetic; uniqueness is inherited from the already
formalized radius-root interval via the reciprocal polynomial identity.
This module does not use a separate KKT Newton box as a root identity. -/

namespace DiskCovering.N11.Root.RootCertificate11
open Geometry.Basic (dot length sqDist_eq sqDist_pos sqNorm vsmul vsub)
open Geometry.Circle (circleDenominator otherCirclePoint otherCirclePoint_incidence)

open Exact.Root.IntervalHorner Exact.Interval.IntervalHorner

structure Certificate where
  lower : ℤ
  upper : ℤ
  denominator : ℤ
  xNumeratorBounds : Exact.Interval.IntervalHorner.Bounds
  xNumeratorSteps : List Exact.Interval.IntervalHorner.Bounds
  bNumeratorBounds : Exact.Interval.IntervalHorner.Bounds
  bNumeratorSteps : List Exact.Interval.IntervalHorner.Bounds
  derivativeBounds : Exact.Interval.IntervalHorner.Bounds
  derivativeSteps : List Exact.Interval.IntervalHorner.Bounds
  deriving DecidableEq, Repr

/-- Homogeneous integer numerator for evaluating an ascending coefficient
list at `a/b`, with denominator `b^length`. -/
def evalNumerator : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: cs, a, b => c * b ^ (cs.length + 1) + a * evalNumerator cs a b

theorem evalNumerator_spec (cs : List ℤ) (a b : ℤ) (hb : b ≠ 0) :
    (evalNumerator cs a b : ℝ) = (b : ℝ) ^ cs.length *
      Exact.Interval.IntervalHorner.eval cs ((a : ℝ) / (b : ℝ)) := by
  induction cs with
  | nil => simp [evalNumerator, Exact.Interval.IntervalHorner.eval]
  | cons c cs ih =>
      simp only [evalNumerator, List.length_cons, Int.cast_add, Int.cast_mul,
        Int.cast_pow, Exact.Interval.IntervalHorner.eval]
      rw [ih]
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      field_simp [hbR]
      ring

noncomputable def intervalLower (c : Certificate) : ℝ :=
  (c.lower : ℝ) / (c.denominator : ℝ)

noncomputable def intervalUpper (c : Certificate) : ℝ :=
  (c.upper : ℝ) / (c.denominator : ℝ)

def rootScale : ℤ := 2^1024
def intervalScale : ℤ := rootScale^2
def intervalLowerInput (c : Certificate) : ℤ := c.lower * rootScale
def intervalUpperInput (c : Certificate) : ℤ := c.upper * rootScale

theorem intervalScale_pos : 0 < intervalScale := by
  unfold intervalScale rootScale
  exact pow_pos (pow_pos (by norm_num : (0 : ℤ) < 2) 1024) 2

def xPolynomialCheck (c : Certificate) : Bool :=
  Exact.Interval.IntervalHorner.check intervalScale (intervalLowerInput c) (intervalUpperInput c)
    shapeXCoeffs c.xNumeratorBounds c.xNumeratorSteps

def bPolynomialCheck (c : Certificate) : Bool :=
  Exact.Interval.IntervalHorner.check intervalScale (intervalLowerInput c) (intervalUpperInput c)
    shapeBCoeffs c.bNumeratorBounds c.bNumeratorSteps

def derivativePolynomialCheck (c : Certificate) : Bool :=
  Exact.Interval.IntervalHorner.check intervalScale (intervalLowerInput c) (intervalUpperInput c)
    (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
    c.derivativeBounds c.derivativeSteps

def numeratorLower (b : Exact.Interval.IntervalHorner.Bounds) : ℤ := -b.upper
def numeratorUpper (b : Exact.Interval.IntervalHorner.Bounds) : ℤ := -b.lower
def denominatorLower (b : Exact.Interval.IntervalHorner.Bounds) (m : ℤ) : ℤ := m * (-b.upper)
def denominatorUpper (b : Exact.Interval.IntervalHorner.Bounds) (m : ℤ) : ℤ := m * (-b.lower)

-- BEGIN GENERATED ROOT BOX DATA
def rootLowerInput : ℤ := 473097243501913322091734994374994953443282353376748124487923746744520967061723926426944829617883340650099223485932072275015206146603134749775750932374662539122573091220341036042012181856357672408393215990015988030074732658791517586207253687823317666555154452031332003623163508493153854213383382769067671734631
def rootUpperInput : ℤ := 473097243501913322091734994374994953443282353376748124487923746744520967061723926426944829617883340650099223485932072275015206146603134749775750932374662539122573091220341036042012181856357672408393215990015988030074732658791517586207253687823317666555154452031332003623163508493153854213383382769067671734632
def xBoxLowerNumerator : ℤ := 40761223041470019032915038871638868809531263032857
def xBoxLowerDenominator : ℤ := 50000000000000000000000000000000000000000000000000
def xBoxUpperNumerator : ℤ := 40761223041470019032915038871738868809531263032857
def xBoxUpperDenominator : ℤ := 50000000000000000000000000000000000000000000000000
def bBoxLowerNumerator : ℤ := 234884120097565953728572783927098658792883366655389
def bBoxLowerDenominator : ℤ := 100000000000000000000000000000000000000000000000000
def bBoxUpperNumerator : ℤ := 234884120097565953728572783927298658792883366655389
def bBoxUpperDenominator : ℤ := 100000000000000000000000000000000000000000000000000
def rBoxLowerNumerator : ℤ := 52633815452396164110430023190093922103342336956477
def rBoxLowerDenominator : ℤ := 20000000000000000000000000000000000000000000000000
def rBoxUpperNumerator : ℤ := 52633815452396164110430023190133922103342336956477
def rBoxUpperDenominator : ℤ := 20000000000000000000000000000000000000000000000000
-- END GENERATED ROOT BOX DATA

def rootInputConditions (c : Certificate) : Prop :=
  c.denominator = 2^1024 ∧ c.lower = rootLowerInput ∧
      c.upper = rootUpperInput ∧ c.upper = c.lower + 1 ∧ 0 < c.lower ∧
      c.lower * upperNumerator > denominator * c.denominator ∧
      c.upper * lowerNumerator < denominator * c.denominator ∧
      c.lower * rBoxLowerDenominator > rBoxLowerNumerator * c.denominator ∧
      c.upper * rBoxUpperDenominator < rBoxUpperNumerator * c.denominator

instance (c : Certificate) : Decidable (rootInputConditions c) := by
  unfold rootInputConditions
  infer_instance

def rootInputCheck (c : Certificate) : Bool :=
  decide (rootInputConditions c) &&
    decide (0 < evalNumerator inverseRadiusCoeffs c.lower c.denominator) &&
    decide (evalNumerator inverseRadiusCoeffs c.upper c.denominator < 0)

theorem rootInputFacts_of_check (c : Certificate) (hc : rootInputCheck c = true) :
    rootInputConditions c ∧ 0 < evalNumerator inverseRadiusCoeffs c.lower c.denominator ∧
      evalNumerator inverseRadiusCoeffs c.upper c.denominator < 0 := by
  have hb : decide (rootInputConditions c) = true ∧
      decide (0 < evalNumerator inverseRadiusCoeffs c.lower c.denominator) = true ∧
      decide (evalNumerator inverseRadiusCoeffs c.upper c.denominator < 0) = true := by
    simpa only [rootInputCheck, Bool.and_eq_true, and_assoc] using hc
  exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2.1, of_decide_eq_true hb.2.2⟩

def ratioFacts (num der : Exact.Interval.IntervalHorner.Bounds) (m loNum loDen hiNum hiDen : ℤ) : Prop :=
  0 < numeratorLower num ∧ 0 < denominatorLower der m ∧
    loNum * denominatorUpper der m < numeratorLower num * loDen ∧
    numeratorUpper num * hiDen < hiNum * denominatorLower der m

instance (num der : Exact.Interval.IntervalHorner.Bounds) (m loNum loDen hiNum hiDen : ℤ) :
    Decidable (ratioFacts num der m loNum loDen hiNum hiDen) := by
  unfold ratioFacts
  infer_instance

def ratioCheck (num der : Exact.Interval.IntervalHorner.Bounds) (m loNum loDen hiNum hiDen : ℤ) : Bool :=
  decide (ratioFacts num der m loNum loDen hiNum hiDen)

def xRatioCheck (c : Certificate) : Bool :=
  ratioCheck c.xNumeratorBounds c.derivativeBounds 1701
    xBoxLowerNumerator xBoxLowerDenominator xBoxUpperNumerator xBoxUpperDenominator

def bRatioCheck (c : Certificate) : Bool :=
  ratioCheck c.bNumeratorBounds c.derivativeBounds 105
    bBoxLowerNumerator bBoxLowerDenominator bBoxUpperNumerator bBoxUpperDenominator

def checkRoot11 (c : Certificate) : Bool :=
  rootInputCheck c && xPolynomialCheck c && bPolynomialCheck c &&
    derivativePolynomialCheck c && xRatioCheck c && bRatioCheck c

theorem changedRootLower_rejected (c : Certificate) (h : c.lower ≠ rootLowerInput) :
    rootInputCheck c = false := by
  have hnot : ¬ rootInputConditions c := by
    intro hc
    exact h hc.2.1
  have hdec : decide (rootInputConditions c) = false := by
    cases hdec : decide (rootInputConditions c) with
    | false => rfl
    | true => exact False.elim (hnot (of_decide_eq_true hdec))
  simp [rootInputCheck, hdec]

theorem changedRootUpper_rejected (c : Certificate) (h : c.upper ≠ rootUpperInput) :
    rootInputCheck c = false := by
  have hnot : ¬ rootInputConditions c := by
    intro hc
    exact h hc.2.2.1
  have hdec : decide (rootInputConditions c) = false := by
    cases hdec : decide (rootInputConditions c) with
    | false => rfl
    | true => exact False.elim (hnot (of_decide_eq_true hdec))
  simp [rootInputCheck, hdec]

private theorem positive_ratio_bounds {nlo n nhi dlo d dhi : ℝ}
    (hnlo : 0 < nlo) (hdlo : 0 < dlo)
    (hn : nlo ≤ n ∧ n ≤ nhi) (hd : dlo ≤ d ∧ d ≤ dhi) :
    nlo / dhi ≤ n / d ∧ n / d ≤ nhi / dlo := by
  have hdhi : 0 < dhi := lt_of_lt_of_le hdlo (hd.1.trans hd.2)
  have hdpos : 0 < d := lt_of_lt_of_le hdlo hd.1
  have hn0 : 0 ≤ n := le_trans hnlo.le hn.1
  have hnhi : 0 ≤ nhi := le_trans hn0 hn.2
  constructor
  · calc
      nlo / dhi ≤ n / dhi := (div_le_div_iff_of_pos_right hdhi).2 hn.1
      _ ≤ n / d := (div_le_div_iff₀ hdhi hdpos).2
        (mul_le_mul_of_nonneg_left hd.2 hn0)
  · calc
      n / d ≤ nhi / d := (div_le_div_iff_of_pos_right hdpos).2 hn.2
      _ ≤ nhi / dlo := (div_le_div_iff₀ hdpos hdlo).2
        (mul_le_mul_of_nonneg_left hd.1 hnhi)

private theorem ratioCheck_sound
    (num der : Exact.Interval.IntervalHorner.Bounds) (m loNum loDen hiNum hiDen : ℤ)
    {N D : ℝ}
    (hcheck : ratioCheck num der m loNum loDen hiNum hiDen = true)
    (hN : (numeratorLower num : ℝ) ≤ N ∧ N ≤ (numeratorUpper num : ℝ))
    (hD : (denominatorLower der m : ℝ) ≤ D ∧ D ≤ (denominatorUpper der m : ℝ))
    (hloDen : 0 < loDen) (hhiDen : 0 < hiDen) :
    (loNum : ℝ) / loDen < N / D ∧ N / D < (hiNum : ℝ) / hiDen := by
  have hfacts : ratioFacts num der m loNum loDen hiNum hiDen := by
    simpa only [ratioCheck] using of_decide_eq_true hcheck
  have hnlo : 0 < (numeratorLower num : ℝ) := by exact_mod_cast hfacts.1
  have hdlo : 0 < (denominatorLower der m : ℝ) := by exact_mod_cast hfacts.2.1
  have hnBounds := positive_ratio_bounds hnlo hdlo hN hD
  have hdhi : 0 < (denominatorUpper der m : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le hdlo hD.1) hD.2
  have hlo : (loNum : ℝ) / loDen <
      (numeratorLower num : ℝ) / (denominatorUpper der m : ℝ) := by
    apply (div_lt_div_iff₀ (by exact_mod_cast (show 0 < loDen from hloDen)) hdhi).2
    exact_mod_cast hfacts.2.2.1
  have hhi : (numeratorUpper num : ℝ) / (denominatorLower der m : ℝ) <
      (hiNum : ℝ) / hiDen := by
    apply (div_lt_div_iff₀ hdlo (by exact_mod_cast (show 0 < hiDen from hhiDen))).2
    exact_mod_cast hfacts.2.2.2
  exact ⟨hlo.trans_le hnBounds.1, hnBounds.2.trans_lt hhi⟩

-- BEGIN GENERATED ROOT DATA
def actual : Certificate where
  lower := rootLowerInput
  upper := rootUpperInput
  denominator := CertificateData.RootCertificate11.Data.denominator
  xNumeratorBounds := CertificateData.RootCertificate11.Data.xNumeratorBounds
  xNumeratorSteps := CertificateData.RootCertificate11.Data.xNumeratorSteps
  bNumeratorBounds := CertificateData.RootCertificate11.Data.bNumeratorBounds
  bNumeratorSteps := CertificateData.RootCertificate11.Data.bNumeratorSteps
  derivativeBounds := CertificateData.RootCertificate11.Data.derivativeBounds
  derivativeSteps := CertificateData.RootCertificate11.Data.derivativeSteps


theorem actual_check : checkRoot11 actual = true := by decide +kernel

theorem rootBox_of_input_check (c : Certificate) (hc : rootInputCheck c = true) :
    inverseRadius ∈ Set.Icc (intervalLower c) (intervalUpper c) := by
  have hparts := rootInputFacts_of_check c hc
  rcases hparts with ⟨hconditions, hsignlo, hsignhi⟩
  rcases hconditions with ⟨hden, _, _, hnext, hlo, hboxlo, hboxhi, hrboxlo, hrboxhi⟩
  have hdenpos : 0 < c.denominator := by omega
  have hdenR : (0 : ℝ) < (c.denominator : ℝ) := by exact_mod_cast hdenpos
  have hloR : 0 < intervalLower c := by
    unfold intervalLower
    exact div_pos (by exact_mod_cast hlo) hdenR
  have hhiR : 0 < intervalUpper c := by
    unfold intervalUpper
    exact div_pos (by exact_mod_cast (show 0 < c.upper by omega)) hdenR
  have hslo : 0 < Exact.Interval.IntervalHorner.eval inverseRadiusCoeffs (intervalLower c) := by
    have hn : (0 : ℝ) < (evalNumerator inverseRadiusCoeffs c.lower c.denominator : ℝ) := by
      exact_mod_cast hsignlo
    rw [evalNumerator_spec inverseRadiusCoeffs c.lower c.denominator (by omega)] at hn
    exact (mul_pos_iff_of_pos_left (pow_pos hdenR _)).mp hn
  have hshi : Exact.Interval.IntervalHorner.eval inverseRadiusCoeffs (intervalUpper c) < 0 := by
    have hn : (evalNumerator inverseRadiusCoeffs c.upper c.denominator : ℝ) < 0 := by
      exact_mod_cast hsignhi
    rw [evalNumerator_spec inverseRadiusCoeffs c.upper c.denominator (by omega)] at hn
    have hp := pow_pos hdenR inverseRadiusCoeffs.length
    by_contra hnegative
    have hnonneg : 0 ≤ Exact.Interval.IntervalHorner.eval inverseRadiusCoeffs (intervalUpper c) :=
      le_of_not_gt hnegative
    exact (not_lt_of_ge (mul_nonneg hp.le hnonneg)) hn
  have hlt : intervalLower c < intervalUpper c := by
    unfold intervalLower intervalUpper
    apply (div_lt_div_iff_of_pos_right hdenR).2
    exact_mod_cast (show c.lower < c.upper by omega)
  obtain ⟨η, hη, hηzero⟩ := intermediate_value_Icc'
    hlt.le (continuous_eval inverseRadiusCoeffs).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Exact.Interval.IntervalHorner.eval inverseRadiusCoeffs (intervalUpper c))
      (Exact.Interval.IntervalHorner.eval inverseRadiusCoeffs (intervalLower c)) from
      ⟨hshi.le, hslo.le⟩)
  have hηpos : 0 < η := lt_of_lt_of_le hloR hη.1
  have hboxlow : (denominator : ℝ) / (upperNumerator : ℝ) < intervalLower c := by
    have hnum : (0 : ℤ) < upperNumerator :=
      lt_trans interval_in_unit.1 interval_in_unit.2.1
    apply (div_lt_div_iff₀ (by exact_mod_cast hnum) hdenR).2
    exact_mod_cast hboxlo
  have hboxhigh : intervalUpper c < (denominator : ℝ) / (lowerNumerator : ℝ) := by
    have hnum : (0 : ℤ) < lowerNumerator := interval_in_unit.1
    apply (div_lt_div_iff₀ hdenR (by exact_mod_cast hnum)).2
    exact_mod_cast hboxhi
  have hηbroadlo : (denominator : ℝ) / (upperNumerator : ℝ) < η :=
    hboxlow.trans_le hη.1
  have hηbroadhigh : η < (denominator : ℝ) / (lowerNumerator : ℝ) :=
    hη.2.trans_lt hboxhigh
  have hηrecipLower : lower ≤ 1 / η := by
    rw [lower]
    apply (div_le_div_iff₀ denominator_real_pos hηpos).2
    have hp : (η : ℝ) * (lowerNumerator : ℝ) < (denominator : ℝ) := by
      exact (lt_div_iff₀ (by exact_mod_cast interval_in_unit.1)).1 hηbroadhigh
    nlinarith
  have hηrecipUpper : 1 / η ≤ upper := by
    rw [upper]
    apply (div_le_div_iff₀ hηpos denominator_real_pos).2
    have hp : (denominator : ℝ) < η * (upperNumerator : ℝ) := by
      have hupper : (0 : ℤ) < upperNumerator :=
        lt_trans interval_in_unit.1 interval_in_unit.2.1
      exact (div_lt_iff₀ (by exact_mod_cast hupper)).1 hηbroadlo
    nlinarith
  have hηroot : Exact.Interval.IntervalHorner.eval radiusCoeffs (1 / η) = 0 := by
    have hrec := Exact.Root.IntervalHorner.reciprocal_root inverseRadiusCoeffs hηpos.ne' hηzero
    have hcoeff : inverseRadiusCoeffs.reverse.map (- ·) = radiusCoeffs := by
      rw [inverse_coefficients]
      simp
    simpa only [hcoeff] using hrec
  have hsame := (Classical.choose_spec radius_root_exists_unique).2 (1 / η)
    ⟨⟨hηrecipLower, hηrecipUpper⟩, hηroot⟩
  have hsameRadius : 1 / η = radius := by simpa [radius] using hsame
  have hηeq : η = 1 / radius := by
    calc
      η = 1 / (1 / η) := by field_simp [hηpos.ne']
      _ = 1 / radius := by rw [hsameRadius]
  have hinv : η = inverseRadius := by simpa [inverseRadius] using hηeq
  simpa only [hinv] using hη

theorem rootBox_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    inverseRadius ∈ Set.Icc (intervalLower c) (intervalUpper c) := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  exact rootBox_of_input_check c hchecks.1

theorem inputBounds_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (intervalLowerInput c : ℝ) ≤ (intervalScale : ℝ) * inverseRadius ∧
      (intervalScale : ℝ) * inverseRadius ≤ (intervalUpperInput c : ℝ) := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  have hparts := rootInputFacts_of_check c hchecks.1
  have hdenI : c.denominator = rootScale := by
    change c.denominator = 2^1024
    exact hparts.1.1
  have hdenR : (c.denominator : ℝ) = (rootScale : ℝ) := by exact_mod_cast hdenI
  have hdenPosI : 0 < c.denominator := by
    rw [hdenI]
    exact pow_pos (by norm_num : (0 : ℤ) < 2) 1024
  have hdenPosR : (0 : ℝ) < c.denominator := by exact_mod_cast hdenPosI
  have hscaleI : intervalScale = c.denominator^2 := by
    unfold intervalScale
    rw [hdenI.symm]
  have hscaleR : (intervalScale : ℝ) = (c.denominator : ℝ)^2 := by
    exact_mod_cast hscaleI
  have hloEq : (intervalLowerInput c : ℝ) =
      (intervalScale : ℝ) * intervalLower c := by
    simp only [intervalLowerInput, intervalLower, Int.cast_mul]
    rw [hdenR.symm, hscaleR]
    field_simp [hdenPosR.ne']
  have hhiEq : (intervalUpperInput c : ℝ) =
      (intervalScale : ℝ) * intervalUpper c := by
    simp only [intervalUpperInput, intervalUpper, Int.cast_mul]
    rw [hdenR.symm, hscaleR]
    field_simp [hdenPosR.ne']
  have hscalePosI : 0 < intervalScale := by
    rw [hscaleI]
    exact sq_pos_of_pos hdenPosI
  have hscalePos : (0 : ℝ) < (intervalScale : ℝ) := by exact_mod_cast hscalePosI
  have hroot := rootBox_of_input_check c hchecks.1
  constructor
  · rw [hloEq]
    exact mul_le_mul_of_nonneg_left hroot.1 hscalePos.le
  · rw [hhiEq]
    exact mul_le_mul_of_nonneg_left hroot.2 hscalePos.le

theorem xEvaluation_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (c.xNumeratorBounds.lower : ℝ) ≤
        (intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ∧
      (intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ≤
        (c.xNumeratorBounds.upper : ℝ) := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  have hinput := inputBounds_of_check c hc
  have hD : 0 < intervalScale := intervalScale_pos
  exact Exact.Interval.IntervalHorner.check_sound hD shapeXCoeffs c.xNumeratorBounds c.xNumeratorSteps
    (by simpa only [xPolynomialCheck] using hchecks.2.1) hinput

theorem bEvaluation_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (c.bNumeratorBounds.lower : ℝ) ≤
        (intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ∧
      (intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ≤
        (c.bNumeratorBounds.upper : ℝ) := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  have hinput := inputBounds_of_check c hc
  have hD : 0 < intervalScale := intervalScale_pos
  exact Exact.Interval.IntervalHorner.check_sound hD shapeBCoeffs c.bNumeratorBounds c.bNumeratorSteps
    (by simpa only [bPolynomialCheck] using hchecks.2.2.1) hinput

theorem derivativeEvaluation_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (c.derivativeBounds.lower : ℝ) ≤
        (intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius ∧
      (intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius ≤
        (c.derivativeBounds.upper : ℝ) := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  have hinput := inputBounds_of_check c hc
  have hD : 0 < intervalScale := intervalScale_pos
  exact Exact.Interval.IntervalHorner.check_sound hD (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
    c.derivativeBounds c.derivativeSteps
    (by simpa only [derivativePolynomialCheck] using hchecks.2.2.2.1) hinput

noncomputable def xBoxLower : ℝ :=
  (xBoxLowerNumerator : ℝ) / xBoxLowerDenominator
noncomputable def xBoxUpper : ℝ :=
  (xBoxUpperNumerator : ℝ) / xBoxUpperDenominator
noncomputable def bBoxLower : ℝ :=
  (bBoxLowerNumerator : ℝ) / bBoxLowerDenominator
noncomputable def bBoxUpper : ℝ :=
  (bBoxUpperNumerator : ℝ) / bBoxUpperDenominator
noncomputable def rBoxLower : ℝ :=
  (rBoxLowerNumerator : ℝ) / rBoxLowerDenominator
noncomputable def rBoxUpper : ℝ :=
  (rBoxUpperNumerator : ℝ) / rBoxUpperDenominator

theorem inverseRadius_criticalBounds_of_check (c : Certificate)
    (hc : checkRoot11 c = true) :
    rBoxLower < inverseRadius ∧ inverseRadius < rBoxUpper := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  have hparts := rootInputFacts_of_check c hchecks.1
  rcases hparts.1 with ⟨hden, _, _, _, _, _, _, hrlo, hrhi⟩
  have hdenpos : 0 < c.denominator := by
    rw [hden]
    exact pow_pos (by norm_num : (0 : ℤ) < 2) 1024
  have hdenR : (0 : ℝ) < c.denominator := by exact_mod_cast hdenpos
  have hrloDen : (0 : ℝ) < rBoxLowerDenominator := by
    exact_mod_cast (by norm_num [rBoxLowerDenominator] :
      0 < rBoxLowerDenominator)
  have hrhiDen : (0 : ℝ) < rBoxUpperDenominator := by
    exact_mod_cast (by norm_num [rBoxUpperDenominator] :
      0 < rBoxUpperDenominator)
  have hbelow : rBoxLower < intervalLower c := by
    unfold rBoxLower intervalLower
    apply (div_lt_div_iff₀ hrloDen hdenR).2
    exact_mod_cast hrlo
  have habove : intervalUpper c < rBoxUpper := by
    unfold rBoxUpper intervalUpper
    apply (div_lt_div_iff₀ hdenR hrhiDen).2
    exact_mod_cast hrhi
  have hroot := rootBox_of_check c hc
  exact ⟨hbelow.trans_le hroot.1, hroot.2.trans_lt habove⟩

/-- The three exact Horner tables and strict ratio checks put the shape
expressions used by `candidateParameters` inside the same rational box as the
accepted upper-cover interface. -/
theorem criticalShapeBounds_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    xBoxLower < candidateParameters.x ∧ candidateParameters.x < xBoxUpper ∧
    bBoxLower < candidateParameters.b ∧ candidateParameters.b < bBoxUpper := by
  have hchecks : rootInputCheck c = true ∧ xPolynomialCheck c = true ∧
      bPolynomialCheck c = true ∧ derivativePolynomialCheck c = true ∧
      xRatioCheck c = true ∧ bRatioCheck c = true := by
    simpa only [checkRoot11, Bool.and_eq_true, and_assoc] using hc
  have hx := xEvaluation_of_check c hc
  have hb := bEvaluation_of_check c hc
  have hp := derivativeEvaluation_of_check c hc
  have hscale : 0 < (intervalScale : ℝ) := by
    exact_mod_cast intervalScale_pos
  have hxN : (numeratorLower c.xNumeratorBounds : ℝ) ≤
      -(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ∧
      -(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius ≤
      (numeratorUpper c.xNumeratorBounds : ℝ) := by
    constructor <;> simp only [numeratorLower, numeratorUpper, Int.cast_neg] <;>
      nlinarith [hx.1, hx.2]
  have hbN : (numeratorLower c.bNumeratorBounds : ℝ) ≤
      -(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ∧
      -(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius ≤
      (numeratorUpper c.bNumeratorBounds : ℝ) := by
    constructor <;> simp only [numeratorLower, numeratorUpper, Int.cast_neg] <;>
      nlinarith [hb.1, hb.2]
  have hxD : (denominatorLower c.derivativeBounds 1701 : ℝ) ≤
      1701 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
        (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ∧
      1701 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
        (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ≤
      (denominatorUpper c.derivativeBounds 1701 : ℝ) := by
    constructor <;> simp only [denominatorLower, denominatorUpper, Int.cast_mul,
        Int.cast_neg, Int.cast_ofNat] <;> nlinarith [hp.1, hp.2, hscale]
  have hbD : (denominatorLower c.derivativeBounds 105 : ℝ) ≤
      105 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
        (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ∧
      105 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
        (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) ≤
      (denominatorUpper c.derivativeBounds 105 : ℝ) := by
    constructor <;> simp only [denominatorLower, denominatorUpper, Int.cast_mul,
        Int.cast_neg, Int.cast_ofNat] <;> nlinarith [hp.1, hp.2, hscale]
  have hxRatio := ratioCheck_sound c.xNumeratorBounds c.derivativeBounds 1701
      xBoxLowerNumerator xBoxLowerDenominator xBoxUpperNumerator xBoxUpperDenominator
      (by simpa only [xRatioCheck] using hchecks.2.2.2.2.1) hxN hxD
      (by norm_num [xBoxLowerDenominator]) (by norm_num [xBoxUpperDenominator])
  have hbRatio := ratioCheck_sound c.bNumeratorBounds c.derivativeBounds 105
      bBoxLowerNumerator bBoxLowerDenominator bBoxUpperNumerator bBoxUpperDenominator
      (by simpa only [bRatioCheck] using hchecks.2.2.2.2.2) hbN hbD
      (by norm_num [bBoxLowerDenominator]) (by norm_num [bBoxUpperDenominator])
  have hder_ne : Exact.Interval.IntervalHorner.eval
      (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius ≠ 0 := by
    have hfacts : ratioFacts c.xNumeratorBounds c.derivativeBounds 1701
        xBoxLowerNumerator xBoxLowerDenominator xBoxUpperNumerator xBoxUpperDenominator := by
      simpa only [xRatioCheck, ratioCheck] using of_decide_eq_true hchecks.2.2.2.2.1
    have hpos : 0 < (denominatorLower c.derivativeBounds 1701 : ℝ) := by
      exact_mod_cast hfacts.2.1
    intro hz
    simp [denominatorLower] at hpos
    nlinarith [hp.2, hz, hscale]
  have hxsame :
      (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius) /
        (1701 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius)) =
      candidateParameters.x := by
    change (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius) /
        (1701 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius)) =
      Exact.Interval.IntervalHorner.eval shapeXCoeffs inverseRadius /
        (1701 * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius)
    field_simp [hscale.ne', hder_ne]
  have hbsame :
      (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius) /
        (105 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius)) =
      candidateParameters.b := by
    change (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius) /
        (105 * (-(intervalScale : ℝ) * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius)) =
      Exact.Interval.IntervalHorner.eval shapeBCoeffs inverseRadius /
        (105 * Exact.Interval.IntervalHorner.eval
          (Exact.Interval.IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius)
    field_simp [hscale.ne', hder_ne]
  constructor
  · simpa only [xBoxLower, hxsame] using hxRatio.1
  · constructor
    · simpa only [xBoxUpper, hxsame] using hxRatio.2
    · constructor
      · simpa only [bBoxLower, hbsame] using hbRatio.1
      · simpa only [bBoxUpper, hbsame] using hbRatio.2

/-- The accepted rational box already proves the positive-square-root chart
conditions. Circle-intersection denominator checks remain a separate part of
`Parameters.Regular`. -/
theorem candidateChartRange_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    0 < candidateParameters.R ∧
    0 ≤ 1 - candidateParameters.x^2 ∧
    candidateParameters.b ≠ 0 ∧
    0 ≤ 1 - candidateParameters.e^2 := by
  have hshape := criticalShapeBounds_of_check c hc
  have hroot := inverseRadius_criticalBounds_of_check c hc
  have hxlo : 0 < xBoxLower := by
    norm_num [xBoxLower, xBoxLowerNumerator, xBoxLowerDenominator]
  have hxhi : xBoxUpper < 1 := by
    norm_num [xBoxUpper, xBoxUpperNumerator, xBoxUpperDenominator]
  have hblo : 2 < bBoxLower := by
    norm_num [bBoxLower, bBoxLowerNumerator, bBoxLowerDenominator]
  have hbhi : bBoxUpper < 3 := by
    norm_num [bBoxUpper, bBoxUpperNumerator, bBoxUpperDenominator]
  have hrlo : 2 < rBoxLower := by
    norm_num [rBoxLower, rBoxLowerNumerator, rBoxLowerDenominator]
  have hrhi : rBoxUpper < 3 := by
    norm_num [rBoxUpper, rBoxUpperNumerator, rBoxUpperDenominator]
  have hx : 0 < candidateParameters.x ∧ candidateParameters.x < 1 :=
    ⟨hxlo.trans hshape.1, hshape.2.1.trans hxhi⟩
  have hb : 2 < candidateParameters.b ∧ candidateParameters.b < 3 :=
    ⟨hblo.trans hshape.2.2.1, hshape.2.2.2.trans hbhi⟩
  have hR : 2 < candidateParameters.R ∧ candidateParameters.R < 3 := by
    change 2 < inverseRadius ∧ inverseRadius < 3
    exact ⟨hrlo.trans hroot.1, hroot.2.trans hrhi⟩
  have hxprod : 0 ≤ (1 - candidateParameters.x) * (1 + candidateParameters.x) :=
    mul_nonneg (sub_nonneg.mpr hx.2.le) (by nlinarith [hx.1])
  have hbpos : 0 < 2 * candidateParameters.b :=
    mul_pos (by norm_num) (by linarith [hb.1])
  have hnumLo : -(2 * candidateParameters.b) <
      candidateParameters.R^2 - candidateParameters.b^2 - 1 := by
    have hleft : candidateParameters.b - 1 < candidateParameters.R := by
      linarith [hR.1, hb.2]
    have hright : 0 < candidateParameters.R + (candidateParameters.b - 1) := by
      linarith [hR.1, hb.1]
    have hprod : 0 < (candidateParameters.R - (candidateParameters.b - 1)) *
        (candidateParameters.R + (candidateParameters.b - 1)) :=
      mul_pos (sub_pos.mpr hleft) hright
    nlinarith [hprod]
  have hnumHi : candidateParameters.R^2 - candidateParameters.b^2 - 1 <
      2 * candidateParameters.b := by
    have hR2 : candidateParameters.R^2 < 9 := by
      have hprod := mul_pos (sub_pos.mpr hR.2) (by linarith [hR.1])
      nlinarith [hprod]
    have hb2 : 4 < candidateParameters.b^2 := by
      have hprod := mul_pos (sub_pos.mpr hb.1) (by linarith [hb.1])
      nlinarith [hprod]
    nlinarith [hR2, hb2, hb.1]
  have heLo : -1 < candidateParameters.e := by
    change -1 < (candidateParameters.R^2 - candidateParameters.b^2 - 1) /
      (2 * candidateParameters.b)
    apply (lt_div_iff₀ hbpos).2
    nlinarith [hnumLo]
  have heHi : candidateParameters.e < 1 := by
    change (candidateParameters.R^2 - candidateParameters.b^2 - 1) /
      (2 * candidateParameters.b) < 1
    apply (div_lt_iff₀ hbpos).2
    nlinarith [hnumHi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < inverseRadius
    exact inverseRadius_positive
  · nlinarith [hxprod]
  · exact ne_of_gt (lt_trans (by norm_num : (0:ℝ) < 2) hb.1)
  · have heprod : 0 ≤ (1 - candidateParameters.e) * (1 + candidateParameters.e) :=
      mul_nonneg (sub_nonneg.mpr heHi.le) (by linarith [heLo])
    nlinarith [heprod]

private theorem square_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a^2 ≤ b^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (le_trans ha hab))
  nlinarith [hp]

private theorem product_box_bounds {a x b c y d lo hi : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hlo : lo ≤ a*c ∧ lo ≤ a*d ∧ lo ≤ b*c ∧ lo ≤ b*d)
    (hhi : a*c ≤ hi ∧ a*d ≤ hi ∧ b*c ≤ hi ∧ b*d ≤ hi) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  exact ⟨Exact.Interval.IntervalHorner.rectangle_lower hx hy hlo,
    Exact.Interval.IntervalHorner.rectangle_upper hx hy hhi⟩

/-- Coarse rational enclosures for the six scalar chart values. They are
derived from the exact root/shape box and are wide enough to remain stable
under the subsequent circle-intersection formulas. -/
structure PrimaryEnclosures (z : Parameters) : Prop where
  x_bounds : (815 : ℝ)/1000 < z.x ∧ z.x < (816 : ℝ)/1000
  b_bounds : (2348 : ℝ)/1000 < z.b ∧ z.b < (2349 : ℝ)/1000
  R_bounds : (2631 : ℝ)/1000 < z.R ∧ z.R < (2632 : ℝ)/1000
  e_bounds : (8 : ℝ)/100 < z.e ∧ z.e < (9 : ℝ)/100
  y_bounds : (578 : ℝ)/1000 < z.y ∧ z.y < (580 : ℝ)/1000
  f_bounds : (995 : ℝ)/1000 < z.f ∧ z.f < (998 : ℝ)/1000

theorem primaryEnclosures_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    PrimaryEnclosures candidateParameters := by
  have hshape := criticalShapeBounds_of_check c hc
  have hroot := inverseRadius_criticalBounds_of_check c hc
  have hchart := candidateChartRange_of_check c hc
  have hxBLo : (815 : ℝ)/1000 < xBoxLower := by
    norm_num [xBoxLower, xBoxLowerNumerator, xBoxLowerDenominator]
  have hxBHi : xBoxUpper < (816 : ℝ)/1000 := by
    norm_num [xBoxUpper, xBoxUpperNumerator, xBoxUpperDenominator]
  have hbBLo : (2348 : ℝ)/1000 < bBoxLower := by
    norm_num [bBoxLower, bBoxLowerNumerator, bBoxLowerDenominator]
  have hbBHi : bBoxUpper < (2349 : ℝ)/1000 := by
    norm_num [bBoxUpper, bBoxUpperNumerator, bBoxUpperDenominator]
  have hRBLo : (2631 : ℝ)/1000 < rBoxLower := by
    norm_num [rBoxLower, rBoxLowerNumerator, rBoxLowerDenominator]
  have hRBHi : rBoxUpper < (2632 : ℝ)/1000 := by
    norm_num [rBoxUpper, rBoxUpperNumerator, rBoxUpperDenominator]
  have hx : (815 : ℝ)/1000 < candidateParameters.x ∧
      candidateParameters.x < (816 : ℝ)/1000 :=
    ⟨hxBLo.trans hshape.1, hshape.2.1.trans hxBHi⟩
  have hb : (2348 : ℝ)/1000 < candidateParameters.b ∧
      candidateParameters.b < (2349 : ℝ)/1000 :=
    ⟨hbBLo.trans hshape.2.2.1, hshape.2.2.2.trans hbBHi⟩
  have hR : (2631 : ℝ)/1000 < candidateParameters.R ∧
      candidateParameters.R < (2632 : ℝ)/1000 := by
    change (2631 : ℝ)/1000 < inverseRadius ∧ inverseRadius < (2632 : ℝ)/1000
    exact ⟨hRBLo.trans hroot.1, hroot.2.trans hRBHi⟩
  have hx2Lo : ((815 : ℝ)/1000)^2 ≤ candidateParameters.x^2 :=
    square_mono_nonneg (by norm_num) hx.1.le
  have hx2Hi : candidateParameters.x^2 ≤ ((816 : ℝ)/1000)^2 :=
    square_mono_nonneg (by linarith [hx.1]) hx.2.le
  have hb2Lo : ((2348 : ℝ)/1000)^2 ≤ candidateParameters.b^2 :=
    square_mono_nonneg (by norm_num) hb.1.le
  have hb2Hi : candidateParameters.b^2 ≤ ((2349 : ℝ)/1000)^2 :=
    square_mono_nonneg (by linarith [hb.1]) hb.2.le
  have hR2Lo : ((2631 : ℝ)/1000)^2 ≤ candidateParameters.R^2 :=
    square_mono_nonneg (by norm_num) hR.1.le
  have hR2Hi : candidateParameters.R^2 ≤ ((2632 : ℝ)/1000)^2 :=
    square_mono_nonneg (by linarith [hR.1]) hR.2.le
  have hden : 0 < 2 * candidateParameters.b :=
    mul_pos (by norm_num) (by linarith [hb.1])
  have heNumLo : (8 : ℝ)/100 * (2 * candidateParameters.b) <
      candidateParameters.R^2 - candidateParameters.b^2 - 1 := by
    nlinarith [hR2Lo, hb2Hi, hb.2]
  have heNumHi : candidateParameters.R^2 - candidateParameters.b^2 - 1 <
      (9 : ℝ)/100 * (2 * candidateParameters.b) := by
    nlinarith [hR2Hi, hb2Lo, hb.1]
  have he : (8 : ℝ)/100 < candidateParameters.e ∧
      candidateParameters.e < (9 : ℝ)/100 := by
    constructor
    · change (8 : ℝ)/100 < (candidateParameters.R^2-candidateParameters.b^2-1)/
        (2*candidateParameters.b)
      exact (lt_div_iff₀ hden).2 heNumLo
    · change (candidateParameters.R^2-candidateParameters.b^2-1)/
        (2*candidateParameters.b) < (9 : ℝ)/100
      exact (div_lt_iff₀ hden).2 heNumHi
  have hySq : candidateParameters.y^2 = 1-candidateParameters.x^2 := by
    have hs := Real.sq_sqrt hchart.2.1
    change candidateParameters.y^2 = 1-candidateParameters.x^2 at hs
    exact hs
  have heSq : candidateParameters.f^2 = 1-candidateParameters.e^2 := by
    have hs := Real.sq_sqrt hchart.2.2.2
    change candidateParameters.f^2 = 1-candidateParameters.e^2 at hs
    exact hs
  have hySqLo : ((578 : ℝ)/1000)^2 < candidateParameters.y^2 := by
    rw [hySq]
    nlinarith [hx2Hi]
  have hySqHi : candidateParameters.y^2 < ((580 : ℝ)/1000)^2 := by
    rw [hySq]
    nlinarith [hx2Lo]
  have hySqLoExpanded : ((578 : ℝ)/1000)^2 <
      (Real.sqrt (1-candidateParameters.x^2))^2 := by
    simpa only [DiskCovering.N11.Root.Parameters.y] using hySqLo
  have hySqHiExpanded : (Real.sqrt (1-candidateParameters.x^2))^2 <
      ((580 : ℝ)/1000)^2 := by
    simpa only [DiskCovering.N11.Root.Parameters.y] using hySqHi
  have hy : (578 : ℝ)/1000 < candidateParameters.y ∧
      candidateParameters.y < (580 : ℝ)/1000 := by
    constructor
    · by_contra h
      have hle : candidateParameters.y ≤ (578 : ℝ)/1000 := le_of_not_gt h
      have hsq := square_mono_nonneg (Real.sqrt_nonneg _) hle
      nlinarith [hySqLoExpanded, hsq]
    · by_contra h
      have hge : (580 : ℝ)/1000 ≤ candidateParameters.y := le_of_not_gt h
      have hsq := square_mono_nonneg (by norm_num) hge
      nlinarith [hySqHiExpanded, hsq]
  have heSqLo : ((8 : ℝ)/100)^2 ≤ candidateParameters.e^2 :=
    square_mono_nonneg (by norm_num) he.1.le
  have heSqHi : candidateParameters.e^2 ≤ ((9 : ℝ)/100)^2 :=
    square_mono_nonneg (by linarith [he.1]) he.2.le
  have hfSqLo : ((995 : ℝ)/1000)^2 < candidateParameters.f^2 := by
    rw [heSq]
    nlinarith [heSqHi]
  have hfSqHi : candidateParameters.f^2 < ((998 : ℝ)/1000)^2 := by
    rw [heSq]
    nlinarith [heSqLo]
  have hfSqLoExpanded : ((995 : ℝ)/1000)^2 <
      (Real.sqrt (1-candidateParameters.e^2))^2 := by
    simpa only [DiskCovering.N11.Root.Parameters.f] using hfSqLo
  have hfSqHiExpanded : (Real.sqrt (1-candidateParameters.e^2))^2 <
      ((998 : ℝ)/1000)^2 := by
    simpa only [DiskCovering.N11.Root.Parameters.f] using hfSqHi
  have hf : (995 : ℝ)/1000 < candidateParameters.f ∧
      candidateParameters.f < (998 : ℝ)/1000 := by
    constructor
    · by_contra h
      have hle : candidateParameters.f ≤ (995 : ℝ)/1000 := le_of_not_gt h
      have hsq := square_mono_nonneg (Real.sqrt_nonneg _) hle
      nlinarith [hfSqLoExpanded, hsq]
    · by_contra h
      have hge : (998 : ℝ)/1000 ≤ candidateParameters.f := le_of_not_gt h
      have hsq := square_mono_nonneg (by norm_num) hge
      nlinarith [hfSqHiExpanded, hsq]
  exact ⟨hx,hb,hR,he,hy,hf⟩

/-- The first circle intersection remains inside coarse rational bounds
derived from the actual root box; these bounds prepare the later `q₃.y`
branch check. -/
theorem q1AndULastBounds_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (103 : ℝ)/100 < candidateParameters.q1.1 ∧ candidateParameters.q1.1 < (110 : ℝ)/100 ∧
    (238 : ℝ)/100 < candidateParameters.q1.2 ∧ candidateParameters.q1.2 < (243 : ℝ)/100 ∧
    (51 : ℝ)/100 < candidateParameters.uLast.1 ∧ candidateParameters.uLast.1 < (60 : ℝ)/100 ∧
    (80 : ℝ)/100 < candidateParameters.uLast.2 ∧ candidateParameters.uLast.2 < (86 : ℝ)/100 := by
  let z := candidateParameters
  rcases primaryEnclosures_of_check c hc with ⟨hx,hb,hR,he,hy,hf⟩
  have hsum0 : (2428 : ℝ)/1000 ≤ z.b+z.e ∧ z.b+z.e ≤ (2439 : ℝ)/1000 := by
    constructor <;> linarith [hb.1, hb.2, he.1, he.2]
  have hdiff0 : (1612 : ℝ)/1000 ≤ z.b+z.e-z.x ∧
      z.b+z.e-z.x ≤ (1624 : ℝ)/1000 := by
    constructor <;> linarith [hx.1, hx.2, hb.1, hb.2, he.1, he.2]
  have hsum0y : (1573 : ℝ)/1000 ≤ z.f+z.y ∧ z.f+z.y ≤ (1578 : ℝ)/1000 := by
    constructor <;> linarith [hy.1, hy.2, hf.1, hf.2]
  have hxBox : (815 : ℝ)/1000 ≤ z.x ∧ z.x ≤ (816 : ℝ)/1000 :=
    ⟨hx.1.le, hx.2.le⟩
  have hsumBox : (2428 : ℝ)/1000 ≤ z.b+z.e ∧ z.b+z.e ≤ (2439 : ℝ)/1000 := hsum0
  have hxs : (1978 : ℝ)/1000 ≤ z.x*(z.b+z.e) ∧
      z.x*(z.b+z.e) ≤ (1991 : ℝ)/1000 :=
    product_box_bounds hxBox hsumBox (by norm_num) (by norm_num)
  have hfBox : (995 : ℝ)/1000 ≤ z.f ∧ z.f ≤ (998 : ℝ)/1000 :=
    ⟨hf.1.le, hf.2.le⟩
  have hyBox : (578 : ℝ)/1000 ≤ z.y ∧ z.y ≤ (580 : ℝ)/1000 :=
    ⟨hy.1.le, hy.2.le⟩
  have hfy : (575 : ℝ)/1000 ≤ z.f*z.y ∧ z.f*z.y ≤ (579 : ℝ)/1000 :=
    product_box_bounds hfBox hyBox (by norm_num) (by norm_num)
  have hR2 : ((2631 : ℝ)/1000)^2 ≤ z.R^2 ∧
      z.R^2 ≤ ((2632 : ℝ)/1000)^2 :=
    ⟨square_mono_nonneg (by norm_num) hR.1.le,
      square_mono_nonneg (by linarith [hR.1]) hR.2.le⟩
  let d0 : ℝ := circleDenominator z.R z.q0 z.uMinus
  have hd0eq : d0 = z.R^2+1-2*(z.x*(z.b+z.e)-z.f*z.y) := by
    simp [d0, circleDenominator, DiskCovering.N11.Root.Parameters.q0, DiskCovering.N11.Root.Parameters.uMinus, dot]
    ring
  have hd0 : (509 : ℝ)/100 < d0 ∧ d0 < (513 : ℝ)/100 := by
    constructor <;> rw [hd0eq] <;> nlinarith [hR2.1, hR2.2, hxs.1, hxs.2, hfy.1, hfy.2]
  let k0 : ℝ := (z.R^2-1)/d0
  have hk0 : (115 : ℝ)/100 < k0 ∧ k0 < (117 : ℝ)/100 := by
    have hn : (592 : ℝ)/100 < z.R^2-1 ∧ z.R^2-1 < (593 : ℝ)/100 := by
      constructor <;> nlinarith [hR2.1, hR2.2]
    constructor
    · change (115 : ℝ)/100 < (z.R^2-1)/d0
      apply (lt_div_iff₀ (by linarith [hd0.1])).2
      nlinarith [hn.1, hd0.2]
    · change (z.R^2-1)/d0 < (117 : ℝ)/100
      apply (div_lt_iff₀ (by linarith [hd0.1])).2
      nlinarith [hn.2, hd0.1]
  have hq1xEq : z.q1.1 = k0*(z.b+z.e-z.x)-z.x := by
    simp [DiskCovering.N11.Root.Parameters.q1, Geometry.Circle.otherCirclePoint, vsub, vsmul,
      DiskCovering.N11.Root.Parameters.q0, DiskCovering.N11.Root.Parameters.uMinus, k0, d0]
  have hq1yEq : z.q1.2 = k0*(z.f+z.y)+z.y := by
    simp [DiskCovering.N11.Root.Parameters.q1, Geometry.Circle.otherCirclePoint, vsub, vsmul,
      DiskCovering.N11.Root.Parameters.q0, DiskCovering.N11.Root.Parameters.uMinus, k0, d0]
  have hk0Box : (115 : ℝ)/100 ≤ k0 ∧ k0 ≤ (117 : ℝ)/100 :=
    ⟨hk0.1.le, hk0.2.le⟩
  have hdiff0Box : (1612 : ℝ)/1000 ≤ z.b+z.e-z.x ∧
      z.b+z.e-z.x ≤ (1624 : ℝ)/1000 := hdiff0
  have hq1xProd : (185 : ℝ)/100 ≤ k0*(z.b+z.e-z.x) ∧
      k0*(z.b+z.e-z.x) ≤ (191 : ℝ)/100 :=
    product_box_bounds hk0Box hdiff0Box (by norm_num) (by norm_num)
  have hq1x : (103 : ℝ)/100 < z.q1.1 ∧ z.q1.1 < (110 : ℝ)/100 := by
    rw [hq1xEq]
    constructor <;> nlinarith [hq1xProd.1, hq1xProd.2, hx.1, hx.2]
  have hq1yProd : (1808 : ℝ)/1000 ≤ k0*(z.f+z.y) ∧
      k0*(z.f+z.y) ≤ (1847 : ℝ)/1000 :=
    product_box_bounds hk0Box hsum0y (by norm_num) (by norm_num)
  have hq1y : (238 : ℝ)/100 < z.q1.2 ∧ z.q1.2 < (243 : ℝ)/100 := by
    rw [hq1yEq]
    constructor <;> nlinarith [hq1yProd.1, hq1yProd.2, hy.1, hy.2]
  have hlastxEq : z.uLast.1 = (z.b+z.e-z.x)-z.q1.1 := by
    simp [DiskCovering.N11.Root.Parameters.uLast, DiskCovering.N11.Root.Parameters.h, DiskCovering.N11.Root.Parameters.c3, vsub,
      DiskCovering.N11.Root.Parameters.q0, DiskCovering.N11.Root.Parameters.uMinus]
  have hlastyEq : z.uLast.2 = z.q1.2-(z.f+z.y) := by
    simp [DiskCovering.N11.Root.Parameters.uLast, DiskCovering.N11.Root.Parameters.d, DiskCovering.N11.Root.Parameters.c3, vsub,
      DiskCovering.N11.Root.Parameters.q0, DiskCovering.N11.Root.Parameters.uMinus]
  have hlastx : (51 : ℝ)/100 < z.uLast.1 ∧ z.uLast.1 < (60 : ℝ)/100 := by
    rw [hlastxEq]
    constructor <;> nlinarith [hdiff0.1, hdiff0.2, hq1x.1, hq1x.2]
  have hlasty : (80 : ℝ)/100 < z.uLast.2 ∧ z.uLast.2 < (86 : ℝ)/100 := by
    rw [hlastyEq]
    constructor <;> nlinarith [hq1y.1, hq1y.2, hsum0y.1, hsum0y.2]
  exact ⟨hq1x.1,hq1x.2,hq1y.1,hq1y.2,hlastx.1,hlastx.2,hlasty.1,hlasty.2⟩

theorem q2AndD2Bounds_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (-46 : ℝ)/100 < candidateParameters.q2.1 ∧ candidateParameters.q2.1 < (-30 : ℝ)/100 ∧
    (244 : ℝ)/100 < candidateParameters.q2.2 ∧ candidateParameters.q2.2 < (276 : ℝ)/100 ∧
    (340 : ℝ)/100 < circleDenominator candidateParameters.R candidateParameters.q2
      candidateParameters.uLast ∧
    circleDenominator candidateParameters.R candidateParameters.q2 candidateParameters.uLast <
      (470 : ℝ)/100 := by
  let z := candidateParameters
  rcases primaryEnclosures_of_check c hc with ⟨hx,hb,hR,he,hy,hf⟩
  rcases q1AndULastBounds_of_check c hc with
    ⟨hq1xLo,hq1xHi,hq1yLo,hq1yHi,huLastXLo,huLastXHi,huLastYLo,huLastYHi⟩
  have hR2 : ((2631 : ℝ)/1000)^2 ≤ z.R^2 ∧
      z.R^2 ≤ ((2632 : ℝ)/1000)^2 :=
    ⟨square_mono_nonneg (by norm_num) hR.1.le,
      square_mono_nonneg (by linarith [hR.1]) hR.2.le⟩
  have hq1xBox : (103 : ℝ)/100 ≤ z.q1.1 ∧ z.q1.1 ≤ (110 : ℝ)/100 :=
    ⟨hq1xLo.le,hq1xHi.le⟩
  have hxBox : (815 : ℝ)/1000 ≤ z.x ∧ z.x ≤ (816 : ℝ)/1000 :=
    ⟨hx.1.le,hx.2.le⟩
  have hq1xX : (839 : ℝ)/1000 ≤ z.q1.1*z.x ∧
      z.q1.1*z.x ≤ (898 : ℝ)/1000 :=
    product_box_bounds hq1xBox hxBox (by norm_num) (by norm_num)
  have hq1yBox : (238 : ℝ)/100 ≤ z.q1.2 ∧ z.q1.2 ≤ (243 : ℝ)/100 :=
    ⟨hq1yLo.le,hq1yHi.le⟩
  have hyBox : (578 : ℝ)/1000 ≤ z.y ∧ z.y ≤ (580 : ℝ)/1000 :=
    ⟨hy.1.le,hy.2.le⟩
  have hq1yY : (1375 : ℝ)/1000 ≤ z.q1.2*z.y ∧
      z.q1.2*z.y ≤ (1410 : ℝ)/1000 :=
    product_box_bounds hq1yBox hyBox (by norm_num) (by norm_num)
  have hdot1 : (2214 : ℝ)/1000 ≤ z.q1.1*z.x+z.q1.2*z.y ∧
      z.q1.1*z.x+z.q1.2*z.y ≤ (2308 : ℝ)/1000 := by
    constructor <;> linarith [hq1xX.1,hq1xX.2,hq1yY.1,hq1yY.2]
  let d1 : ℝ := circleDenominator z.R z.q1 z.uPlus
  have hd1eq : d1 = z.R^2+1-2*(z.q1.1*z.x+z.q1.2*z.y) := by
    simp [d1,circleDenominator,DiskCovering.N11.Root.Parameters.uPlus,dot]
  have hd1 : (330 : ℝ)/100 < d1 ∧ d1 < (351 : ℝ)/100 := by
    constructor <;> rw [hd1eq] <;> nlinarith [hR2.1,hR2.2,hdot1.1,hdot1.2]
  have hnum : (592 : ℝ)/100 < z.R^2-1 ∧ z.R^2-1 < (593 : ℝ)/100 := by
    constructor <;> nlinarith [hR2.1,hR2.2]
  let k1 : ℝ := (z.R^2-1)/d1
  have hk1 : (168 : ℝ)/100 < k1 ∧ k1 < (180 : ℝ)/100 := by
    constructor
    · change (168 : ℝ)/100 < (z.R^2-1)/d1
      apply (lt_div_iff₀ (by linarith [hd1.1])).2
      nlinarith [hnum.1,hd1.2]
    · change (z.R^2-1)/d1 < (180 : ℝ)/100
      apply (div_lt_iff₀ (by linarith [hd1.1])).2
      nlinarith [hnum.2,hd1.1]
  have hq2xEq : z.q2.1 = k1*(z.q1.1-z.x)-z.x := by
    simp [DiskCovering.N11.Root.Parameters.q2,Geometry.Circle.otherCirclePoint,vsub,vsmul,
      DiskCovering.N11.Root.Parameters.uPlus,k1,d1]
  have hq2yEq : z.q2.2 = k1*(z.q1.2-z.y)-z.y := by
    simp [DiskCovering.N11.Root.Parameters.q2,Geometry.Circle.otherCirclePoint,vsub,vsmul,
      DiskCovering.N11.Root.Parameters.uPlus,k1,d1]
  have hk1Box : (168 : ℝ)/100 ≤ k1 ∧ k1 ≤ (180 : ℝ)/100 :=
    ⟨hk1.1.le,hk1.2.le⟩
  have hdx : (214 : ℝ)/1000 ≤ z.q1.1-z.x ∧
      z.q1.1-z.x ≤ (285 : ℝ)/1000 := by
    constructor <;> linarith [hq1xLo,hq1xHi,hx.1,hx.2]
  have hq2xP : (359 : ℝ)/1000 ≤ k1*(z.q1.1-z.x) ∧
      k1*(z.q1.1-z.x) ≤ (514 : ℝ)/1000 :=
    product_box_bounds hk1Box hdx (by norm_num) (by norm_num)
  have hq2x : (-46 : ℝ)/100 < z.q2.1 ∧ z.q2.1 < (-30 : ℝ)/100 := by
    rw [hq2xEq]
    constructor <;> nlinarith [hq2xP.1,hq2xP.2,hx.1,hx.2]
  have hdy : (180 : ℝ)/100 ≤ z.q1.2-z.y ∧
      z.q1.2-z.y ≤ (1852 : ℝ)/1000 := by
    constructor <;> linarith [hq1yLo,hq1yHi,hy.1,hy.2]
  have hq2yP : (302 : ℝ)/100 ≤ k1*(z.q1.2-z.y) ∧
      k1*(z.q1.2-z.y) ≤ (3334 : ℝ)/1000 :=
    product_box_bounds hk1Box hdy (by norm_num) (by norm_num)
  have hq2y : (244 : ℝ)/100 < z.q2.2 ∧ z.q2.2 < (276 : ℝ)/100 := by
    rw [hq2yEq]
    constructor <;> nlinarith [hq2yP.1,hq2yP.2,hy.1,hy.2]
  have hq2xBox : (-46 : ℝ)/100 ≤ z.q2.1 ∧ z.q2.1 ≤ (-30 : ℝ)/100 :=
    ⟨hq2x.1.le,hq2x.2.le⟩
  have huLastXBox : (51 : ℝ)/100 ≤ z.uLast.1 ∧ z.uLast.1 ≤ (60 : ℝ)/100 :=
    ⟨huLastXLo.le,huLastXHi.le⟩
  have hq2xLast : (-28 : ℝ)/100 ≤ z.q2.1*z.uLast.1 ∧
      z.q2.1*z.uLast.1 ≤ (-15 : ℝ)/100 :=
    product_box_bounds hq2xBox huLastXBox (by norm_num) (by norm_num)
  have hq2yBox : (244 : ℝ)/100 ≤ z.q2.2 ∧ z.q2.2 ≤ (276 : ℝ)/100 :=
    ⟨hq2y.1.le,hq2y.2.le⟩
  have huLastYBox : (80 : ℝ)/100 ≤ z.uLast.2 ∧ z.uLast.2 ≤ (86 : ℝ)/100 :=
    ⟨huLastYLo.le,huLastYHi.le⟩
  have hq2yLast : (195 : ℝ)/100 ≤ z.q2.2*z.uLast.2 ∧
      z.q2.2*z.uLast.2 ≤ (238 : ℝ)/100 :=
    product_box_bounds hq2yBox huLastYBox (by norm_num) (by norm_num)
  have hdot2 : (167 : ℝ)/100 ≤ z.q2.1*z.uLast.1+z.q2.2*z.uLast.2 ∧
      z.q2.1*z.uLast.1+z.q2.2*z.uLast.2 ≤ (223 : ℝ)/100 := by
    constructor <;> linarith [hq2xLast.1,hq2xLast.2,hq2yLast.1,hq2yLast.2]
  let d2 : ℝ := circleDenominator z.R z.q2 z.uLast
  have hd2eq : d2 = z.R^2+1-2*(z.q2.1*z.uLast.1+z.q2.2*z.uLast.2) := by
    simp [d2,circleDenominator,dot]
  have hd2 : (340 : ℝ)/100 < d2 ∧ d2 < (470 : ℝ)/100 := by
    constructor <;> rw [hd2eq] <;> nlinarith [hR2.1,hR2.2,hdot2.1,hdot2.2]
  exact ⟨hq2x.1,hq2x.2,hq2y.1,hq2y.2,hd2.1,hd2.2⟩

theorem q3HeightPositive_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    (11 : ℝ)/10 < candidateParameters.q3.2 := by
  let z := candidateParameters
  rcases primaryEnclosures_of_check c hc with ⟨_,_,hR,_,hy,_⟩
  rcases q1AndULastBounds_of_check c hc with
    ⟨_,_,_,_,_,_,huLastYLo,huLastYHi⟩
  rcases q2AndD2Bounds_of_check c hc with
    ⟨_,_,hq2yLo,hq2yHi,hd2Lo,hd2Hi⟩
  have hR2 : ((2631 : ℝ)/1000)^2 ≤ z.R^2 ∧
      z.R^2 ≤ ((2632 : ℝ)/1000)^2 :=
    ⟨square_mono_nonneg (by norm_num) hR.1.le,
      square_mono_nonneg (by linarith [hR.1]) hR.2.le⟩
  have hnum : (592 : ℝ)/100 < z.R^2-1 ∧ z.R^2-1 < (593 : ℝ)/100 := by
    constructor <;> nlinarith [hR2.1,hR2.2]
  let d2 : ℝ := circleDenominator z.R z.q2 z.uLast
  let k2 : ℝ := (z.R^2-1)/d2
  have hk2 : (125 : ℝ)/100 < k2 ∧ k2 < (175 : ℝ)/100 := by
    constructor
    · change (125 : ℝ)/100 < (z.R^2-1)/d2
      apply (lt_div_iff₀ (by linarith [hd2Lo])).2
      nlinarith [hnum.1,hd2Hi]
    · change (z.R^2-1)/d2 < (175 : ℝ)/100
      apply (div_lt_iff₀ (by linarith [hd2Lo])).2
      nlinarith [hnum.2,hd2Lo]
  have hk2Box : (125 : ℝ)/100 ≤ k2 ∧ k2 ≤ (175 : ℝ)/100 :=
    ⟨hk2.1.le,hk2.2.le⟩
  have hdiff : (158 : ℝ)/100 ≤ z.q2.2-z.uLast.2 ∧
      z.q2.2-z.uLast.2 ≤ (196 : ℝ)/100 := by
    constructor <;> linarith [hq2yLo,hq2yHi,huLastYLo,huLastYHi]
  have hprod : (197 : ℝ)/100 ≤ k2*(z.q2.2-z.uLast.2) ∧
      k2*(z.q2.2-z.uLast.2) ≤ (344 : ℝ)/100 :=
    product_box_bounds hk2Box hdiff (by norm_num) (by norm_num)
  have hq3yEq : z.q3.2 = k2*(z.q2.2-z.uLast.2)-z.uLast.2 := by
    simp [DiskCovering.N11.Root.Parameters.q3,Geometry.Circle.otherCirclePoint,vsub,vsmul,k2,d2]
  rw [hq3yEq]
  nlinarith [hprod.1,huLastYHi]

theorem firstCircleDenominator_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    circleDenominator candidateParameters.R candidateParameters.q0
      candidateParameters.uMinus ≠ 0 := by
  have hshape := criticalShapeBounds_of_check c hc
  have hroot := inverseRadius_criticalBounds_of_check c hc
  have hchart := candidateChartRange_of_check c hc
  have hxUpper : candidateParameters.x < (82 : ℝ) / 100 :=
    hshape.2.1.trans (by norm_num [xBoxUpper, xBoxUpperNumerator, xBoxUpperDenominator])
  have hbBoxLower : (234 : ℝ) / 100 < bBoxLower := by
    norm_num [bBoxLower, bBoxLowerNumerator, bBoxLowerDenominator]
  have hbLower : (234 : ℝ) / 100 < candidateParameters.b :=
    hbBoxLower.trans hshape.2.2.1
  have hbUpper : candidateParameters.b < (235 : ℝ) / 100 :=
    hshape.2.2.2.trans (by norm_num [bBoxUpper, bBoxUpperNumerator, bBoxUpperDenominator])
  have hRLower : (263 : ℝ) / 100 < candidateParameters.R := by
    change (263 : ℝ) / 100 < inverseRadius
    have hRBoxLower : (263 : ℝ) / 100 < rBoxLower := by
      norm_num [rBoxLower, rBoxLowerNumerator, rBoxLowerDenominator]
    exact hRBoxLower.trans hroot.1
  have hRUpper : candidateParameters.R < (264 : ℝ) / 100 := by
    change inverseRadius < (264 : ℝ) / 100
    have hRBoxUpper : rBoxUpper < (264 : ℝ) / 100 := by
      norm_num [rBoxUpper, rBoxUpperNumerator, rBoxUpperDenominator]
    exact hroot.2.trans hRBoxUpper
  have hR2Lower : ((263 : ℝ) / 100)^2 < candidateParameters.R^2 := by
    have hp := mul_pos (sub_pos.mpr hRLower)
      (show 0 < candidateParameters.R + (263 : ℝ) / 100 by linarith [hRLower])
    nlinarith [hp]
  have hR2Upper : candidateParameters.R^2 < ((264 : ℝ) / 100)^2 := by
    have hp := mul_pos (sub_pos.mpr hRUpper)
      (show 0 < (264 : ℝ) / 100 + candidateParameters.R by linarith [hRLower])
    nlinarith [hp]
  have hb2Lower : ((234 : ℝ) / 100)^2 < candidateParameters.b^2 := by
    have hp := mul_pos (sub_pos.mpr hbLower)
      (show 0 < candidateParameters.b + (234 : ℝ) / 100 by linarith [hbLower])
    nlinarith [hp]
  have heUpper : candidateParameters.e < (11 : ℝ) / 100 := by
    have hnum : candidateParameters.R^2 - candidateParameters.b^2 - 1 <
        (11 : ℝ) / 100 * (2 * candidateParameters.b) := by
      nlinarith [hR2Upper, hb2Lower, hbLower]
    have hden : 0 < 2 * candidateParameters.b :=
      mul_pos (by norm_num) (by linarith [hbLower])
    change (candidateParameters.R^2 - candidateParameters.b^2 - 1) /
      (2 * candidateParameters.b) < (11 : ℝ) / 100
    exact (div_lt_iff₀ hden).2 hnum
  have heLower : -1 ≤ candidateParameters.e := by
    by_contra h
    have he : candidateParameters.e < -1 := lt_of_not_ge h
    nlinarith [hchart.2.2.2, sq_nonneg (candidateParameters.e + 1)]
  have hsumLower : 0 < candidateParameters.b + candidateParameters.e := by
    linarith [hbLower, heLower]
  have hsumUpper : candidateParameters.b + candidateParameters.e < (246 : ℝ) / 100 :=
    by linarith [hbUpper, heUpper]
  have hprod : candidateParameters.x * (candidateParameters.b + candidateParameters.e) <
      ((82 : ℝ) / 100) * ((246 : ℝ) / 100) := by
    calc
      candidateParameters.x * (candidateParameters.b + candidateParameters.e) <
          ((82 : ℝ) / 100) * (candidateParameters.b + candidateParameters.e) :=
        mul_lt_mul_of_pos_right hxUpper hsumLower
      _ < ((82 : ℝ) / 100) * ((246 : ℝ) / 100) :=
        mul_lt_mul_of_pos_left hsumUpper (by norm_num)
  have hfy : 0 ≤ candidateParameters.f * candidateParameters.y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hden : 0 < circleDenominator candidateParameters.R candidateParameters.q0
      candidateParameters.uMinus := by
    simp only [circleDenominator, DiskCovering.N11.Root.Parameters.q0, DiskCovering.N11.Root.Parameters.uMinus, dot]
    nlinarith [hR2Lower, hprod, hfy]
  exact ne_of_gt hden

theorem laterCircleDenominators_of_check (c : Certificate) (hc : checkRoot11 c = true) :
    circleDenominator candidateParameters.R candidateParameters.q1 candidateParameters.uPlus ≠ 0 ∧
    circleDenominator candidateParameters.R candidateParameters.q2 candidateParameters.uLast ≠ 0 := by
  let z := candidateParameters
  have hchart := candidateChartRange_of_check c hc
  have hD0 := firstCircleDenominator_of_check c hc
  have hySq : z.y^2 = 1 - z.x^2 := by
    have h := Real.sq_sqrt hchart.2.1
    change z.y^2 = 1-z.x^2 at h
    exact h
  have hfSq : z.f^2 = 1 - z.e^2 := by
    have h := Real.sq_sqrt hchart.2.2.2
    change z.f^2 = 1-z.e^2 at h
    exact h
  have heMul : z.e*(2*z.b) = z.R^2-z.b^2-1 := by
    dsimp [DiskCovering.N11.Root.Parameters.e]
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hchart.2.2.1)
  have hq0 : sqNorm z.q0 = z.R^2 := by
    dsimp [DiskCovering.N11.Root.Parameters.q0, sqNorm]
    nlinarith [hfSq, heMul]
  have huMinus : sqNorm z.uMinus = 1 := by
    dsimp [DiskCovering.N11.Root.Parameters.uMinus, sqNorm]
    nlinarith [hySq]
  have huPlus : sqNorm z.uPlus = 1 := by
    dsimp [DiskCovering.N11.Root.Parameters.uPlus, sqNorm]
    nlinarith [hySq]
  have hroot := inverseRadius_criticalBounds_of_check c hc
  have hRgt2 : 2 < z.R := by
    have hbox : 2 < rBoxLower := by
      norm_num [rBoxLower, rBoxLowerNumerator, rBoxLowerDenominator]
    change 2 < inverseRadius
    exact hbox.trans hroot.1
  have hq1Facts := otherCirclePoint_incidence hq0 huMinus (by simpa [z] using hD0)
  have hq1Outer : sqNorm z.q1 = z.R^2 := by
    simpa [DiskCovering.N11.Root.Parameters.q1, z] using hq1Facts.1
  have hq1Contact : sqDist z.q1 z.c3 = 1 := by
    simpa [DiskCovering.N11.Root.Parameters.q1, DiskCovering.N11.Root.Parameters.c3, z] using hq1Facts.2
  have huLast : sqNorm z.uLast = 1 := by
    have hcontact :
        (z.q1.1 - (z.q0.1-z.uMinus.1))^2 +
          (z.q1.2 - (z.q0.2-z.uMinus.2))^2 = 1 := by
      simpa [sqDist, DiskCovering.N11.Root.Parameters.c3, vsub, sqNorm] using hq1Contact
    change (z.c3.1-z.q1.1)^2 + (z.q1.2-z.c3.2)^2 = 1
    simp only [DiskCovering.N11.Root.Parameters.c3, vsub]
    nlinarith [hcontact]
  have hq1_ne : z.q1 ≠ z.uPlus := by
    intro heq
    have hnorm : sqNorm z.q1 = sqNorm z.uPlus := congrArg sqNorm heq
    rw [hq1Outer, huPlus] at hnorm
    nlinarith [hRgt2]
  have hD1eq : circleDenominator z.R z.q1 z.uPlus = sqDist z.q1 z.uPlus := by
    calc
      circleDenominator z.R z.q1 z.uPlus =
          z.R^2 + 1 - 2 * dot z.q1 z.uPlus := rfl
      _ = sqNorm z.q1 + sqNorm z.uPlus - 2 * dot z.q1 z.uPlus := by
        rw [hq1Outer, huPlus]
      _ = sqDist z.q1 z.uPlus := (sqDist_eq z.q1 z.uPlus).symm
  have hD1pos : 0 < circleDenominator z.R z.q1 z.uPlus := by
    rw [hD1eq]
    exact sqDist_pos hq1_ne
  have hD1 : circleDenominator z.R z.q1 z.uPlus ≠ 0 := ne_of_gt hD1pos
  have hq2Facts := otherCirclePoint_incidence hq1Outer huPlus hD1
  have hq2Outer : sqNorm z.q2 = z.R^2 := by
    simpa [DiskCovering.N11.Root.Parameters.q2, z] using hq2Facts.1
  have hq2_ne : z.q2 ≠ z.uLast := by
    intro heq
    have hnorm : sqNorm z.q2 = sqNorm z.uLast := congrArg sqNorm heq
    rw [hq2Outer, huLast] at hnorm
    nlinarith [hRgt2]
  have hD2eq : circleDenominator z.R z.q2 z.uLast = sqDist z.q2 z.uLast := by
    calc
      circleDenominator z.R z.q2 z.uLast =
          z.R^2 + 1 - 2 * dot z.q2 z.uLast := rfl
      _ = sqNorm z.q2 + sqNorm z.uLast - 2 * dot z.q2 z.uLast := by
        rw [hq2Outer, huLast]
      _ = sqDist z.q2 z.uLast := (sqDist_eq z.q2 z.uLast).symm
  have hD2pos : 0 < circleDenominator z.R z.q2 z.uLast := by
    rw [hD2eq]
    exact sqDist_pos hq2_ne
  exact ⟨hD1, ne_of_gt hD2pos⟩

theorem candidateParameters_regular_of_check (c : Certificate)
    (hc : checkRoot11 c = true) : candidateParameters.Regular := by
  have hchart := candidateChartRange_of_check c hc
  have hD0 := firstCircleDenominator_of_check c hc
  have hD12 := laterCircleDenominators_of_check c hc
  have hq3y := q3HeightPositive_of_check c hc
  exact ⟨hchart.1,hchart.2.1,hchart.2.2.1,hchart.2.2.2,
    hD0,hD12.1,hD12.2,ne_of_gt (by linarith [hq3y])⟩


end DiskCovering.N11.Root.RootCertificate11
