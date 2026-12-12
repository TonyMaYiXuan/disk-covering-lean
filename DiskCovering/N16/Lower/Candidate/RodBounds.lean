module

public import DiskCovering.N16.Lower.Candidate.FullAngleInterface
meta import DiskCovering.N16.Lower.Candidate.FullAngleInterface
public import DiskCovering.N16.Lower.Candidate.QuinticScalarPolar
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarPolar
public import DiskCovering.N16.Lower.Candidate.QuinticScalarResponseBridge
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarResponseBridge
public import DiskCovering.N16.Lower.Candidate.QuinticScalarBoundExtraction
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarBoundExtraction
public import DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding
public import DiskCovering.N16.Lower.Candidate.QuinticTableError
meta import DiskCovering.N16.Lower.Candidate.QuinticTableError
public import DiskCovering.N16.Lower.Candidate.QuinticScalarFourierSemantics
meta import DiskCovering.N16.Lower.Candidate.QuinticScalarFourierSemantics

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.RodBounds

open DiskCovering.N16.Root

noncomputable section

open scoped BigOperators
open Energy.Simplex.QuinticSimplex
open Exact.Matrix.FiniteMatrixCertificate

open DiskCovering.N16.Lower.Candidate.Extension
open DiskCovering.N16.Lower.Candidate.Input
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency
open DiskCovering.N16.Lower.Candidate.QuinticScalarFourierSemantics
open DiskCovering.N16.Lower.Candidate.QuinticScalarBinding
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableSemantics
open DiskCovering.N16.Lower.Candidate.QuinticTableError
open DiskCovering.N16.Lower.Candidate.QuinticTableEnvelope
open DiskCovering.N16.Lower.Candidate.QuinticScalarMaskFacts
open DiskCovering.N16.Lower.Candidate.QuinticScalarPolar
open DiskCovering.N16.Lower.Candidate.QuinticScalarResponseBridge
open DiskCovering.N16.Lower.Candidate.QuinticScalarBoundExtraction
open DiskCovering.N16.Lower.Candidate.QuinticScalarCoefficientBinding
open DiskCovering.N16.Lower.Candidate.QuinticScalarFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding
open Exact.Interval.RationalTrig

abbrev ScalarIndex := Fin 67
abbrev AnchorIndex := Fin 12
abbrev TupleIndex := Fin 5

def scalarParitySign (m : ScalarIndex) : ℚ :=
  if (scalarTailMin m + scalarTailMax m) % 2 = 0 then 1 else -1

def scalarVertex (m : ScalarIndex) (i : AnchorIndex) : ℝ :=
  DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarTailCenter m : ℝ) - (scalarTail m i : ℝ))

def scalarVertexRadius (m : ScalarIndex) : ℝ :=
  DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarModes m).radius.val : ℝ) / 2

def scalarAmplitude (e : Fin 54) (m : ScalarIndex) : ℝ :=
  (scalarModeCoefficient e (scalarPair m) : ℝ) * (scalarParitySign m : ℝ)

def scalarCoefficientErrorRat (e : Fin 54) (m : ScalarIndex) : ℚ :=
  1/10^9 + |scalarModeCoefficient e (scalarPair m)| * radianError

def scalarRoundingDeltaRat (e : Fin 54) (m : ScalarIndex) : ℚ :=
  4 * scalarCoefficientErrorRat e m +
    2 * |scalarModeCoefficient e (scalarPair m)| *
      (tableRoundSlack + (1/10^15 : ℚ))

theorem scalar_simplexSurplus_pos : 0 < DiskCovering.N16.Lower.Candidate.simplexSurplus := by
  dsimp [DiskCovering.N16.Lower.Candidate.simplexSurplus, DiskCovering.N16.Lower.Candidate.Input.cap]
  have hpi := Real.pi_lt_d20
  nlinarith

def scalarRemainderCheck : Bool :=
  allFin (fun p : ScalarIndex × Fin 54 => decide
    (|scalarModeCoefficient p.2 (scalarPair p.1)| *
      (surplusUpper * (scalarModes p.1).radius.val / 2)^6 / 720 ≤
        scalarRemainder p.1 p.2))

theorem scalarRemainderCheck_true : scalarRemainderCheck = true := by
  native_decide

theorem scalar_remainder_bound (m : ScalarIndex) (e : Fin 54) :
    |scalarAmplitude e m| * (scalarVertexRadius m)^6 / 720 ≤
      (scalarRemainder m e : ℝ) := by
  have hcheck : allFin (fun p : ScalarIndex × Fin 54 =>
      |scalarModeCoefficient p.2 (scalarPair p.1)| *
        (surplusUpper * (scalarModes p.1).radius.val / 2)^6 / 720 ≤
          scalarRemainder p.1 p.2) = true := by
    simpa [scalarRemainderCheck, decide_eq_true_eq] using scalarRemainderCheck_true
  have h := (allFin_eq_true_iff (P := fun p : ScalarIndex × Fin 54 =>
      |scalarModeCoefficient p.2 (scalarPair p.1)| *
        (surplusUpper * (scalarModes p.1).radius.val / 2)^6 / 720 ≤
          scalarRemainder p.1 p.2)).mp hcheck (m, e)
  have hsurplus := surplus_bounds.2
  have hrad : 0 ≤ ((scalarModes m).radius.val : ℝ) := Nat.cast_nonneg _
  have hR : 0 ≤ scalarVertexRadius m := by
    unfold scalarVertexRadius
    exact div_nonneg (mul_nonneg (le_of_lt (scalar_simplexSurplus_pos)) hrad) (by norm_num)
  have hRupper : scalarVertexRadius m ≤
      (surplusUpper : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 := by
    unfold scalarVertexRadius
    calc
      DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarModes m).radius.val : ℝ) / 2 =
          DiskCovering.N16.Lower.Candidate.simplexSurplus *
            (((scalarModes m).radius.val : ℝ) / 2) := by ring
      _ ≤ (surplusUpper : ℝ) * (((scalarModes m).radius.val : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsurplus (div_nonneg hrad (by norm_num))
      _ = (surplusUpper : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 := by ring
  have hpow : (scalarVertexRadius m)^6 ≤
      ((surplusUpper : ℝ) * ((scalarModes m).radius.val : ℝ) / 2)^6 :=
    pow_le_pow_left₀ hR hRupper 6
  have hcoef : 0 ≤ |scalarAmplitude e m| := abs_nonneg _
  have hscale := mul_le_mul_of_nonneg_left hpow hcoef
  have hden : 0 ≤ (720 : ℝ) := by norm_num
  have hcast : |scalarAmplitude e m| =
      ((|scalarModeCoefficient e (scalarPair m)| : ℚ) : ℝ) := by
    simp [scalarAmplitude, abs_mul, scalarParitySign]
    split <;> norm_num
  rw [hcast]
  have hq :
      ((|scalarModeCoefficient e (scalarPair m)| : ℚ) : ℝ) *
        (((surplusUpper * (scalarModes m).radius.val / 2 : ℚ) : ℚ) : ℝ)^6 / 720 ≤
          (scalarRemainder m e : ℝ) := by
    exact_mod_cast h
  have hRcast :
      (((surplusUpper * (scalarModes m).radius.val / 2 : ℚ) : ℚ) : ℝ) =
        (surplusUpper : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 := by
    push_cast
    ring
  rw [hRcast] at hq
  have hscale' := hscale
  rw [hcast] at hscale'
  exact (div_le_div_of_nonneg_right hscale' hden).trans hq

theorem scalar_vertex_sign (m : ScalarIndex) (i : AnchorIndex) :
    scalarVertex m i = (scalarSign m i : ℝ) * scalarVertexRadius m := by
  have hmeta := (scalar_frequency_metadata m).2.2.2 i
  have hmetaR :
      2 * ((scalarTailCenter m : ℝ) - (scalarTail m i : ℝ)) =
        (scalarSign m i : ℝ) * ((scalarModes m).radius.val : ℝ) := by
    exact_mod_cast hmeta
  unfold scalarVertex scalarVertexRadius
  calc
    DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarTailCenter m : ℝ) - (scalarTail m i : ℝ)) =
        DiskCovering.N16.Lower.Candidate.simplexSurplus *
          (2 * ((scalarTailCenter m : ℝ) - (scalarTail m i : ℝ)) / 2) := by ring
    _ = DiskCovering.N16.Lower.Candidate.simplexSurplus *
          ((scalarSign m i : ℝ) * ((scalarModes m).radius.val : ℝ) / 2) := by
            rw [hmetaR]
    _ = (scalarSign m i : ℝ) *
          (DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarModes m).radius.val : ℝ) / 2) := by ring

theorem scalar_phase_affine (m : ScalarIndex) (θ : DiskCovering.N16.Lower.Candidate.Angle)
    (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ) :
    scalarPhase m θ =
      (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
          ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * (i.val : ℝ) -
        DiskCovering.N16.Lower.Candidate.simplexSurplus * (scalarTailCenter m : ℝ) +
        ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * scalarVertex m i := by
  have hzero := hθ.1
  have hsum := (scalar_frequency_metadata m).1
  have hrecon := fun i => DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics.angle_reconstruction θ hzero i
  have hswap :
      (∑ j : AnchorIndex, (scalarFrequency m j : ℝ) *
        (∑ i : AnchorIndex, if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) =
      ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * (scalarTail m i : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [scalarTail, Finset.mul_sum, mul_ite, ite_mul, mul_comm]
  have hscaled :
      (∑ j : AnchorIndex, (scalarFrequency m j : ℝ) *
        (DiskCovering.N16.Lower.Candidate.simplexSurplus *
          ∑ i : AnchorIndex, if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) =
      DiskCovering.N16.Lower.Candidate.simplexSurplus *
        (∑ j : AnchorIndex, (scalarFrequency m j : ℝ) *
          (∑ i : AnchorIndex,
            if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) := by
    calc
      _ = ∑ j : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexSurplus *
          ((scalarFrequency m j : ℝ) *
            (∑ i : AnchorIndex,
              if i.val < j.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.mul_sum]
  have hfirst :
      (∑ i : AnchorIndex, (scalarFrequency m i : ℝ) *
        ((i.val : ℝ) * (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ))) =
      (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
        ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * (i.val : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsimplex := (DiskCovering.N16.Lower.Candidate.outer_to_simplex scalar_simplexSurplus_pos
    (DiskCovering.N16.Lower.Candidate.ordered_in_outer hθ)).2
  calc
    scalarPhase m θ = ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * θ i := rfl
    _ = ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) *
        ((i.val : ℝ) * (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) -
          DiskCovering.N16.Lower.Candidate.simplexSurplus *
            ∑ j : AnchorIndex,
              if j.val < i.val then DiskCovering.N16.Lower.Candidate.simplexCoordinate θ j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrecon i]
    _ = (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
          ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * (i.val : ℝ) -
        DiskCovering.N16.Lower.Candidate.simplexSurplus *
          ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * (scalarTail m i : ℝ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hfirst, hscaled, hswap]
    _ = _ := by
      simp_rw [scalarVertex, mul_sub]
      have hcenter :
          (∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
            (DiskCovering.N16.Lower.Candidate.simplexSurplus * (scalarTailCenter m : ℝ))) =
          DiskCovering.N16.Lower.Candidate.simplexSurplus * (scalarTailCenter m : ℝ) := by
        rw [← Finset.sum_mul, hsimplex]
        ring
      have htail :
          (∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
            (DiskCovering.N16.Lower.Candidate.simplexSurplus * (scalarTail m i : ℝ))) =
          DiskCovering.N16.Lower.Candidate.simplexSurplus *
            ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i *
              (scalarTail m i : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [Finset.sum_sub_distrib, hcenter, htail]
      ring

def scalarPhaseParityCheck : Bool :=
  allFin (fun m : ScalarIndex => decide
    (scalarParitySign m = (-1 : ℚ)^(scalarTailMin m + scalarTailMax m)))

theorem scalarPhaseParityCheck_true : scalarPhaseParityCheck = true := by
  native_decide

def scalarPhaseRangeCheck : Bool :=
  allFin (fun m : ScalarIndex => decide (|scalarTablePhase m| ≤ 4))

theorem scalarPhaseRangeCheck_true : scalarPhaseRangeCheck = true := by
  native_decide

theorem scalar_phase_trig (m : ScalarIndex) (θ : DiskCovering.N16.Lower.Candidate.Angle)
    (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ) :
    Real.cos (scalarPhase m θ) = (scalarParitySign m : ℝ) *
        Real.cos (scalarTablePhase m +
          ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * scalarVertex m i) ∧
    Real.sin (scalarPhase m θ) = (scalarParitySign m : ℝ) *
        Real.sin (scalarTablePhase m +
          ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * scalarVertex m i) := by
  let n : ℤ := scalarTailMin m + scalarTailMax m
  have hdecomp : scalarPhase m θ =
      (scalarTablePhase m : ℝ) +
        ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * scalarVertex m i +
          (n : ℝ) * Real.pi := by
    have ha := scalar_phase_affine m θ hθ
    have hfreq :
        (∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * (i.val : ℝ)) =
          ∑ i : AnchorIndex, (i.val : ℝ) * (scalarFrequency m i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hc : (DiskCovering.N16.Lower.Candidate.Input.cap : ℝ) *
          ∑ i : AnchorIndex, (scalarFrequency m i : ℝ) * (i.val : ℝ) -
        DiskCovering.N16.Lower.Candidate.simplexSurplus * (scalarTailCenter m : ℝ) =
          (scalarTablePhase m : ℝ) + (n : ℝ) * Real.pi := by
      dsimp [n, scalarTablePhase, scalarTailCenter, DiskCovering.N16.Lower.Candidate.simplexSurplus]
      push_cast
      rw [hfreq]
      ring
    rw [ha, hc]
    ring
  have hncheck : scalarParitySign m = (-1 : ℚ)^(scalarTailMin m + scalarTailMax m) := by
    have hcheck : allFin (fun m : ScalarIndex =>
        scalarParitySign m = (-1 : ℚ)^(scalarTailMin m + scalarTailMax m)) = true := by
      simpa [scalarPhaseParityCheck, decide_eq_true_eq] using scalarPhaseParityCheck_true
    have hforall := ((allFin_eq_true_iff
      (P := fun j : ScalarIndex =>
        scalarParitySign j = (-1 : ℚ)^(scalarTailMin j + scalarTailMax j))).mp hcheck)
    exact hforall m
  have hnreal : (scalarParitySign m : ℝ) = (-1 : ℝ)^n := by
    have hcast := congrArg (fun z : ℚ => (z : ℝ)) hncheck
    simpa [n] using hcast
  let y : ℝ := (scalarTablePhase m : ℝ) +
    ∑ i : AnchorIndex, DiskCovering.N16.Lower.Candidate.simplexCoordinate θ i * scalarVertex m i
  have hx : scalarPhase m θ = y + (n : ℝ) * Real.pi := by
    simpa [y] using hdecomp
  rw [hx]
  constructor
  · rw [Real.cos_add_int_mul_pi y n, ← hnreal]
  · rw [Real.sin_add_int_mul_pi y n, ← hnreal]

theorem scalar_sign_counts_le (s : TupleIndex → Int)
    (hs : ∀ t, s t = -1 ∨ s t = 0 ∨ s t = 1) :
    (plusCount s).val + (minusCount s).val ≤ 5 := by
  let p : ℕ := ∑ t : TupleIndex, if s t = 1 then 1 else 0
  let q : ℕ := ∑ t : TupleIndex, if s t = -1 then 1 else 0
  have hterm (t : TupleIndex) :
      (if s t = 1 then 1 else 0) + (if s t = -1 then 1 else 0) ≤ 1 := by
    rcases hs t with h | h | h <;> simp [h]
  have hpq : p + q ≤ 5 := by
    dsimp [p, q]
    calc
      (∑ t : TupleIndex, if s t = 1 then 1 else 0) +
          (∑ t : TupleIndex, if s t = -1 then 1 else 0) =
          ∑ t : TupleIndex,
            ((if s t = 1 then 1 else 0) + (if s t = -1 then 1 else 0)) := by
              rw [Finset.sum_add_distrib]
      _ ≤ ∑ _t : TupleIndex, (1 : ℕ) :=
        Finset.sum_le_sum (fun t _ => hterm t)
      _ = 5 := by simp
  have hp : p ≤ 5 := by omega
  have hq : q ≤ 5 := by omega
  have hvp : (plusCount s).val = p := by
    have hp6 : p < 6 := by omega
    change (∑ t : TupleIndex, if s t = 1 then 1 else 0) % 6 = p
    rw [Nat.mod_eq_of_lt hp6]
  have hvq : (minusCount s).val = q := by
    have hq6 : q < 6 := by omega
    change (∑ t : TupleIndex, if s t = -1 then 1 else 0) % 6 = q
    rw [Nat.mod_eq_of_lt hq6]
  rw [hvp, hvq]
  exact hpq

theorem scalar_polar5_table (m : ScalarIndex) (row : TupleIndex → AnchorIndex)
    (a c : ℝ) :
    polar5 (scalarVertex m) (a * Real.cos c) (-a * Real.sin c)
        (-a * Real.cos c / 2) (a * Real.sin c / 6)
        (a * Real.cos c / 24) (-a * Real.sin c / 120)
        (row 0) (row 1) (row 2) (row 3) (row 4) =
      a * Real.cos c * tablePolynomial (scalarModes m).radius
          (scalarP (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m))
          (scalarQ (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m))
          0 (scalarVertexRadius m) -
        a * Real.sin c * tablePolynomial (scalarModes m).radius
          (scalarP (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m))
          (scalarQ (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m))
          1 (scalarVertexRadius m) := by
  let b := DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
    (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)
  let s : TupleIndex → Int := fun t => scalarSign m (row t)
  have hvertex : (fun t : TupleIndex => scalarVertex m (row t)) =
      (fun t => (s t : ℝ) * scalarVertexRadius m) := by
    funext t
    exact scalar_vertex_sign m (row t)
  change polar5 (fun t : TupleIndex => scalarVertex m (row t))
      (a * Real.cos c) (-a * Real.sin c)
      (-a * Real.cos c / 2) (a * Real.sin c / 6)
      (a * Real.cos c / 24) (-a * Real.sin c / 120) 0 1 2 3 4 = _
  rw [hvertex]
  rw [polar5_sign_table (scalarModes m).radius s
    (fun t => scalarSign_cases m (row t)) (scalarVertexRadius m) a c]
  rw [scalar_row_plusCount, scalar_row_minusCount]

private theorem product_approx_bound {u a c p A e t : ℝ}
    (he : |u-a| ≤ e) (hc : |c| ≤ 2) (ha : |a| ≤ A)
    (ht : |c-p| ≤ t) (he0 : 0 ≤ e) (hA : 0 ≤ A) :
    |u*c-a*p| ≤ 2*e + A*t := by
  rw [show u*c-a*p = (u-a)*c + a*(c-p) by ring]
  have hfirst : |u-a| * |c| ≤ e*2 :=
    mul_le_mul he hc (abs_nonneg _) (by linarith)
  have hsecond : |a| * |c-p| ≤ A*t := mul_le_mul ha ht (abs_nonneg _) hA
  calc
    |(u-a)*c + a*(c-p)| ≤ |(u-a)*c| + |a*(c-p)| := abs_add_le _ _
    _ = |u-a| * |c| + |a| * |c-p| := by rw [abs_mul, abs_mul]
    _ ≤ e*2 + A*t := add_le_add hfirst hsecond
    _ = 2*e + A*t := by ring

theorem scalar_vertex_radius_lower (m : ScalarIndex) :
    (radiusLower (scalarModes m).radius : ℝ) ≤ scalarVertexRadius m := by
  have hr : 0 ≤ ((scalarModes m).radius.val : ℝ) := Nat.cast_nonneg _
  have hs := surplus_bounds.1
  have hhalf : 0 ≤ ((scalarModes m).radius.val : ℝ) / 2 := div_nonneg hr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hs hhalf
  have hleft : (radiusLower (scalarModes m).radius : ℝ) =
      (surplusLower : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 := by
    dsimp [radiusLower]
    push_cast
    ring
  rw [hleft]
  unfold scalarVertexRadius
  calc
    (surplusLower : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 =
        (surplusLower : ℝ) * (((scalarModes m).radius.val : ℝ) / 2) := by ring
    _ ≤ DiskCovering.N16.Lower.Candidate.simplexSurplus * (((scalarModes m).radius.val : ℝ) / 2) := hmul
    _ = DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarModes m).radius.val : ℝ) / 2 := by ring

theorem scalar_vertex_radius_upper (m : ScalarIndex) :
    scalarVertexRadius m ≤ (radiusUpper (scalarModes m).radius : ℝ) := by
  have hr : 0 ≤ ((scalarModes m).radius.val : ℝ) := Nat.cast_nonneg _
  have hs := surplus_bounds.2
  have hhalf : 0 ≤ ((scalarModes m).radius.val : ℝ) / 2 := div_nonneg hr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hs hhalf
  have hright : (radiusUpper (scalarModes m).radius : ℝ) =
      (surplusUpper : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 := by
    dsimp [radiusUpper]
    push_cast
    ring
  rw [hright]
  unfold scalarVertexRadius
  calc
    DiskCovering.N16.Lower.Candidate.simplexSurplus * ((scalarModes m).radius.val : ℝ) / 2 =
        DiskCovering.N16.Lower.Candidate.simplexSurplus * (((scalarModes m).radius.val : ℝ) / 2) := by ring
    _ ≤ (surplusUpper : ℝ) * (((scalarModes m).radius.val : ℝ) / 2) := hmul
    _ = (surplusUpper : ℝ) * ((scalarModes m).radius.val : ℝ) / 2 := by ring

private theorem scalar_phase_coefficient_error (m : ScalarIndex) (e : Fin 54) :
    |((scalarModes m).u e : ℝ) / (scalarModeScale : ℝ) -
        scalarAmplitude e m * Real.cos (scalarTablePhase m)| ≤
          (scalarCoefficientErrorRat e m : ℝ) ∧
    |((scalarModes m).v e : ℝ) / (scalarModeScale : ℝ) -
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m))| ≤
          (scalarCoefficientErrorRat e m : ℝ) := by
  let cQ := scalarModeCoefficient e (scalarPair m)
  let A : ℝ := |(cQ : ℝ)|
  let pR : ℝ := (scalarParitySign m : ℝ)
  have hparity : |pR| = 1 := by
    dsimp [pR, scalarParitySign]
    split <;> norm_num
  have hphase : |scalarTablePhase m| ≤ 7 := by
    have hcheck : allFin (fun m : ScalarIndex => |scalarTablePhase m| ≤ 4) = true := by
      simpa [scalarPhaseRangeCheck, decide_eq_true_eq] using scalarPhaseRangeCheck_true
    have hm := (allFin_eq_true_iff (P := fun m : ScalarIndex =>
      |scalarTablePhase m| ≤ 4)).mp hcheck m
    linarith
  have hc := cosRadian_enclosed (scalarTablePhase m) hphase
  have hs := sinRadian_enclosed (scalarTablePhase m) hphase
  have hcoserr : |Real.cos (scalarTablePhase m) -
      (cosTaylor (scalarTablePhase m) : ℝ)| ≤ (radianError : ℝ) := by
    rw [abs_le]
    constructor
    · have h := hc.1
      dsimp [cosRadianBounds] at h
      push_cast at h
      linarith
    · have h := hc.2
      dsimp [cosRadianBounds] at h
      push_cast at h
      linarith
  have hsinerr : |Real.sin (scalarTablePhase m) -
      (sinTaylor (scalarTablePhase m) : ℝ)| ≤ (radianError : ℝ) := by
    rw [abs_le]
    constructor
    · have h := hs.1
      dsimp [sinRadianBounds] at h
      push_cast at h
      linarith
    · have h := hs.2
      dsimp [sinRadianBounds] at h
      push_cast at h
      linarith
  have happroxBool := scalar_coefficient_approximation m e
  have hdata : scalarCoefficientApproxData m e (scalarPair m)
      (scalarParitySign m) (cosTaylor (scalarTablePhase m))
      (sinTaylor (scalarTablePhase m)) = true := by
    simpa [scalarCoefficientApproxAt, scalarParitySign] using happroxBool
  have happrox := of_decide_eq_true hdata
  have hU0 : |((scalarModes m).u e : ℝ) / (scalarModeScale : ℝ) -
      (scalarModeCoefficient e (scalarPair m) : ℝ) *
        (scalarParitySign m : ℝ) * (cosTaylor (scalarTablePhase m) : ℝ)| ≤ 1/10^9 := by
    have hq :
        ((|((scalarModes m).u e : ℚ) / scalarModeScale -
          scalarModeCoefficient e (scalarPair m) * scalarParitySign m *
            cosTaylor (scalarTablePhase m)| : ℚ) : ℝ) ≤
          ((1/10^9 : ℚ) : ℝ) := by
      exact_mod_cast happrox.1
    simpa [Rat.cast_abs, Rat.cast_div, Rat.cast_sub, Rat.cast_mul] using hq
  have hV0 : |((scalarModes m).v e : ℝ) / (scalarModeScale : ℝ) +
      (scalarModeCoefficient e (scalarPair m) : ℝ) *
        (scalarParitySign m : ℝ) * (sinTaylor (scalarTablePhase m) : ℝ)| ≤ 1/10^9 := by
    have hq :
        ((|((scalarModes m).v e : ℚ) / scalarModeScale +
          scalarModeCoefficient e (scalarPair m) * scalarParitySign m *
            sinTaylor (scalarTablePhase m)| : ℚ) : ℝ) ≤
          ((1/10^9 : ℚ) : ℝ) := by
      exact_mod_cast happrox.2
    simpa [Rat.cast_abs, Rat.cast_div, Rat.cast_add, Rat.cast_mul] using hq
  have hV0' :
      |((scalarModes m).v e : ℝ) / (scalarModeScale : ℝ) -
          (-scalarAmplitude e m * (sinTaylor (scalarTablePhase m) : ℝ))| ≤
        1/10^9 := by
    simpa [scalarAmplitude, cQ, pR, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc, mul_comm, mul_left_comm, mul_assoc] using hV0
  have hAeq : |scalarAmplitude e m| = A := by
    simp [scalarAmplitude, A, cQ, pR, abs_mul, hparity]
  have hA0 : 0 ≤ A := abs_nonneg _
  have hcosprod : |(cQ : ℝ) * pR *
      (Real.cos (scalarTablePhase m) - (cosTaylor (scalarTablePhase m) : ℝ))| ≤
        A * (radianError : ℝ) := by
    rw [abs_mul, abs_mul, hparity]
    calc
      |(cQ : ℝ)| * 1 *
          |Real.cos (scalarTablePhase m) - (cosTaylor (scalarTablePhase m) : ℝ)| =
        A * |Real.cos (scalarTablePhase m) - (cosTaylor (scalarTablePhase m) : ℝ)| := by
          simp [A]
      _ ≤ A * (radianError : ℝ) := mul_le_mul_of_nonneg_left hcoserr hA0
  have hsinprod : |(cQ : ℝ) * pR *
      (Real.sin (scalarTablePhase m) - (sinTaylor (scalarTablePhase m) : ℝ))| ≤
        A * (radianError : ℝ) := by
    rw [abs_mul, abs_mul, hparity]
    calc
      |(cQ : ℝ)| * 1 *
          |Real.sin (scalarTablePhase m) - (sinTaylor (scalarTablePhase m) : ℝ)| =
        A * |Real.sin (scalarTablePhase m) - (sinTaylor (scalarTablePhase m) : ℝ)| := by
          simp [A]
      _ ≤ A * (radianError : ℝ) := mul_le_mul_of_nonneg_left hsinerr hA0
  constructor
  · have hcosprod' :
        |scalarAmplitude e m * Real.cos (scalarTablePhase m) -
          scalarAmplitude e m * (cosTaylor (scalarTablePhase m) : ℝ)| ≤
            A * (radianError : ℝ) := by
      have heq : scalarAmplitude e m * Real.cos (scalarTablePhase m) -
          scalarAmplitude e m * (cosTaylor (scalarTablePhase m) : ℝ) =
          (cQ : ℝ) * pR *
            (Real.cos (scalarTablePhase m) - (cosTaylor (scalarTablePhase m) : ℝ)) := by
        dsimp [scalarAmplitude, cQ, pR]
        ring
      rw [heq]
      exact hcosprod
    have hrat : ((scalarCoefficientErrorRat e m : ℚ) : ℝ) =
        (1/10^9 : ℝ) + A * (radianError : ℝ) := by
      simp [scalarCoefficientErrorRat, cQ, A]
    rw [hrat]
    have htriangle := abs_sub_le
      (((scalarModes m).u e : ℝ) / (scalarModeScale : ℝ))
      (scalarAmplitude e m * (cosTaylor (scalarTablePhase m) : ℝ))
      (scalarAmplitude e m * Real.cos (scalarTablePhase m))
    calc
      |((scalarModes m).u e : ℝ) / (scalarModeScale : ℝ) -
          scalarAmplitude e m * Real.cos (scalarTablePhase m)| ≤
        |((scalarModes m).u e : ℝ) / (scalarModeScale : ℝ) -
            scalarAmplitude e m * (cosTaylor (scalarTablePhase m) : ℝ)| +
          |scalarAmplitude e m * (cosTaylor (scalarTablePhase m) : ℝ) -
            scalarAmplitude e m * Real.cos (scalarTablePhase m)| := htriangle
      _ ≤ (1/10^9 : ℝ) + A * (radianError : ℝ) :=
        add_le_add hU0 (by simpa [abs_sub_comm] using hcosprod')
  · have hsinprod' :
        |(-scalarAmplitude e m * Real.sin (scalarTablePhase m)) -
          (-scalarAmplitude e m * (sinTaylor (scalarTablePhase m) : ℝ))| ≤
            A * (radianError : ℝ) := by
      have heq : (-scalarAmplitude e m * Real.sin (scalarTablePhase m)) -
          (-scalarAmplitude e m * (sinTaylor (scalarTablePhase m) : ℝ)) =
          -((cQ : ℝ) * pR *
            (Real.sin (scalarTablePhase m) - (sinTaylor (scalarTablePhase m) : ℝ))) := by
        dsimp [scalarAmplitude, cQ, pR]
        ring
      rw [heq, abs_neg]
      exact hsinprod
    have hsinprod'' :
        |(-scalarAmplitude e m * (sinTaylor (scalarTablePhase m) : ℝ)) -
          (-scalarAmplitude e m * Real.sin (scalarTablePhase m))| ≤
            A * (radianError : ℝ) := by
      rw [abs_sub_comm]
      exact hsinprod'
    have hrat : ((scalarCoefficientErrorRat e m : ℚ) : ℝ) =
        (1/10^9 : ℝ) + A * (radianError : ℝ) := by
      simp [scalarCoefficientErrorRat, cQ, A]
    rw [hrat]
    calc
      |((scalarModes m).v e : ℝ) / (scalarModeScale : ℝ) -
          (-scalarAmplitude e m * Real.sin (scalarTablePhase m))| ≤
        |((scalarModes m).v e : ℝ) / (scalarModeScale : ℝ) -
            (-scalarAmplitude e m * (sinTaylor (scalarTablePhase m) : ℝ))| +
          |(-scalarAmplitude e m * (sinTaylor (scalarTablePhase m) : ℝ)) -
            (-scalarAmplitude e m * Real.sin (scalarTablePhase m))| :=
              abs_sub_le _ _ _
      _ ≤ (1/10^9 : ℝ) + A * (radianError : ℝ) := add_le_add hV0' hsinprod''

theorem scalar_rounded_error (e : Fin 54) (m : ScalarIndex)
    (i j k l q : AnchorIndex) :
    |(scalarRounded
        (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
          (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex ![i,j,k,l,q]))
        m 0 1 2 3 4 e : ℝ) -
      polar5 (scalarVertex m)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m))
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m))
        (-scalarAmplitude e m * Real.cos (scalarTablePhase m) / 2)
        (scalarAmplitude e m * Real.sin (scalarTablePhase m) / 6)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m) / 24)
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m) / 120)
        i j k l q| ≤ (scalarRoundingDeltaRat e m : ℝ) := by
  let row : TupleIndex → AnchorIndex := ![i,j,k,l,q]
  let b := DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
    (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)
  let p : Fin 6 := plusCount (fun t => scalarSign m (row t))
  let qn : Fin 6 := minusCount (fun t => scalarSign m (row t))
  let U : ℝ := ((scalarModes m).u e : ℝ) / (scalarModeScale : ℝ)
  let V : ℝ := ((scalarModes m).v e : ℝ) / (scalarModeScale : ℝ)
  let CT : ℝ := ((cosTable (scalarModes m).radius p qn : ℚ) /
      (tableScale : ℚ) : ℝ)
  let ST : ℝ := ((sinTable (scalarModes m).radius p qn : ℚ) /
      (tableScale : ℚ) : ℝ)
  let PC : ℝ := tablePolynomial (scalarModes m).radius p qn 0 (scalarVertexRadius m)
  let PS : ℝ := tablePolynomial (scalarModes m).radius p qn 1 (scalarVertexRadius m)
  let A : ℝ := |(scalarModeCoefficient e (scalarPair m) : ℝ)|
  let E : ℝ := (scalarCoefficientErrorRat e m : ℝ)
  let T : ℝ := ((tableRoundSlack + (1/10^15 : ℚ) : ℚ) : ℝ)
  have hp : scalarP b (scalarModes m) = p := by
    change scalarP (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
      (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m) =
        plusCount (fun t => scalarSign m (row t))
    exact (scalar_row_plusCount m row).symm
  have hq : scalarQ b (scalarModes m) = qn := by
    change scalarQ (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
      (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex row)) (scalarModes m) =
        minusCount (fun t => scalarSign m (row t))
    exact (scalar_row_minusCount m row).symm
  have hvalid : p.val + qn.val ≤ 5 :=
    scalar_sign_counts_le (fun t => scalarSign m (row t))
      (fun t => scalarSign_cases m (row t))
  have hs := scalar_phase_coefficient_error m e
  have hU : |U - scalarAmplitude e m * Real.cos (scalarTablePhase m)| ≤ E := by
    simpa [U, E] using hs.1
  have hV : |V - (-scalarAmplitude e m * Real.sin (scalarTablePhase m))| ≤ E := by
    simpa [V, E] using hs.2
  have hE0 : 0 ≤ E := by
    dsimp [E, scalarCoefficientErrorRat]
    exact_mod_cast add_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (by norm_num [radianError]))
  have hA0 : 0 ≤ A := abs_nonneg _
  have hCT : |CT - PC| ≤ T := by
    dsimp [CT, PC, T]
    exact table_cosine_error (scalarModes m).radius p qn (scalarVertexRadius m)
      hvalid (scalar_vertex_radius_lower m) (scalar_vertex_radius_upper m)
  have hST : |ST - PS| ≤ T := by
    dsimp [ST, PS, T]
    exact table_sine_error (scalarModes m).radius p qn (scalarVertexRadius m)
      hvalid (scalar_vertex_radius_lower m) (scalar_vertex_radius_upper m)
  have hCTabs : |CT| ≤ 2 := by
    dsimp [CT]
    exact_mod_cast table_cos_abs (scalarModes m).radius p qn
  have hSTabs : |ST| ≤ 2 := by
    dsimp [ST]
    exact_mod_cast table_sin_abs (scalarModes m).radius p qn
  have hA : |scalarAmplitude e m| = A := by
    simp [A, scalarAmplitude, abs_mul, scalarParitySign]
    split <;> norm_num
  have hAcos : |scalarAmplitude e m * Real.cos (scalarTablePhase m)| ≤ A := by
    rw [abs_mul, hA]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hAsin : |(-scalarAmplitude e m * Real.sin (scalarTablePhase m))| ≤ A := by
    rw [abs_mul, abs_neg, hA]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hrounded : (scalarRounded b m 0 1 2 3 4 e : ℝ) = U*CT+V*ST := by
    change (((scalarModes m).u e * cosTable (scalarModes m).radius
        (scalarP b (scalarModes m)) (scalarQ b (scalarModes m)) +
      (scalarModes m).v e * sinTable (scalarModes m).radius
        (scalarP b (scalarModes m)) (scalarQ b (scalarModes m)) : ℚ) /
        coefficientScale : ℚ) = U*CT+V*ST
    rw [hp, hq]
    dsimp [U, V, CT, ST, scalarModeScale, coefficientScale,
      fixedScale, tableScale]
    push_cast
    norm_num
    ring
  have hpolar := scalar_polar5_table m row (scalarAmplitude e m) (scalarTablePhase m)
  have hpolar' :
      polar5 (scalarVertex m)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m))
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m))
        (-scalarAmplitude e m * Real.cos (scalarTablePhase m) / 2)
        (scalarAmplitude e m * Real.sin (scalarTablePhase m) / 6)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m) / 24)
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m) / 120)
        i j k l q = scalarAmplitude e m * Real.cos (scalarTablePhase m) * PC -
          scalarAmplitude e m * Real.sin (scalarTablePhase m) * PS := by
    have hp0 := hpolar
    change polar5 (scalarVertex m)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m))
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m))
        (-scalarAmplitude e m * Real.cos (scalarTablePhase m) / 2)
        (scalarAmplitude e m * Real.sin (scalarTablePhase m) / 6)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m) / 24)
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m) / 120)
        i j k l q = _ at hp0
    rw [hp, hq] at hp0
    simpa [PC, PS] using hp0
  have hcosprod := product_approx_bound hU hCTabs hAcos hCT hE0 hA0
  have hsinprod := product_approx_bound hV hSTabs hAsin hST hE0 hA0
  have hdecomp : U*CT+V*ST -
      (scalarAmplitude e m * Real.cos (scalarTablePhase m) * PC -
        scalarAmplitude e m * Real.sin (scalarTablePhase m) * PS) =
      (U*CT - scalarAmplitude e m * Real.cos (scalarTablePhase m) * PC) +
        (V*ST - (-scalarAmplitude e m * Real.sin (scalarTablePhase m)) * PS) := by ring
  have hfinal : |(scalarRounded b m 0 1 2 3 4 e : ℝ) -
      polar5 (scalarVertex m)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m))
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m))
        (-scalarAmplitude e m * Real.cos (scalarTablePhase m) / 2)
        (scalarAmplitude e m * Real.sin (scalarTablePhase m) / 6)
        (scalarAmplitude e m * Real.cos (scalarTablePhase m) / 24)
        (-scalarAmplitude e m * Real.sin (scalarTablePhase m) / 120)
        i j k l q| ≤ 4*E+2*A*T := by
    rw [hrounded, hpolar', hdecomp]
    calc
      |(U*CT - scalarAmplitude e m * Real.cos (scalarTablePhase m) * PC) +
          (V*ST - (-scalarAmplitude e m * Real.sin (scalarTablePhase m)) * PS)| ≤
        |U*CT - scalarAmplitude e m * Real.cos (scalarTablePhase m) * PC| +
          |V*ST - (-scalarAmplitude e m * Real.sin (scalarTablePhase m)) * PS| :=
            abs_add_le _ _
      _ ≤ (2*E+A*T)+(2*E+A*T) := add_le_add hcosprod hsinprod
      _ = 4*E+2*A*T := by ring
  have hdelta : (scalarRoundingDeltaRat e m : ℝ) = 4*E+2*A*T := by
    dsimp [scalarRoundingDeltaRat, scalarCoefficientErrorRat, E, A, T]
    push_cast
    ring
  rw [hdelta]
  simpa [row, b] using hfinal

theorem scalar_simplex_coordinates (θ : DiskCovering.N16.Lower.Candidate.Angle)
    (hθ : DiskCovering.N16.Lower.Candidate.OrderedDomain θ) :
    DiskCovering.N16.Lower.Candidate.InSimplex (DiskCovering.N16.Lower.Candidate.simplexCoordinate θ) :=
  DiskCovering.N16.Lower.Candidate.outer_to_simplex scalar_simplexSurplus_pos (DiskCovering.N16.Lower.Candidate.ordered_in_outer hθ)

def scalarRodBudgetCheck : Bool :=
  allFin (fun e : Fin 54 => decide
    ((scalarBounds e : ℚ) / coefficientScale +
      (∑ m : ScalarIndex, scalarRoundingDeltaRat e m) +
      10*(1/10^20 : ℚ) + 2*DiskCovering.N16.Lower.Candidate.Input.targetDelta ≤
        2*DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared))

theorem scalarRodBudgetCheck_true : scalarRodBudgetCheck = true := by
  native_decide

theorem scalar_rod_budget (e : Fin 54) :
    (scalarBounds e : ℚ) / coefficientScale +
      (∑ m : ScalarIndex, scalarRoundingDeltaRat e m) +
      10*(1/10^20 : ℚ) + 2*DiskCovering.N16.Lower.Candidate.Input.targetDelta ≤
        2*DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared := by
  have hcheck : allFin (fun e : Fin 54 =>
      (scalarBounds e : ℚ) / coefficientScale +
        (∑ m : ScalarIndex, scalarRoundingDeltaRat e m) +
        10*(1/10^20 : ℚ) + 2*DiskCovering.N16.Lower.Candidate.Input.targetDelta ≤
          2*DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared) = true := by
    simpa [scalarRodBudgetCheck, decide_eq_true_eq] using scalarRodBudgetCheck_true
  exact (allFin_eq_true_iff (P := fun e : Fin 54 =>
      (scalarBounds e : ℚ) / coefficientScale +
        (∑ m : ScalarIndex, scalarRoundingDeltaRat e m) +
        10*(1/10^20 : ℚ) + 2*DiskCovering.N16.Lower.Candidate.Input.targetDelta ≤
          2*DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared)).mp hcheck e

private theorem scalar_actual_table_bound (b : Fin 4368) (e : Fin 54) :
    scalarUpperAt b e ≤ scalarBounds e := by
  have hcheck := scalarBoundCheckFast_of_actual b.val e.val b.isLt e.isLt
  have hfast : scalarUpperFast b.val e.val ≤ scalarBoundFast e.val :=
    of_decide_eq_true hcheck
  rw [← scalar_formula_binding b e]
  simpa [scalarBoundFast, scalarBounds] using hfast

private theorem scalar_tuple_coefficient_bound (b : Fin 4368) (e : Fin 54)
    (i j k l q : Fin 5) :
    (∑ m : ScalarIndex,
      (((scalarRounded b m i j k l q e : ℚ) : ℝ) +
        (scalarRemainder m e : ℝ))) ≤
        ((scalarBounds e : ℚ) / coefficientScale : ℝ) := by
  have havg := scalar_average_entry b i j k l q e
  have havgR :
      (∑ m : ScalarIndex,
        (((scalarRounded b m i j k l q e : ℚ) : ℝ) +
          (scalarRemainder m e : ℝ))) =
          ((scalarUpperAt b e : ℚ) / coefficientScale : ℝ) := by
    exact_mod_cast havg
  have hbound := scalar_actual_table_bound b e
  have hboundQ : (scalarUpperAt b e : ℚ) ≤ (scalarBounds e : ℚ) := by
    exact_mod_cast hbound
  have hboundDiv : (scalarUpperAt b e : ℚ) / coefficientScale ≤
      (scalarBounds e : ℚ) / coefficientScale :=
    div_le_div_of_nonneg_right hboundQ (by norm_num [coefficientScale])
  rw [havgR]
  exact_mod_cast hboundDiv

theorem rodBoundGoal : DiskCovering.N16.Lower.Candidate.FullAngleInterface.RodBoundGoal := by
  intro root θ hθ e
  let x : AnchorIndex → ℝ := DiskCovering.N16.Lower.Candidate.simplexCoordinate θ
  let U : ℝ := ((scalarBounds e : ℚ) / coefficientScale : ℝ)
  have hx : ∀ i : AnchorIndex, 0 ≤ x i := (scalar_simplex_coordinates θ hθ).1
  have hsumx : ∑ i : AnchorIndex, x i = 1 := (scalar_simplex_coordinates θ hθ).2
  have hvertex : ∀ m : ScalarIndex, ∀ i : AnchorIndex,
      |scalarVertex m i| ≤ scalarVertexRadius m := by
    intro m i
    have hs : |(scalarSign m i : ℝ)| ≤ 1 := by
      rcases scalarSign_cases m i with h | h | h <;> simp [h]
    have hR : 0 ≤ scalarVertexRadius m := by
      unfold scalarVertexRadius
      exact div_nonneg
        (mul_nonneg (le_of_lt scalar_simplexSurplus_pos) (Nat.cast_nonneg _)) (by norm_num)
    rw [scalar_vertex_sign, abs_mul, abs_of_nonneg hR]
    nlinarith [mul_le_mul_of_nonneg_right hs hR]
  have hround : ∀ m : ScalarIndex, ∀ i j k l q : AnchorIndex,
      |(scalarRounded
          (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex ![i,j,k,l,q]))
          m 0 1 2 3 4 e : ℝ) -
        polar5 (scalarVertex m)
          (scalarAmplitude e m * Real.cos (scalarTablePhase m))
          (-scalarAmplitude e m * Real.sin (scalarTablePhase m))
          (-scalarAmplitude e m * Real.cos (scalarTablePhase m) / 2)
          (scalarAmplitude e m * Real.sin (scalarTablePhase m) / 6)
          (scalarAmplitude e m * Real.cos (scalarTablePhase m) / 24)
          (-scalarAmplitude e m * Real.sin (scalarTablePhase m) / 120)
          i j k l q| ≤ (scalarRoundingDeltaRat e m : ℝ) := by
    intro m i j k l q
    exact scalar_rounded_error e m i j k l q
  have hremainder : ∀ m : ScalarIndex,
      |scalarAmplitude e m| * (scalarVertexRadius m)^6 / 720 ≤
        (scalarRemainder m e : ℝ) := by
    intro m
    exact scalar_remainder_bound m e
  have hcoeff : ∀ i j k l q : AnchorIndex,
      (∑ m : ScalarIndex,
        (((scalarRounded
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
              (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex ![i,j,k,l,q]))
            m 0 1 2 3 4 e : ℚ) : ℝ) + (scalarRemainder m e : ℝ))) ≤ U := by
    intro i j k l q
    let b := DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
      (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex ![i,j,k,l,q])
    simpa [b, U] using scalar_tuple_coefficient_bound b e 0 1 2 3 4
  have hEnvelope :
      (∑ m : ScalarIndex, scalarAmplitude e m * Real.cos
        ((scalarTablePhase m : ℝ) +
          ∑ i : AnchorIndex, x i * scalarVertex m i)) ≤
        U + ∑ m : ScalarIndex, (scalarRoundingDeltaRat e m : ℝ) := by
    exact quintic_scalar_upper
      (scalarAmplitude e)
      (fun m => (scalarTablePhase m : ℝ))
      scalarVertexRadius
      (fun m => (scalarRoundingDeltaRat e m : ℝ))
      scalarVertex
      (fun m i j k l q =>
        scalarRounded
          (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.blockOf
            (DiskCovering.N16.Lower.Candidate.QuinticBernsteinBinding.rowSymIndex ![i,j,k,l,q]))
          m 0 1 2 3 4 e)
      (fun m => scalarRemainder m e) U x hx hsumx hvertex hround hremainder hcoeff
  have hFourier :
      (∑ m : ScalarIndex, proposalRodTerm e m θ) =
        ∑ m : ScalarIndex, scalarAmplitude e m * Real.cos
          ((scalarTablePhase m : ℝ) +
            ∑ i : AnchorIndex, x i * scalarVertex m i) := by
    apply Finset.sum_congr rfl
    intro m _
    have ht := scalar_phase_trig m θ hθ
    change (scalarModeCoefficient e (scalarPair m) : ℝ) *
        Real.cos (scalarPhase m θ) = _
    rw [ht.1]
    dsimp [scalarAmplitude]
    ring
  have hproposal : (∑ m : ScalarIndex, proposalRodTerm e m θ) ≤
      U + ∑ m : ScalarIndex, (scalarRoundingDeltaRat e m : ℝ) := by
    rw [hFourier]
    exact hEnvelope
  have herror := actual_rod_fourier_error root θ e
  have herrorUpper :
      sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
          (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) -
        (∑ m : ScalarIndex, proposalRodTerm e m θ) ≤ 10*(1/10^20 : ℝ) :=
    (abs_le.mp herror).2
  have hbudgetQ := scalar_rod_budget e
  have hbudget :
      U + (∑ m : ScalarIndex, (scalarRoundingDeltaRat e m : ℝ)) +
        10*(1/10^20 : ℝ) + 2*(DiskCovering.N16.Lower.Candidate.Input.targetDelta : ℝ) ≤
          2*(DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) := by
    have hbudgetCast :
        (((scalarBounds e : ℚ) / coefficientScale +
          (∑ m : ScalarIndex, scalarRoundingDeltaRat e m) +
          10*(1/10^20 : ℚ) + 2*DiskCovering.N16.Lower.Candidate.Input.targetDelta : ℚ) : ℝ) ≤
          ((2*DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℚ) : ℝ) := by
      exact_mod_cast hbudgetQ
    push_cast at hbudgetCast
    simpa [U] using hbudgetCast
  have htarget := (abs_le.mp root.target_enclosure).1
  have htargetLower :
      (DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) -
          (DiskCovering.N16.Lower.Candidate.Input.targetDelta : ℝ) ≤ radius^2 := by
    linarith
  have htargetLower2 :
      2*(DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared : ℝ) -
          2*(DiskCovering.N16.Lower.Candidate.Input.targetDelta : ℝ) ≤ 2*radius^2 := by
    linarith
  have hactual :
      sqDist (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).1)
          (realization θ (DiskCovering.N16.Lower.Candidate.Input.edges e).2) ≤
        U + (∑ m : ScalarIndex, (scalarRoundingDeltaRat e m : ℝ)) +
          10*(1/10^20 : ℝ) := by
    linarith
  have hbudgetFinal :
      U + (∑ m : ScalarIndex, (scalarRoundingDeltaRat e m : ℝ)) +
        10*(1/10^20 : ℝ) ≤ 2*radius^2 := by
    linarith
  exact hactual.trans hbudgetFinal

end
end DiskCovering.N16.Lower.Candidate.RodBounds
