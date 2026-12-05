module

public import DiskCovering.N6.Lower.Fan.FourierData
public import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential
public import DiskCovering.Energy.Analytic.CosineGroupingReal
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N6.Lower.Fan.FourierData
meta import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential
meta import DiskCovering.Energy.Analytic.CosineGroupingReal
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section
/-! Actual Fourier function and interval semantics for the same harmonic
realization. The raw modes are partitioned exhaustively; each rational
coefficient table entry is recomputed from the actual stress and response
boxes inside Lean. There is no assumption of a sampled Hessian. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Fan.Fourier
open scoped BigOperators
open DiskCovering.Interval FiniteIntervals FourierData
noncomputable section

abbrev Raw := HarmonicFourier.RawMode 6

def T : Free → Anchor → ℝ := ResponseCircuit.T exactRoot
def H : Vertex → Anchor → ℝ := DirichletResponse.fullResponse T
def D : Edge → Anchor → ℝ := HarmonicFourier.difference edges H

def net (θ : Anchor → ℝ) : Vertex → Point := HarmonicFourier.realization H θ

def rawCoefficient : Raw → ℝ :=
  HarmonicTensorBounds.strengthenedCoefficients Stress.weight D (radius^2)

def coefficient (m : Mode) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset Raw).filter (fun t => rawIndex t=m), rawCoefficient t

def rodCoefficient (e : Edge) (k : PairMode) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Anchor × Anchor)).filter
    (fun p => pairIndex p=k), D e p.1 * D e p.2

def frequencyReal (m : Mode) (i : Anchor) : ℝ := frequency m i

def pairFrequencyReal (m : PairMode) (i : Anchor) : ℝ := pairFrequency m i

theorem coefficient_partition (m : Mode) : coefficient m=
    ∑ t : Raw, if rawIndex t=m then rawCoefficient t else 0 := by
  simp [coefficient,Finset.sum_filter]

theorem rod_partition (e : Edge) (k : PairMode) : rodCoefficient e k=
    ∑ p : Anchor × Anchor, if pairIndex p=k then D e p.1*D e p.2 else 0 := by
  simp [rodCoefficient,Finset.sum_filter]

theorem evaluate_raw (θ : Anchor → ℝ) :
    CosinePolynomial.evaluate frequencyReal coefficient θ =
      CosinePolynomial.evaluate HarmonicFourier.rawFrequencyReal rawCoefficient θ := by
  exact CosinePolynomial.evaluate_grouped_real frequency HarmonicFourier.rawFrequency
    rawIndex coefficient rawCoefficient coefficient_partition raw_frequency θ

theorem second_raw (θ h : Anchor → ℝ) :
    CosinePolynomial.second frequencyReal coefficient θ h =
      CosinePolynomial.second HarmonicFourier.rawFrequencyReal rawCoefficient θ h := by
  exact CosinePolynomial.second_grouped_real frequency HarmonicFourier.rawFrequency
    rawIndex coefficient rawCoefficient coefficient_partition raw_frequency θ h

theorem targetVariance_representation (θ : Anchor → ℝ) :
    targetVarianceGap edges Stress.weight (net θ) radius (3/16)=
      CosinePolynomial.evaluate frequencyReal coefficient θ+(3/16-1)*radius^2 := by
  rw [evaluate_raw]
  exact HarmonicFourier.raw_targetVariance edges Stress.weight H θ radius
    radius_pos.ne' Stress.weight_sum

/-- The grouped finite function differentiates the same geometric variance
functional, with its constant term retained. -/
theorem targetVariance_line_deriv (θ h : Anchor → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s => targetVarianceGap edges Stress.weight
        (net (CosinePolynomial.line θ h s)) radius (3/16))
      (CosinePolynomial.first frequencyReal coefficient (CosinePolynomial.line θ h t) h) t := by
  have heq : (fun s => targetVarianceGap edges Stress.weight
        (net (CosinePolynomial.line θ h s)) radius (3/16)) =
      fun s => CosinePolynomial.evaluate frequencyReal coefficient
        (CosinePolynomial.line θ h s)+(3/16-1)*radius^2 := by
    funext s
    exact targetVariance_representation (CosinePolynomial.line θ h s)
  rw [heq]
  exact (CosinePolynomial.evaluate_line_deriv frequencyReal coefficient θ h t).add_const _

/-- Zero work at exact contacts is transported to the exact grouped Fourier
first derivative by uniqueness of the derivative. This needs no equality
of all free candidate points: equality of the edge forces is enough to
supply the nodal-work premise. -/
theorem first_zero_of_contacts_work (θ h : Anchor → ℝ)
    (hcontact : ∀ e, sqDist (net θ (edges e).1) (net θ (edges e).2)=radius^2)
    (hwork : ∀ v, dot
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges Stress.weight (net θ)) v)
      (HarmonicFourier.velocity H θ h v)=0) :
    CosinePolynomial.first frequencyReal coefficient θ h=0 := by
  have hzero := HarmonicFourier.targetVariance_line_zero_deriv
    edges Stress.weight H θ h radius (3/16) hcontact hwork
  have hfirst := targetVariance_line_deriv θ h 0
  have hu := hfirst.unique hzero
  simpa only [CosinePolynomial.line_zero] using hu

theorem rod_representation (θ : Anchor → ℝ) (e : Edge) :
    sqDist (net θ (edges e).1) (net θ (edges e).2)=
      CosinePolynomial.evaluate pairFrequencyReal (rodCoefficient e) θ := by
  change sqDist (HarmonicFourier.realization H θ (edges e).1)
    (HarmonicFourier.realization H θ (edges e).2) = _
  rw [HarmonicFourier.rod_quadratic]
  unfold pairFrequencyReal
  rw [CosinePolynomial.evaluate_grouped_real pairFrequency
    (fun p : Anchor × Anchor => HarmonicFourier.pairFrequency p.1 p.2)
    pairIndex (rodCoefficient e) (fun p => D e p.1*D e p.2)
    (rod_partition e) pair_frequency]
  have hp (p : Anchor × Anchor) :
      CosinePolynomial.phase
        (fun i => (HarmonicFourier.pairFrequency p.1 p.2 i : ℝ)) θ=
        θ p.1-θ p.2 := HarmonicFourier.pair_phase p.1 p.2 θ
  simp_rw [hp]
  simp only [HarmonicFourier.quadratic,Fintype.sum_prod_type,D]

end

/-- Executable endpoint formulas. Only finite rational arithmetic occurs
below; all real-valued objects remain in the preceding semantic section. -/
def HBox (v : Vertex) (j : Anchor) : Bounds :=
  Fin.addCases (fun i => pointBounds (if i=j then 1 else 0))
    (fun i => ResponseCircuit.TBox i j) v

/-- The same rod table compiled with the proved fast vector rule. -/
def runtimeEdges : Edge → Vertex × Vertex := compiledBody% edges

theorem runtimeEdges_binding : runtimeEdges = edges := by rfl

def DBox (e : Edge) (j : Anchor) : Bounds :=
  subBounds (HBox (runtimeEdges e).1 j) (HBox (runtimeEdges e).2 j)

def rawBox : Raw → Bounds := Sum.elim
  (fun p => scaleBounds (sumBox Finset.univ (fun e : Edge =>
    mulBounds (mulBounds (weightBox e) (DBox e p.1)) (DBox e p.2))) (5/8))
  (fun p => mulBounds
    (scaleBounds (invBox StressCircuit.b3) (3/16))
    (sumBox Finset.univ (fun e : Edge =>
      mulBounds (mulBounds (mulBounds (mulBounds (weightBox e)
        (DBox e p.1.1)) (DBox e p.1.2)) (DBox e p.2.1)) (DBox e p.2.2))))

def computedCoefficientBox (m : Mode) : Bounds :=
  sumBox ((Finset.univ : Finset Raw).filter (fun t => rawIndex t=m)) rawBox

def computedRodBox (e : Edge) (k : PairMode) : Bounds :=
  sumBox ((Finset.univ : Finset (Anchor × Anchor)).filter
    (fun p => pairIndex p=k)) (fun p => mulBounds (DBox e p.1) (DBox e p.2))

/-- Complete finite arithmetic gates, not imported Python success flags. -/
theorem coefficient_boxes_checked : ∀ m : Mode,
    CheckSubset (computedCoefficientBox m) (coefficientBox m) := by native_decide

theorem rod_boxes_checked : ∀ (e : Edge) (k : PairMode),
    CheckSubset (computedRodBox e k) (rodBox e k) := by native_decide

noncomputable section

theorem weightBox_contains (e : Edge) : Contains (weightBox e) (Stress.weight e) := by
  rw [Stress.weight_binding]
  fin_cases e
  all_goals first
    | exact StressCircuit.weight0_range exactRoot exactRoot_mem
    | exact StressCircuit.weight1_range exactRoot exactRoot_mem
    | exact StressCircuit.weight3_range exactRoot exactRoot_mem
    | exact StressCircuit.weight4_range exactRoot exactRoot_mem
    | exact StressCircuit.weight5_range exactRoot exactRoot_mem
    | exact StressCircuit.weight12_range exactRoot exactRoot_mem
    | exact StressCircuit.weight13_range exactRoot exactRoot_mem
    | exact StressCircuit.weight14_range exactRoot exactRoot_mem

theorem HBox_contains (v : Vertex) (j : Anchor) : Contains (HBox v j) (H v j) := by
  refine Fin.addCases (m := 6) (n := 8)
    (motive := fun v => Contains (HBox v j) (H v j)) ?_ ?_ v
  · intro i
    simp only [HBox,H,DirichletResponse.fullResponse,Fin.addCases_left]
    split_ifs
    · simpa using pointBounds_contains (1 : ℚ)
    · simpa using pointBounds_contains (0 : ℚ)
  · intro i
    simpa only [HBox,H,DirichletResponse.fullResponse,Fin.addCases_right,T] using
      ResponseCircuit.T_bound exactRoot exactRoot_mem i j

theorem DBox_contains (e : Edge) (j : Anchor) : Contains (DBox e j) (D e j) :=
  subBounds_contains (HBox_contains (edges e).1 j) (HBox_contains (edges e).2 j)

theorem rawBox_contains (t : Raw) : Contains (rawBox t) (rawCoefficient t) := by
  rcases t with p | p
  · have hs := sumBox_contains Finset.univ
      (fun e : Edge => mulBounds (mulBounds (weightBox e) (DBox e p.1)) (DBox e p.2))
      (fun e => Stress.weight e*D e p.1*D e p.2)
      (fun e _ => mulBounds_contains
        (mulBounds_contains (weightBox_contains e) (DBox_contains e p.1))
        (DBox_contains e p.2))
    have h := scaleBounds_contains hs (5/8)
    simpa [rawBox,rawCoefficient,HarmonicTensorBounds.strengthenedCoefficients,
      HarmonicTensorBounds.quadraticMoment,HarmonicTensorBounds.weighted,
      HarmonicTensorBounds.quadratic,HarmonicTensorBounds.tensor,mul_assoc,mul_comm,
      mul_left_comm] using h
  · have hs := sumBox_contains Finset.univ _
      (fun e : Edge => Stress.weight e*D e p.1.1*D e p.1.2*D e p.2.1*D e p.2.2)
      (fun e _ => mulBounds_contains
        (mulBounds_contains (mulBounds_contains
          (mulBounds_contains (weightBox_contains e) (DBox_contains e p.1.1))
          (DBox_contains e p.1.2)) (DBox_contains e p.2.1)) (DBox_contains e p.2.2))
    have hr : Contains StressCircuit.b3 (radius^2) := by
      simpa [StressCircuit.f3,StressCircuit.f2,radius,pow_two] using
        StressCircuit.range3 exactRoot exactRoot_mem
    have hi := invBox_contains (by norm_num [StressCircuit.b3] :
      0 < StressCircuit.b3.lo ∨ StressCircuit.b3.hi < 0) hr
    have h := mulBounds_contains (scaleBounds_contains hi (3/16)) hs
    simpa [rawBox,rawCoefficient,HarmonicTensorBounds.strengthenedCoefficients,
      HarmonicTensorBounds.quarticMoment,HarmonicTensorBounds.weighted,
      HarmonicTensorBounds.quartic,HarmonicTensorBounds.quadratic,
      HarmonicTensorBounds.tensor,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h

theorem coefficientBox_contains (m : Mode) :
    Contains (coefficientBox m) (coefficient m) := by
  apply Interval.subset (coefficient_boxes_checked m)
  exact sumBox_contains _ _ _ (fun t _ => rawBox_contains t)

theorem rodBox_contains (e : Edge) (k : PairMode) :
    Contains (rodBox e k) (rodCoefficient e k) := by
  apply Interval.subset (rod_boxes_checked e k)
  exact sumBox_contains _ _ _ (fun p _ =>
    mulBounds_contains (DBox_contains e p.1) (DBox_contains e p.2))

end
end DiskCovering.N6.Lower.Fan.Fourier
