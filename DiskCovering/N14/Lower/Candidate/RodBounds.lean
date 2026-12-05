module

public import DiskCovering.N14.Lower.Candidate.Fourier
public import DiskCovering.Energy.Analytic.LinearCosineEnvelope
meta import DiskCovering.N14.Lower.Candidate.Fourier
meta import DiskCovering.Energy.Analytic.LinearCosineEnvelope

@[expose] public section
namespace DiskCovering.N14.Candidate.RodBounds
open scoped BigOperators
open DiskCovering.CosinePolynomial DiskCovering.Interval Response
abbrev RodMode := Fin 46

def modeIndex (k : RodMode) : ActualCertificate.Mode := CertificateData.rodModeIndices[k.val]!
def frequency (k : RodMode) : Anchor → ℤ := ActualCertificate.frequency (modeIndex k)
def coefficient (e : Edge) (k : RodMode) : ℚ :=
  ((CertificateData.rodNumerators[k.val]!)[e.val]! : ℚ)/CertificateData.rodDenominator
def pairIndex (p : Anchor × Anchor) : RodMode := CertificateData.pairMap[p.1.val*10+p.2.val]!
def rawCoefficient (e : Edge) (p : Anchor × Anchor) : ℚ :=
  proposalDifference e p.1*proposalDifference e p.2

def upper (e : Edge) (i : Anchor) (k : RodMode) : ℚ :=
  let m := modeIndex k
  if (ActualCertificate.radiusClass m).val=0 then coefficient e k
  else LinearCosineEnvelope.vertexUpper (coefficient e k) (ActualCertificate.code m i)
    (ActualCertificate.phaseWitness m).cosine (ActualCertificate.phaseWitness m).sine
    (ActualCertificate.radiusBox m)

def Checks : Prop :=
  (∀ p : Anchor × Anchor, Fourier.pairFrequency p=frequency (pairIndex p) ∨
    Fourier.pairFrequency p= -frequency (pairIndex p)) ∧
  (∀ e : Edge, ∀ k : RodMode, coefficient e k=
    ∑ p : Anchor × Anchor, if pairIndex p=k then rawCoefficient e p else 0) ∧
  (∀ e : Edge, ∀ i : Anchor, ∑ k : RodMode, upper e i k ≤ (9/50:ℚ)) ∧
  (9/50:ℚ) ≤ 2*proposalTarget-1/100

instance : Decidable Checks := by unfold Checks; infer_instance

def check : Bool := decide Checks

theorem actual_check : check=true := by native_decide
private theorem checked : Checks := of_decide_eq_true actual_check

theorem proposal_expansion (e : Edge) (θ : Anchor → ℝ) :
    HarmonicFourier.quadratic (fun j => (proposalDifference e j : ℝ)) θ =
      evaluate (fun k j => (frequency k j : ℝ)) (fun k => (coefficient e k : ℝ)) θ := by
  have h := evaluate_grouped frequency Fourier.pairFrequency pairIndex (coefficient e)
    (rawCoefficient e) (checked.2.1 e) checked.1 θ
  rw [h]
  simp only [Fourier.pair_phase,rawCoefficient,Rat.cast_mul,Fintype.sum_prod_type,
    HarmonicFourier.quadratic]

theorem term_upper (e : Edge) (k : RodMode) (x : Anchor → ℝ)
    (hx : AngleSimplex.Simplex x) :
    (coefficient e k : ℝ)*Real.cos
      (phase (fun j => (frequency k j : ℝ)) (AngleSimplex.angle x)) ≤
        ∑ i : Anchor, x i*(upper e i k : ℝ) := by
  let m := modeIndex k
  have hm := of_decide_eq_true ActualCertificate.phase_actual_check
  by_cases hz : (ActualCertificate.radiusClass m).val=0
  · have hf : ActualCertificate.frequency m=0 := (hm.1 m).2.2.2.2.2.2.2 hz
    simp only [upper,show modeIndex k=m from rfl,ite_eq_left hz]
    rw [← Finset.sum_mul,hx.2,one_mul]
    simp [frequency,show modeIndex k=m from rfl,hf,phase]
  · have hc := hm.1 m
    have hco : Contains (ActualCertificate.phaseWitness m).cosine
        (Real.cos (ActualCertificate.center m)) := by
      simpa only [hc.1,ActualCertificate.center] using
        ActualCertificate.witness_cos _ hc.2.2.1
    have hsi : Contains (ActualCertificate.phaseWitness m).sine
        (Real.sin (ActualCertificate.center m)) := by
      simpa only [hc.1,ActualCertificate.center] using
        ActualCertificate.witness_sin _ hc.2.2.1
    rw [show frequency k=ActualCertificate.frequency m from rfl,
      ActualCertificate.centered m x hx]
    apply LinearCosineEnvelope.upper_of_vertex_bounds x
      (fun i => ActualCertificate.phaseRadius m*(ActualCertificate.code m i : ℝ))
      (fun i => (upper e i k : ℝ)) hx.1 hx.2 (coefficient e k)
      (ActualCertificate.center m) (ActualCertificate.phaseRadius m)
    · intro i
      have hb : |(ActualCertificate.code m i : ℝ)| ≤ 1 := by
        exact_mod_cast hc.2.2.2.2.2.2.1 i
      rw [abs_mul,abs_of_nonneg (ActualCertificate.radius_range m).1]
      simpa using mul_le_mul_of_nonneg_left hb (ActualCertificate.radius_range m).1
    · intro i
      simp only [upper,show modeIndex k=m from rfl,ite_eq_right hz]
      simpa only [Rat.cast_intCast] using LinearCosineEnvelope.vertexUpper_sound
        (coefficient e k) (ActualCertificate.code m i) hco hsi
          (ActualCertificate.radius_contains m) (ActualCertificate.radius_range m).1

theorem proposal_upper (e : Edge) (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x) :
    HarmonicFourier.quadratic (fun j => (proposalDifference e j : ℝ))
      (AngleSimplex.angle x) ≤ (9/50:ℝ) := by
  rw [proposal_expansion]
  calc
    _ ≤ ∑ k : RodMode, ∑ i : Anchor, x i*(upper e i k : ℝ) :=
      Finset.sum_le_sum fun k _ => term_upper e k x hx
    _ = ∑ i : Anchor, x i*(∑ k : RodMode, (upper e i k : ℝ)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i : Anchor, x i*(9/50:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hx.1 i)
      have h := (Rat.cast_le (K := ℝ)).mpr (checked.2.2.1 e i)
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using h
    _ = _ := by rw [← Finset.sum_mul,hx.2,one_mul]

theorem quadratic_error (D E θ : Anchor → ℝ) :
    |HarmonicFourier.quadratic D θ-HarmonicFourier.quadratic E θ| ≤
      HarmonicTensorBounds.mass (HarmonicTensorBounds.quadratic D-
        HarmonicTensorBounds.quadratic E) := by
  have hid : HarmonicFourier.quadratic D θ-HarmonicFourier.quadratic E θ =
      ∑ p : Anchor × Anchor,
        (HarmonicTensorBounds.quadratic D p-HarmonicTensorBounds.quadratic E p)*
          Real.cos (θ p.1-θ p.2) := by
    simp only [HarmonicFourier.quadratic,Fintype.sum_prod_type,sub_mul,
      Finset.sum_sub_distrib,HarmonicTensorBounds.quadratic,HarmonicTensorBounds.tensor]
  rw [hid]
  simpa only [mul_one,Pi.sub_apply] using HarmonicTensorBounds.pairing_bound
    (HarmonicTensorBounds.quadratic D-HarmonicTensorBounds.quadratic E)
    (fun p => Real.cos (θ p.1-θ p.2)) 1 (fun p => Real.abs_cos_le_one _)

/-- All 44 true harmonic rods stay inside the variance lemma's monotonic
range on the full closed domain. The exact-root response error is included. -/
theorem true_rod_upper (e : Edge) (x : Anchor → ℝ) (hx : AngleSimplex.Simplex x) :
    sqDist (harmonic (fun j =>
      (Real.cos (AngleSimplex.angle x j),Real.sin (AngleSimplex.angle x j))) (edges e).1)
      (harmonic (fun j =>
      (Real.cos (AngleSimplex.angle x j),Real.sin (AngleSimplex.angle x j))) (edges e).2) ≤
        2*radius^2 := by
  change sqDist (HarmonicFourier.realization matrix (AngleSimplex.angle x) (edges e).1)
    (HarmonicFourier.realization matrix (AngleSimplex.angle x) (edges e).2) ≤ _
  rw [HarmonicFourier.rod_quadratic]
  have he := quadratic_error (difference e) (fun j => (proposalDifference e j : ℝ))
    (AngleSimplex.angle x)
  have ht := (HarmonicTensorBounds.rod_tensor_errors (difference e)
    (fun j => (proposalDifference e j : ℝ)) epsilon (by norm_num [epsilon])
    (difference_mass e) (proposal_difference_mass e) (difference_error e)).1
  have hu := (abs_le.mp (he.trans ht)).2
  have hp := proposal_upper e x hx
  have hm : (9/50:ℝ) ≤ 2*(proposalTarget : ℝ)-1/100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr checked.2.2.2
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using h
  have htarget := (abs_le.mp target_bounds.2.2).1
  change HarmonicFourier.quadratic (difference e) (AngleSimplex.angle x) ≤ _
  norm_num [epsilon] at hu htarget
  linarith only [hu,hp,hm,htarget]

end DiskCovering.N14.Candidate.RodBounds
