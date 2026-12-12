module

public import DiskCovering.N14.Lower.Candidate.Fourier
public import DiskCovering.Energy.Analytic.LinearCosineEnvelope
meta import DiskCovering.N14.Lower.Candidate.Fourier
meta import DiskCovering.Energy.Analytic.LinearCosineEnvelope

@[expose] public section
namespace DiskCovering.N14.Lower.Candidate.RodBounds
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial Exact.Interval DiskCovering.N14.Lower.Candidate.Response
abbrev RodMode := Fin 46

def modeIndex (k : RodMode) : DiskCovering.N14.Lower.Candidate.ActualCertificate.Mode := DiskCovering.N14.Lower.Candidate.CertificateData.rodModeIndices[k.val]!
def frequency (k : RodMode) : Anchor → ℤ := DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency (modeIndex k)
def coefficient (e : Edge) (k : RodMode) : ℚ :=
  ((DiskCovering.N14.Lower.Candidate.CertificateData.rodNumerators[k.val]!)[e.val]! : ℚ)/DiskCovering.N14.Lower.Candidate.CertificateData.rodDenominator
def pairIndex (p : Anchor × Anchor) : RodMode := DiskCovering.N14.Lower.Candidate.CertificateData.pairMap[p.1.val*10+p.2.val]!
def rawCoefficient (e : Edge) (p : Anchor × Anchor) : ℚ :=
  proposalDifference e p.1*proposalDifference e p.2

def upper (e : Edge) (i : Anchor) (k : RodMode) : ℚ :=
  let m := modeIndex k
  if (DiskCovering.N14.Lower.Candidate.ActualCertificate.radiusClass m).val=0 then coefficient e k
  else DiskCovering.Energy.Analytic.LinearCosineEnvelope.vertexUpper (coefficient e k) (DiskCovering.N14.Lower.Candidate.ActualCertificate.code m i)
    (DiskCovering.N14.Lower.Candidate.ActualCertificate.phaseWitness m).cosine (DiskCovering.N14.Lower.Candidate.ActualCertificate.phaseWitness m).sine
    (DiskCovering.N14.Lower.Candidate.ActualCertificate.radiusBox m)

def Checks : Prop :=
  (∀ p : Anchor × Anchor, DiskCovering.N14.Lower.Candidate.Fourier.pairFrequency p=frequency (pairIndex p) ∨
    DiskCovering.N14.Lower.Candidate.Fourier.pairFrequency p= -frequency (pairIndex p)) ∧
  (∀ e : Edge, ∀ k : RodMode, coefficient e k=
    ∑ p : Anchor × Anchor, if pairIndex p=k then rawCoefficient e p else 0) ∧
  (∀ e : Edge, ∀ i : Anchor, ∑ k : RodMode, upper e i k ≤ (9/50:ℚ)) ∧
  (9/50:ℚ) ≤ 2*proposalTarget-1/100

instance : Decidable Checks := by unfold Checks; infer_instance

def check : Bool := decide Checks

theorem actual_check : check=true := by native_decide
private theorem checked : Checks := of_decide_eq_true actual_check

theorem proposal_expansion (e : Edge) (θ : Anchor → ℝ) :
    DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (fun j => (proposalDifference e j : ℝ)) θ =
      evaluate (fun k j => (frequency k j : ℝ)) (fun k => (coefficient e k : ℝ)) θ := by
  have h := evaluate_grouped frequency DiskCovering.N14.Lower.Candidate.Fourier.pairFrequency pairIndex (coefficient e)
    (rawCoefficient e) (checked.2.1 e) checked.1 θ
  rw [h]
  simp only [DiskCovering.N14.Lower.Candidate.Fourier.pair_phase,rawCoefficient,Rat.cast_mul,Fintype.sum_prod_type,
    DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic]

theorem term_upper (e : Edge) (k : RodMode) (x : Anchor → ℝ)
    (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x) :
    (coefficient e k : ℝ)*Real.cos
      (phase (fun j => (frequency k j : ℝ)) (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x)) ≤
        ∑ i : Anchor, x i*(upper e i k : ℝ) := by
  let m := modeIndex k
  have hm := of_decide_eq_true DiskCovering.N14.Lower.Candidate.ActualCertificate.phase_actual_check
  by_cases hz : (DiskCovering.N14.Lower.Candidate.ActualCertificate.radiusClass m).val=0
  · have hf : DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency m=0 := (hm.1 m).2.2.2.2.2.2.2 hz
    simp only [upper,show modeIndex k=m from rfl,ite_eq_left hz]
    rw [← Finset.sum_mul,hx.2,one_mul]
    simp [frequency,show modeIndex k=m from rfl,hf,phase]
  · have hc := hm.1 m
    have hco : Contains (DiskCovering.N14.Lower.Candidate.ActualCertificate.phaseWitness m).cosine
        (Real.cos (DiskCovering.N14.Lower.Candidate.ActualCertificate.center m)) := by
      simpa only [hc.1,DiskCovering.N14.Lower.Candidate.ActualCertificate.center] using
        DiskCovering.N14.Lower.Candidate.ActualCertificate.witness_cos _ hc.2.2.1
    have hsi : Contains (DiskCovering.N14.Lower.Candidate.ActualCertificate.phaseWitness m).sine
        (Real.sin (DiskCovering.N14.Lower.Candidate.ActualCertificate.center m)) := by
      simpa only [hc.1,DiskCovering.N14.Lower.Candidate.ActualCertificate.center] using
        DiskCovering.N14.Lower.Candidate.ActualCertificate.witness_sin _ hc.2.2.1
    rw [show frequency k=DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency m from rfl,
      DiskCovering.N14.Lower.Candidate.ActualCertificate.centered m x hx]
    apply DiskCovering.Energy.Analytic.LinearCosineEnvelope.upper_of_vertex_bounds x
      (fun i => DiskCovering.N14.Lower.Candidate.ActualCertificate.phaseRadius m*(DiskCovering.N14.Lower.Candidate.ActualCertificate.code m i : ℝ))
      (fun i => (upper e i k : ℝ)) hx.1 hx.2 (coefficient e k)
      (DiskCovering.N14.Lower.Candidate.ActualCertificate.center m) (DiskCovering.N14.Lower.Candidate.ActualCertificate.phaseRadius m)
    · intro i
      have hb : |(DiskCovering.N14.Lower.Candidate.ActualCertificate.code m i : ℝ)| ≤ 1 := by
        exact_mod_cast hc.2.2.2.2.2.2.1 i
      rw [abs_mul,abs_of_nonneg (DiskCovering.N14.Lower.Candidate.ActualCertificate.radius_range m).1]
      simpa using mul_le_mul_of_nonneg_left hb (DiskCovering.N14.Lower.Candidate.ActualCertificate.radius_range m).1
    · intro i
      simp only [upper,show modeIndex k=m from rfl,ite_eq_right hz]
      simpa only [Rat.cast_intCast] using DiskCovering.Energy.Analytic.LinearCosineEnvelope.vertexUpper_sound
        (coefficient e k) (DiskCovering.N14.Lower.Candidate.ActualCertificate.code m i) hco hsi
          (DiskCovering.N14.Lower.Candidate.ActualCertificate.radius_contains m) (DiskCovering.N14.Lower.Candidate.ActualCertificate.radius_range m).1

theorem proposal_upper (e : Edge) (x : Anchor → ℝ) (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x) :
    DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (fun j => (proposalDifference e j : ℝ))
      (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x) ≤ (9/50:ℝ) := by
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
    |DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic D θ-DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic E θ| ≤
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.mass (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic D-
        DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic E) := by
  have hid : DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic D θ-DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic E θ =
      ∑ p : Anchor × Anchor,
        (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic D p-DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic E p)*
          Real.cos (θ p.1-θ p.2) := by
    simp only [DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic,Fintype.sum_prod_type,sub_mul,
      Finset.sum_sub_distrib,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.tensor]
  rw [hid]
  simpa only [mul_one,Pi.sub_apply] using DiskCovering.Energy.Harmonic.HarmonicTensorBounds.pairing_bound
    (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic D-DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic E)
    (fun p => Real.cos (θ p.1-θ p.2)) 1 (fun p => Real.abs_cos_le_one _)

/-- All 44 true harmonic rods stay inside the variance lemma's monotonic
range on the full closed domain. The exact-root response error is included. -/
theorem true_rod_upper (e : Edge) (x : Anchor → ℝ) (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x) :
    sqDist (harmonic (fun j =>
      (Real.cos (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x j),Real.sin (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x j))) (edges e).1)
      (harmonic (fun j =>
      (Real.cos (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x j),Real.sin (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x j))) (edges e).2) ≤
        2*radius^2 := by
  change sqDist (DiskCovering.Energy.Harmonic.HarmonicFourier.realization matrix (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x) (edges e).1)
    (DiskCovering.Energy.Harmonic.HarmonicFourier.realization matrix (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x) (edges e).2) ≤ _
  rw [DiskCovering.Energy.Harmonic.HarmonicFourier.rod_quadratic]
  have he := quadratic_error (difference e) (fun j => (proposalDifference e j : ℝ))
    (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x)
  have ht := (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.rod_tensor_errors (difference e)
    (fun j => (proposalDifference e j : ℝ)) epsilon (by norm_num [epsilon])
    (difference_mass e) (proposal_difference_mass e) (difference_error e)).1
  have hu := (abs_le.mp (he.trans ht)).2
  have hp := proposal_upper e x hx
  have hm : (9/50:ℝ) ≤ 2*(proposalTarget : ℝ)-1/100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr checked.2.2.2
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using h
  have htarget := (abs_le.mp target_bounds.2.2).1
  change DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (difference e) (DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x) ≤ _
  norm_num [epsilon] at hu htarget
  linarith only [hu,hp,hm,htarget]

end DiskCovering.N14.Lower.Candidate.RodBounds
