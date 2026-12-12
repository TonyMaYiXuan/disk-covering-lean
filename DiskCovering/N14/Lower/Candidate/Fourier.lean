module

public import DiskCovering.N14.Lower.Candidate.ActualCertificate
public import DiskCovering.N14.Lower.Candidate.ResponseBounds
public import DiskCovering.Energy.Harmonic.HarmonicFourier
public import DiskCovering.Energy.Analytic.CosineComparison
meta import DiskCovering.N14.Lower.Candidate.ActualCertificate
meta import DiskCovering.N14.Lower.Candidate.ResponseBounds
meta import DiskCovering.Energy.Harmonic.HarmonicFourier
meta import DiskCovering.Energy.Analytic.CosineComparison

@[expose] public section
/-! The represented functions are the actual weighted quadratic and
quartic rod energies. The 1,081-mode table is bound to the same 44 rods and
the same proposal response by exact finite coefficient identities. -/
namespace DiskCovering.N14.Lower.Candidate.Fourier
open DiskCovering.Energy.Harmonic (targetVarianceGap)
open scoped BigOperators
open DiskCovering.Energy.Analytic.CosinePolynomial
open DiskCovering.N14.Lower.Candidate.Response
abbrev Pair := Anchor × Anchor
abbrev Raw := Pair ⊕ (Pair × Pair)
abbrev Mode := DiskCovering.N14.Lower.Candidate.ActualCertificate.Mode

def pairFrequency (p : Pair) (j : Anchor) : ℤ :=
  (if p.1=j then 1 else 0)-(if p.2=j then 1 else 0)
def rawFrequency : Raw → Anchor → ℤ
  | .inl p => pairFrequency p
  | .inr (p,q) => fun j => pairFrequency p j+pairFrequency q j
def rawNumber : Raw → ℕ
  | .inl (i,j) => i.val*10+j.val
  | .inr ((i,j),(k,l)) => 100+((i.val*10+j.val)*10+k.val)*10+l.val
def index (r : Raw) : Mode := DiskCovering.N14.Lower.Candidate.CertificateData.rawMap[rawNumber r]!

def proposalCoefficient : Raw → ℚ
  | .inl p => (2/3:ℚ)*∑ e : Edge,
      proposalWeight e*proposalDifference e p.1*proposalDifference e p.2
  | .inr (p,q) => ((1/6:ℚ)/proposalTarget)*∑ e : Edge,
      proposalWeight e*proposalDifference e p.1*proposalDifference e p.2*
        proposalDifference e q.1*proposalDifference e q.2

noncomputable def trueCoefficient : Raw → ℝ :=
  DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients weight difference (radius^2)

def Checks : Prop :=
  (∀ r : Raw, rawFrequency r=DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency (index r) ∨
    rawFrequency r= -DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency (index r)) ∧
  (∀ m : Mode, DiskCovering.N14.Lower.Candidate.ActualCertificate.coefficient m =
    ∑ r : Raw, if index r=m then proposalCoefficient r else 0) ∧
  (∀ r : Raw, ∑ i : Fin 9, (rawFrequency r i.succ)^2 ≤ 8)

instance : Decidable Checks := by unfold Checks; infer_instance

def check : Bool := decide Checks

theorem actual_check : check=true := by native_decide
private theorem checked : Checks := of_decide_eq_true actual_check

theorem pair_phase (p : Pair) (θ : Anchor → ℝ) :
    phase (fun j => (pairFrequency p j : ℝ)) θ=θ p.1-θ p.2 := by
  have h (j : Anchor) : (pairFrequency p j : ℝ)=
      (if p.1=j then 1 else 0)-(if p.2=j then 1 else 0) := by
    simp only [pairFrequency,Int.cast_sub]
    split_ifs <;> norm_num
  simp only [phase,h,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,one_mul]
  simp

theorem quartet_phase (p q : Pair) (θ : Anchor → ℝ) :
    phase (fun j => (rawFrequency (.inr (p,q)) j : ℝ)) θ =
      (θ p.1-θ p.2)+(θ q.1-θ q.2) := by
  simp only [rawFrequency,Int.cast_add,phase,add_mul,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (pair_phase p θ) (pair_phase q θ)

theorem proposalCoefficient_cast (r : Raw) : (proposalCoefficient r : ℝ)=
    DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients
      (fun e => (proposalWeight e : ℝ))
      (fun e j => (proposalDifference e j : ℝ)) proposalTarget r := by
  cases r with
  | inl p =>
    simp only [proposalCoefficient,DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients,
      Sum.elim_inl,Pi.smul_apply,smul_eq_mul,
      DiskCovering.N14.Lower.Candidate.CoefficientBounds.quadraticMoment,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.weighted,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.tensor,
      Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  | inr pq =>
    simp only [proposalCoefficient,DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients,
      Sum.elim_inr,Pi.smul_apply,smul_eq_mul,DiskCovering.N14.Lower.Candidate.CoefficientBounds.quarticMoment,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.weighted,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.tensor,
      Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_one,Rat.cast_ofNat]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem grouped_evaluate (θ : Anchor → ℝ) :
    evaluate (fun m j => (DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency m j : ℝ))
      (fun m => (DiskCovering.N14.Lower.Candidate.ActualCertificate.coefficient m : ℝ)) θ =
    evaluate (fun r j => (rawFrequency r j : ℝ))
      (fun r => (proposalCoefficient r : ℝ)) θ :=
  DiskCovering.Energy.Analytic.CosinePolynomial.evaluate_grouped DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency rawFrequency index
    DiskCovering.N14.Lower.Candidate.ActualCertificate.coefficient proposalCoefficient checked.2.1 checked.1 θ

/-- A direct tensor-sum proof; it does not rely on a certificate assertion
that some unrelated cosine function represents the geometric objective. -/
theorem raw_expansion (w : Edge → ℝ) (D : Edge → Anchor → ℝ) (t : ℝ)
    (θ : Anchor → ℝ) :
    evaluate (fun r j => (rawFrequency r j : ℝ))
      (DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients w D t) θ =
      (2/3:ℝ)*(∑ e, w e*DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (D e) θ)+
      ((1/6:ℝ)/t)*(∑ e, w e*DiskCovering.Energy.Harmonic.HarmonicFourier.quartic (D e) θ) := by
  unfold evaluate
  rw [Fintype.sum_sum_type]
  have hp (p : Pair) : phase (fun j => (rawFrequency (.inl p) j : ℝ)) θ=
      θ p.1-θ p.2 := pair_phase p θ
  simp only [DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients,Sum.elim_inl,Sum.elim_inr,
    Pi.smul_apply,smul_eq_mul,hp,quartet_phase]
  apply congrArg₂ (fun a b : ℝ => a+b)
  · simp only [DiskCovering.N14.Lower.Candidate.CoefficientBounds.quadraticMoment,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.weighted,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.tensor]
    calc
      _ = (2/3:ℝ)*(∑ p : Pair, ∑ e : Edge,
          w e*D e p.1*D e p.2*Real.cos (θ p.1-θ p.2)) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type,DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  · simp only [DiskCovering.N14.Lower.Candidate.CoefficientBounds.quarticMoment,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.weighted,
      DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.tensor]
    calc
      _ = ((1/6:ℝ)/t)*(∑ pq : Pair × Pair, ∑ e : Edge,
          w e*D e pq.1.1*D e pq.1.2*D e pq.2.1*D e pq.2.2*
            Real.cos ((θ pq.1.1-θ pq.1.2)+(θ pq.2.1-θ pq.2.2))) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro pq _
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type,DiskCovering.Energy.Harmonic.HarmonicFourier.quartic,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring

private theorem target_variance_fourier (w : Edge → ℝ) (T : Vertex → Anchor → ℝ)
    (r : ℝ) (θ : Anchor → ℝ) (hr : r≠0) (hsum : ∑ e, w e=1) :
    targetVarianceGap edges w (DiskCovering.Energy.Harmonic.HarmonicFourier.realization T θ) r (1/6) =
      evaluate (fun p j => (rawFrequency p j : ℝ))
        (DiskCovering.N14.Lower.Candidate.CoefficientBounds.strengthenedCoefficients w
          (DiskCovering.Energy.Harmonic.HarmonicFourier.difference edges T) (r^2)) θ-(5/6:ℝ)*r^2 := by
  rw [raw_expansion]
  have h := DiskCovering.Energy.Harmonic.HarmonicFourier.targetVariance_expansion edges w T θ r (1/6) hr hsum
  convert! h using 1
  ring

theorem true_evaluate (θ : Anchor → ℝ) :
    targetVarianceGap edges weight (harmonic (fun j => (Real.cos (θ j),Real.sin (θ j))))
        radius (1/6) =
      evaluate (fun r j => (rawFrequency r j : ℝ)) trueCoefficient θ-(5/6:ℝ)*radius^2 := by
  exact target_variance_fourier weight matrix radius θ Root.radius_pos.ne'
    Root.Realization.weights_sum_fin

theorem reduced_grouped (θ : Fin 9 → ℝ) :
    evaluate (fun m i => (DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency m i.succ : ℝ))
      (fun m => (DiskCovering.N14.Lower.Candidate.ActualCertificate.coefficient m : ℝ)) θ =
    evaluate (fun r i => (rawFrequency r i.succ : ℝ))
      (fun r => (proposalCoefficient r : ℝ)) θ := by
  have h := grouped_evaluate (Fin.cons 0 θ)
  have hp (a : Anchor → ℤ) :
      phase (fun j => (a j : ℝ)) (Fin.cons 0 θ) =
        phase (fun i : Fin 9 => (a i.succ : ℝ)) θ := by
    simpa only [Fin.cons_succ] using
      DiskCovering.N14.Lower.Candidate.ActualCertificate.phase_without_first a (Fin.cons 0 θ) (by simp)
  unfold evaluate at h ⊢
  simpa only [hp] using h

private theorem curvature_margin (A B Q E : ℝ) (hg : (3/10000:ℝ)*Q≤A)
    (he : |B-A|≤E*(8*Q)) (hm : E≤(1/10^12:ℝ)) (hQ : 0≤Q) :
    (1/4000:ℝ)*Q≤B := by
  have he' := he.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hlo := (abs_le.mp he').1
  norm_num at hlo
  linarith only [hg,hlo,hQ]

attribute [local irreducible] rawFrequency

theorem true_curvature (x : Anchor → ℝ) (hx : DiskCovering.N14.Lower.Candidate.AngleSimplex.Simplex x)
    (h : Fin 9 → ℝ) :
    (1/4000:ℝ)*(∑ i, (h i)^2) ≤
      second (fun r i => (rawFrequency r i.succ : ℝ)) trueCoefficient
        (fun i => DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x i.succ) h := by
  let θ : Fin 9 → ℝ := fun i => DiskCovering.N14.Lower.Candidate.AngleSimplex.angle x i.succ
  have hgroup := DiskCovering.Energy.Analytic.CosineComparison.second_eq_of_evaluate_eq
    (I := Fin 9) (M := Mode) (N := Raw)
    (fun m (i : Fin 9) => (DiskCovering.N14.Lower.Candidate.ActualCertificate.frequency m i.succ : ℝ))
    (fun m => (DiskCovering.N14.Lower.Candidate.ActualCertificate.coefficient m : ℝ))
    (fun r (i : Fin 9) => (rawFrequency r i.succ : ℝ))
    (fun r => (proposalCoefficient r : ℝ)) reduced_grouped θ h
  have hg := (DiskCovering.N14.Lower.Candidate.ActualCertificate.curvature x hx h).trans_eq hgroup
  have hf (r : Raw) : (∑ i : Fin 9, (rawFrequency r i.succ : ℝ)^2) ≤ (8:ℝ) := by
    have hi := (Int.cast_le (R := ℝ)).mpr (checked.2.2 r)
    simpa only [Int.cast_sum,Int.cast_pow,Int.cast_ofNat] using hi
  have he := DiskCovering.Energy.Analytic.CosineComparison.second_error
    (fun r i => (rawFrequency r i.succ : ℝ)) trueCoefficient
    (fun r => (proposalCoefficient r : ℝ)) θ h 8 hf
  have hm : DiskCovering.Energy.Harmonic.HarmonicTensorBounds.mass
      (trueCoefficient-(fun r => (proposalCoefficient r : ℝ))) ≤ (1/10^12:ℝ) := by
    simpa only [trueCoefficient,proposalCoefficient_cast] using DiskCovering.N14.Lower.Candidate.Response.coefficient_error
  have hs : 0 ≤ ∑ i, (h i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact curvature_margin _ _ _ _ hg he hm hs

end DiskCovering.N14.Lower.Candidate.Fourier
