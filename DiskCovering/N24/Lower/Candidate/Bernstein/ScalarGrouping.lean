module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Grouping
public import DiskCovering.N24.Lower.Candidate.Variance
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Grouping
meta import DiskCovering.N24.Lower.Candidate.Variance

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.Energy.Harmonic.HarmonicTensorBounds DiskCovering.Energy.Analytic.CosinePolynomial
noncomputable section

private def pairKernel (θ : Anchor → ℝ) (p : Anchor × Anchor) := Real.cos (θ p.1-θ p.2)

theorem rod_error (p : Proposal) (ok : p.check=true) (θ : Anchor → ℝ) (e : Rod) :
    |sqDist (harmonic exactResponse θ (edges e).1) (harmonic exactResponse θ (edges e).2)-
      DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (rows p e) θ| ≤ 1/10^11 := by
  have hrod : sqDist (harmonic exactResponse θ (edges e).1) (harmonic exactResponse θ (edges e).2) =
      DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (trueRow e) θ :=
    rod_quadratic edges (DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse exactResponse) θ e
  rw [hrod]
  let x := trueRow e
  let y := rows p e
  have h := model_row p ok e
  change mass (x - y) ≤ 1 / 10^12 ∧ mass y ≤ 2 at h
  have hx : mass x ≤ 3 := by
    have hu := mass_le_mass_sub_add x y
    linarith [h.1,h.2]
  have hq := quadratic_error x y
  have htest := pairing_bound (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic x-DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic y)
    (pairKernel θ) 1 (fun m => Real.abs_cos_le_one _)
  have eq : DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic x θ-DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic y θ =
      ∑ a, (DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic x-DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic y) a*pairKernel θ a := by
    simp only [Fintype.sum_prod_type,DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,
      tensor,pairKernel,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [eq]
  have hu := mul_le_mul (add_le_add hx h.2) h.1 (mass_nonneg _) (by norm_num : (0:ℝ)≤3+2)
  rw [mul_one] at htest
  exact htest.trans (hq.trans (hu.trans (by norm_num)))

/-- Each scalar source row shares the actual package frequency. The constant
row contains all of the self-pairs. -/
def scalarFrequencyRows : List HessianMode :=
  hModes.filter (fun m => decide ((units m 1).length ≤ 1))

def scalarBucket (m : HessianMode) : List (Anchor × Anchor) :=
  match units m 1,units m (-1) with
  | [],[] => (List.finRange 15).map (fun i => (i,i))
  | [a],[b] => [(a,b),(b,a)]
  | _,_ => []

def rodCoeff (m : HessianMode) (e : Rod) : ℚ := ((scalarBucket m).map (fun p => pairProduct p e)).sum

def pairOrder (a b : Anchor × Anchor) := decide (15*a.1.val+a.2.val ≤ 15*b.1.val+b.2.val)

theorem scalar_partition :
    (scalarFrequencyRows.flatMap scalarBucket).mergeSort pairOrder=allPairs.mergeSort pairOrder := by
  native_decide

theorem scalar_phases : scalarFrequencyRows.map HessianMode.phase =
    source.scalar.toList.map ScalarMode.phase := by native_decide

private theorem pair_freq_ok : scalarFrequencyRows.all (fun m => (scalarBucket m).all fun p =>
    decide ((∀ i, rawFrequency (.inl p) i=atCoord m i) ∨ (∀ i, rawFrequency (.inl p) i= -atCoord m i)))=true := by
  native_decide

theorem grouped_rod (e : Rod) (θ : Anchor → ℝ) :
    DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (rows proposal e) θ =
    (scalarFrequencyRows.map (fun m => (rodCoeff m e:ℝ)*Real.cos (modePhase m θ))).sum := by
  let f := fun p : Anchor × Anchor => (pairProduct p e:ℝ)*Real.cos (θ p.1-θ p.2)
  have pp := List.mergeSort_perm allPairs pairOrder
  rw [←scalar_partition] at pp
  have hp := (List.mergeSort_perm _ pairOrder).symm.trans pp
  have he := (hp.map f).sum_eq
  rw [flat_sum] at he
  change (∑ i, ∑ j, (rows proposal e i)*(rows proposal e j)*Real.cos (θ i-θ j)) = _
  have base : (∑ i,∑ j,(rows proposal e i)*(rows proposal e j)*Real.cos (θ i-θ j))=(allPairs.map f).sum := by
    simp [pair_sum,Fintype.sum_prod_type,f,pairProduct,rows]
  rw [base,←he]
  congr 1
  apply List.map_congr_left
  intro m hm
  have eq : (scalarBucket m).map f =
      (scalarBucket m).map (fun p => (pairProduct p e:ℝ)*Real.cos (modePhase m θ)) := by
    apply List.map_congr_left
    intro p hi
    have row := List.all_eq_true.mp pair_freq_ok m hm
    have checked := List.all_eq_true.mp row p hi
    dsimp only [f]
    rw [←raw_phase_pair p θ]
    obtain ha | hb := of_decide_eq_true checked
    · simp [modePhase, DiskCovering.Energy.Analytic.CosinePolynomial.phase, rawFrequencyReal, ha]
    · simp [modePhase, DiskCovering.Energy.Analytic.CosinePolynomial.phase, rawFrequencyReal, hb, neg_mul, Finset.sum_neg_distrib]
  rw [eq,List.sum_map_mul_right]
  simp only [rodCoeff, Rat.cast_list_sum, List.map_map]
  rfl

end
end DiskCovering.N24.Lower.Candidate.Bernstein
