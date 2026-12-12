module

public import DiskCovering.N30.Lower.Candidate.Bernstein.Curvature
meta import DiskCovering.N30.Lower.Candidate.Bernstein.Curvature

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein
open Root (radius)
open Geometry.Basic (length length_sq vsub)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.Exact.Interval
open scoped BigOperators

abbrev ScalarId := Fin 121
abbrev PairId := Anchor × Anchor

def scalarIndex := scalarIndexCode.decode.getD #[]
def sMode (s : ScalarId) : Bucket :=
  ⟨(scalarIndex.getD s.val 0).toNat%7381, Nat.mod_lt _ (by decide)⟩
def sRow (s : ScalarId) : Scalar := roundedModes.scalars.getD s.val default
def sTriple (s : ScalarId) (e : Rod) : Triple := (sRow s).factors.getD e.val (0,0,0)
def scalarOf (p : PairId) : ScalarId :=
  ((List.finRange 121).find? (fun s => sMode s == bucket (.inl p))).getD 0
def pairs (s : ScalarId) : List PairId :=
  (fibre (sMode s)).filterMap (fun t => match t with | .inl p => some p | .inr _ => none)
def xCoeff (s : ScalarId) (e : Rod) : ℚ :=
  ∑ p ∈ (pairs s).toFinset, differenceQ e p.1*differenceQ e p.2

theorem s_checks :
    (∀ p : PairId, sMode (scalarOf p)=bucket (.inl p)) ∧
    (∀ (s : ScalarId) (p : PairId), p ∈ pairs s ↔ scalarOf p=s) ∧
    (∀ s : ScalarId, (sRow s).masks.radius=(modeAt (sMode s)).masks.radius ∧
      (sRow s).masks.plus=(modeAt (sMode s)).masks.plus ∧
      (sRow s).masks.minus=(modeAt (sMode s)).masks.minus) := by native_decide

theorem scalar_masks (s : ScalarId) : (sRow s).masks=(modeAt (sMode s)).masks := by
  obtain ⟨a,b,c⟩ := s_checks.2.2 s
  cases h : (sRow s).masks with
  | mk r p n =>
    rw [h] at a b c
    simp only at a b c
    rw [a,b,c]

theorem xCoeff_eq (s : ScalarId) (e : Rod) :
    xCoeff s e = ∑ p : PairId, if scalarOf p=s then differenceQ e p.1*differenceQ e p.2 else 0 := by
  rw [← Finset.sum_filter]
  have h : (pairs s).toFinset = Finset.univ.filter (fun p => scalarOf p=s) := by
    ext p
    simp [s_checks.2.1]
  simp [xCoeff,h]

theorem scalar_cos (t : PairId) (θ : Anchor → ℝ) :
    Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency (sMode (scalarOf t)) i : ℝ)) θ) =
      Real.cos (θ t.1-θ t.2) := by
  have hpair := Energy.Harmonic.HarmonicFourier.raw_phase_pair t θ
  rw [s_checks.1,← hpair]
  unfold Energy.Harmonic.HarmonicFourier.rawFrequencyReal
  rcases grouping_checks.2.2.2.2 (.inl t) with hh | hh
  · have he (i : Anchor) : frequency (bucket (.inl t)) i = Energy.Harmonic.HarmonicFourier.rawFrequency (.inl t) i := by
      simpa only [integerRaw_spec,freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] using (hh i).symm
    simp [he]
  · have he (i : Anchor) : frequency (bucket (.inl t)) i = -Energy.Harmonic.HarmonicFourier.rawFrequency (.inl t) i := by
      have h := hh i
      simp only [integerRaw_spec,freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] at h
      rw [h,neg_neg]
    simp [he,Energy.Analytic.CosinePolynomial.phase,Finset.sum_neg_distrib]

theorem xCoeff_value (e : Rod) (θ : Anchor → ℝ) :
    (∑ s, (xCoeff s e : ℝ)*Real.cos (Energy.Analytic.CosinePolynomial.phase (fun i => (frequency (sMode s) i : ℝ)) θ)) =
      Energy.Harmonic.HarmonicFourier.quadratic (proposalD e) θ := by
  simp_rw [xCoeff_eq,Rat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [apply_ite,Rat.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Rat.cast_mul,differenceQ_real,scalar_cos,Fintype.sum_prod_type,Energy.Harmonic.HarmonicFourier.quadratic]

theorem scalar_envelopes : ∀ (s : ScalarId) (e : Rod),
    envelopeCheck (sMode s) (xCoeff s e) (sTriple s e)=true := by native_decide

theorem scalar_budget : ∀ e : Rod,
    ∑ s : ScalarId, epsilon (sMode s) (sTriple s e) ≤ 1/10^4 := by native_decide

theorem scalar_limits : ∀ e : Rod,
    ((roundedModes.limits.getD e.val 0 : ℚ)/10^18) ≤ (5/2:ℚ)*proposedSquare := by native_decide

def scalarRounded (e : Rod) (s : ScalarId) (i j k : Anchor) :=
  roundedQ (sMode s) (sTriple s e) (kind (sMode s) i,kind (sMode s) j,kind (sMode s) k)

theorem scalar_factor_value (s : ScalarId) (e : Rod) (i j k : Anchor) :
    (scalarFactor roundedModes (key i j k) (sRow s) e : ℝ) =
      (10^18 : ℝ)*((scalarRounded e s i j k : ℝ)+(remQ (sTriple s e) : ℝ)) := by
  simp only [scalarFactor,scalar_masks,permuted_weights,weights_pattern,scalarRounded,roundedQ,remQ,sTriple]
  push_cast
  ring

theorem scalar_reconstruct (e : Rod) (b : Index) :
    (scalarTable roundedModes b).getD e.val 0 = ∑ s : ScalarId, scalarFactor roundedModes b (sRow s) e := by
  simp [scalarTable,Array.getD_eq_getD_getElem?,e.isLt,sRow,Fin.sum_univ_def]

theorem scalar_rows (e : Rod) (i j k : Anchor) :
    ∑ s : ScalarId, ((scalarRounded e s i j k : ℝ)+(remQ (sTriple s e) : ℝ)) ≤
      (5/2 : ℝ)*(proposedSquare : ℝ)-1/100 := by
  have h := (checked_form i j k).2 e
  rw [scalar_reconstruct] at h
  have hh : (∑ s : ScalarId, (scalarFactor roundedModes (key i j k) (sRow s) e : ℝ))+10^16 ≤
      (roundedModes.limits.getD e.val 0 : ℝ) := by exact_mod_cast h
  simp_rw [scalar_factor_value] at hh
  rw [← Finset.mul_sum] at hh
  have hc : (roundedModes.limits.getD e.val 0 : ℝ)/10^18 ≤ (5/2 : ℝ)*(proposedSquare : ℝ) := by
    have bound : (((roundedModes.limits.getD e.val 0 : ℚ)/10^18 : ℚ) : ℝ) ≤
        (((5/2 : ℚ)*proposedSquare : ℚ) : ℝ) := Rat.cast_le.mpr (scalar_limits e)
    push_cast at bound
    exact bound
  linarith only [hh,hc]

theorem proposed_rod_bound (e : Rod) (base : ℝ) (x : Anchor → ℝ) (hx : ∀ i, 0≤x i) (hs : ∑ i,x i=1) :
    Energy.Harmonic.HarmonicFourier.quadratic (proposalD e) (thetaAt base x) ≤ (5/2 : ℝ)*(proposedSquare : ℝ)-99/10000 := by
  let δ (s : ScalarId) : ℝ := epsilon (sMode s) (sTriple s e)
  have hr (s : ScalarId) : |(xCoeff s e : ℝ)| * (maxRadiusQ (sMode s) : ℝ)^4/24 ≤ (remQ (sTriple s e) : ℝ) := by
    have check := scalar_envelopes s e
    unfold envelopeCheck at check
    have bound : ((|xCoeff s e| * (maxRadiusQ (sMode s))^4/24 : ℚ) : ℝ) ≤
        (remQ (sTriple s e) : ℝ) := Rat.cast_le.mpr (of_decide_eq_true check).2.1
    push_cast at bound
    exact bound
  have hh := Energy.Analytic.BernsteinCosine.scalar_upper (fun s => (xCoeff s e : ℝ)) (fun s => centerPhase (sMode s))
    (fun s => (maxRadiusQ (sMode s) : ℝ)) δ (fun s => vertexPhase (sMode s)) (scalarRounded e)
    (fun s => remQ (sTriple s e)) ((5/2 : ℝ)*(proposedSquare : ℝ)-1/100) x hx hs
    (fun s => vertex_bounded (sMode s))
    (fun s i j k => envelope_sound _ _ _ (scalar_envelopes s e) i j k) hr (scalar_rows e)
  simp_rw [← simplex_phase _ base x hs] at hh
  rw [xCoeff_value] at hh
  have he : ∑ s, δ s ≤ (1:ℝ)/10^4 := by
    have bound : ((∑ s : ScalarId, epsilon (sMode s) (sTriple s e) : ℚ) : ℝ) ≤
        ((1/10^4 : ℚ) : ℝ) := Rat.cast_le.mpr (scalar_budget e)
    push_cast at bound
    exact bound
  linarith only [he,hh]

theorem true_rod_bound (e : Rod) (base : ℝ) (x : Anchor → ℝ) (hx : ∀ i, 0≤x i) (hs : ∑ i,x i=1) :
    (length (vsub (responseAt (thetaAt base x) (rod e).1) (responseAt (thetaAt base x) (rod e).2)))^2 ≤
      5/2*radius^2 := by
  let θ := thetaAt base x
  let f := Energy.Harmonic.HarmonicTensorBounds.quadratic (actualD e) - Energy.Harmonic.HarmonicTensorBounds.quadratic (proposalD e)
  let b (p : PairId) := Real.cos (θ p.1-θ p.2)
  have herr := (Energy.Harmonic.HarmonicTensorBounds.rod_tensor_errors (actualD e) (proposalD e) (3/10^18)
    (by norm_num) (responseDifferences e).2.2 (responseDifferences e).1 (responseDifferences e).2.1).1
  have hf := Energy.Harmonic.HarmonicTensorBounds.pairing_bound f b 1 (fun i => Real.abs_cos_le_one _)
  have hh : (∑ p : PairId, f p*b p) = Energy.Harmonic.HarmonicFourier.quadratic (actualD e) θ -
      Energy.Harmonic.HarmonicFourier.quadratic (proposalD e) θ := by
    simp [f,b,Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.tensor,Energy.Harmonic.HarmonicFourier.quadratic,
      Fintype.sum_prod_type,sub_mul,Finset.sum_sub_distrib]
  rw [hh,mul_one] at hf
  rw [length_sq, responseAt, Energy.Harmonic.HarmonicFourier.realization_difference, Energy.Harmonic.HarmonicFourier.point_sqNorm]
  change Energy.Harmonic.HarmonicFourier.quadratic (actualD e) θ ≤ _
  have hrad := (abs_le.mp squared_parameters.2.2).1
  have hp := proposed_rod_bound e base x hx hs
  change Energy.Harmonic.HarmonicFourier.quadratic (proposalD e) θ ≤ _ at hp
  change Energy.Harmonic.HarmonicTensorBounds.mass f ≤ _ at herr
  linarith only [(abs_le.mp hf).2,herr,hrad,hp]

end DiskCovering.N30.Lower.Candidate.Bernstein
