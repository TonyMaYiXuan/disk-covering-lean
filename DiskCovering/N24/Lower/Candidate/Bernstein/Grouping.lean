module

public import DiskCovering.N24.Lower.Candidate.Bernstein.Source
public import DiskCovering.Energy.Analytic.CosineGroupingReal
meta import DiskCovering.N24.Lower.Candidate.Bernstein.Source
meta import DiskCovering.Energy.Analytic.CosineGroupingReal

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open scoped BigOperators
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.Energy.Analytic.CosinePolynomial DiskCovering.Energy.Harmonic.HarmonicTensorBounds
abbrev Raw := RawMode 15

def atCoord (m : HessianMode) (i : Anchor) : Int :=
  (m.frequency.map (fun v => if v.1=i then v.2 else 0)).sum

def units (m : HessianMode) (s : Int) : List Anchor :=
  m.frequency.flatMap (fun p => List.replicate ((s*p.2).toNat) p.1)

def quartets (a b c d : Anchor) : List Raw :=
  [Sum.inr ((a,c),(b,d)),Sum.inr ((b,c),(a,d)),Sum.inr ((a,d),(b,c)),Sum.inr ((b,d),(a,c)),
   Sum.inr ((c,a),(d,b)),Sum.inr ((d,a),(c,b)),Sum.inr ((c,b),(d,a)),Sum.inr ((d,b),(c,a))]

def allPairs : List (Anchor × Anchor) := (List.finRange 15).flatMap fun i =>
  (List.finRange 15).map fun j => (i,j)

def allRaw : List Raw :=
  allPairs.map Sum.inl ++ allPairs.flatMap (fun p => allPairs.map (fun q => Sum.inr (p,q)))

def rawId : Raw → Nat
  | .inl (i,j) => 15*i.val+j.val
  | .inr ((i,j),(k,l)) => 225+((15*i.val+j.val)*15+k.val)*15+l.val

def rawOrder (a b : Raw) := decide (rawId a ≤ rawId b)

def constantBucket := allRaw.filter (fun r => decide (∀ i, rawFrequency r i=0))

/-- Signed quartets retain repetitions in the physical Fourier expansion, with
the duplicate permutations removed inside each fixed frequency orbit. -/
def bucket (m : HessianMode) : List Raw :=
  match units m 1,units m (-1) with
  | [],[] => constantBucket
  | [a],[b] => [Sum.inl (a,b),Sum.inl (b,a)] ++
      (List.finRange 15).flatMap (fun i => (quartets a i b i).eraseDups)
  | [a,b],[c,d] => (quartets a b c d).eraseDups
  | _,_ => []

def pairProduct (r : Anchor × Anchor) (e : Rod) : ℚ := proposal.dyadic e r.1 * proposal.dyadic e r.2

def rawCoefficient : Raw → ℚ
  | .inl p => (4/5 : ℚ)*∑ e, proposal.weight e*pairProduct p e
  | .inr (p,q) => ((1/10 : ℚ)/proposal.target)*
      ∑ e, proposal.weight e*(pairProduct p e * pairProduct q e)

def coeff (m : HessianMode) : ℚ := ((bucket m).map rawCoefficient).sum

def hModes := source.hessian.toList

set_option maxRecDepth 10000 in
theorem partition_checked :
    (hModes.flatMap bucket).mergeSort rawOrder=allRaw.mergeSort rawOrder := by native_decide

set_option maxRecDepth 10000 in
theorem frequencies_checked : hModes.all (fun m => (bucket m).all fun r =>
    decide ((∀ i, rawFrequency r i=atCoord m i) ∨
      (∀ i, rawFrequency r i= -atCoord m i)))=true := by native_decide

theorem raw_cast (r : Raw) : (rawCoefficient r : ℝ) = modelCoefficients proposal r := by
  rcases r with p|⟨p,q⟩ <;>
    simp [rawCoefficient,pairProduct,modelCoefficients,weights,rows,quadraticMoment,quarticMoment,
      weighted,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quadratic,DiskCovering.Energy.Harmonic.HarmonicTensorBounds.quartic,tensor]

noncomputable def modePhase (m : HessianMode) (θ : Anchor → ℝ) := DiskCovering.Energy.Analytic.CosinePolynomial.phase (fun i => (atCoord m i : ℝ)) θ

theorem mode_test (m : HessianMode) (hm : m∈hModes) (r : Raw) (hr : r∈bucket m) (θ h : Anchor → ℝ) :
    Real.cos (DiskCovering.Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal r) θ)*(DiskCovering.Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal r) h)^2 =
      Real.cos (modePhase m θ)*(modePhase m h)^2 := by
  have checks := List.all_eq_true.mp frequencies_checked m hm
  have freq := List.all_eq_true.mp checks r hr
  obtain hp | hn := of_decide_eq_true freq
  · simp [modePhase,DiskCovering.Energy.Analytic.CosinePolynomial.phase,rawFrequencyReal,hp]
  · simp [modePhase,DiskCovering.Energy.Analytic.CosinePolynomial.phase,rawFrequencyReal,hn,neg_mul,Finset.sum_neg_distrib]

theorem flat_sum {A B : Type*} (L : List A) (b : A → List B) (f : B → ℝ) :
    ((L.flatMap b).map f).sum = (L.map (fun a => ((b a).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem pair_sum (f : Anchor × Anchor → ℝ) : (allPairs.map f).sum=∑ p, f p := by
  simp [allPairs,flat_sum,List.map_map,Function.comp_def,← Fin.sum_univ_def,Fintype.sum_prod_type]

private theorem raw_sum (f : Raw → ℝ) : (allRaw.map f).sum = ∑ r, f r := by
  rw [Fintype.sum_sum_type]
  simp only [allRaw,List.map_append,List.sum_append,flat_sum,List.map_map,
    Function.comp_apply,pair_sum,Fintype.sum_prod_type]

set_option maxRecDepth 10000 in
theorem grouped_second (θ h : Anchor → ℝ) :
    second rawFrequencyReal (modelCoefficients proposal) θ h =
      (hModes.map fun m => -(coeff m : ℝ)*Real.cos (modePhase m θ)*(modePhase m h)^2).sum := by
  let f (r : Raw) := -modelCoefficients proposal r*Real.cos (DiskCovering.Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal r) θ)*
    (DiskCovering.Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal r) h)^2
  have pp := List.mergeSort_perm allRaw rawOrder
  rw [← partition_checked] at pp
  have hp := (List.mergeSort_perm _ rawOrder).symm.trans pp
  have heq := (hp.map f).sum_eq
  rw [flat_sum] at heq
  change (∑ r, f r) = _
  rw [←raw_sum f,←heq]
  congr 1
  apply List.map_congr_left
  intro m hm
  let a := Real.cos (modePhase m θ)*(modePhase m h)^2
  have inner : (bucket m).map f = (bucket m).map (fun r => (rawCoefficient r:ℝ)*(-a)) := by
    apply List.map_congr_left
    intro r hr
    change -modelCoefficients proposal r*Real.cos (DiskCovering.Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal r) θ)*
      (DiskCovering.Energy.Analytic.CosinePolynomial.phase (rawFrequencyReal r) h)^2 = _
    rw [mul_assoc,mode_test m hm r hr θ h,raw_cast]
    dsimp [a]
    ring
  rw [inner,List.sum_map_mul_right]
  simp [coeff, a]
  let mass : ℝ := ((bucket m).map fun r => (rawCoefficient r : ℝ)).sum
  change mass * (Real.cos (modePhase m θ) * modePhase m h ^ 2) =
    mass * Real.cos (modePhase m θ) * modePhase m h ^ 2
  exact (mul_assoc _ _ _).symm

end DiskCovering.N24.Lower.Candidate.Bernstein
