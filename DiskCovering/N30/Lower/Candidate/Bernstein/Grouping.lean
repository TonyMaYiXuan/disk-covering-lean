module

public import DiskCovering.N30.Lower.Candidate.Bernstein.GroupingData
public import DiskCovering.N30.Lower.Candidate.Fourier
public import DiskCovering.Energy.Analytic.CosineGrouping
meta import DiskCovering.N30.Lower.Candidate.Bernstein.GroupingData
meta import DiskCovering.N30.Lower.Candidate.Fourier
meta import DiskCovering.Energy.Analytic.CosineGrouping
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Bernstein

open DiskCovering.N30.Lower.Candidate.Stress
open scoped BigOperators

abbrev Bucket := Fin 7381
abbrev Raw := Energy.Harmonic.HarmonicFourier.RawMode 16

def pairOrdinal (p : Anchor × Anchor) : Nat := 16*p.1.val+p.2.val
def ordinal : Raw → Nat
  | .inl p => pairOrdinal p
  | .inr p => 256+256*pairOrdinal p.1+pairOrdinal p.2

def unpair (i : Nat) : Anchor × Anchor :=
  (⟨i/16%16,Nat.mod_lt _ (by decide)⟩,⟨i%16,Nat.mod_lt _ (by decide)⟩)
def unordinal (i : Nat) : Raw :=
  if i<256 then .inl (unpair i) else .inr (unpair ((i-256)/256),unpair (i-256))

def rawIndex := rawIndexCode.decode.getD #[]
def bucket (t : Raw) : Bucket :=
  ⟨(rawIndex.getD (ordinal t) 0).toNat % 7381,Nat.mod_lt _ (by decide)⟩

def fibres := ((Exact.Certificate.CompactStream.parse fibreCode (Exact.Certificate.CompactStream.readMany (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat) 7381)).getD []).toArray
def fibre (m : Bucket) : List Raw := (fibres.getD m.val []).map unordinal
def modeAt (m : Bucket) : Mode := roundedModes.hessian.getD m.val default

def frequency (m : Bucket) (i : Anchor) : Int :=
  ((modeAt m).frequency.toList.map (fun p =>
    if i.val=0 then -p.2 else if p.1+1=i.val then p.2 else 0)).sum

def freqTable := DiskCovering.Exact.Certificate.FiniteTable.materialize frequency

def integerRaw (t : Raw) (i : Anchor) : Int :=
  let pair (p : Anchor × Anchor) := (if p.1=i then (1:Int) else 0) - (if p.2=i then 1 else 0)
  match t with
  | .inl p => pair p
  | .inr (p,q) => pair p + pair q

theorem integerRaw_spec (t : Raw) : integerRaw t = Energy.Harmonic.HarmonicFourier.rawFrequency t := by
  funext i
  rcases t with p|⟨p,q⟩ <;>
    simp [integerRaw,Energy.Harmonic.HarmonicFourier.rawFrequency,Energy.Harmonic.HarmonicFourier.pairFrequency,
      Energy.Harmonic.HarmonicFourier.fourthFrequency,Pi.single_apply,eq_comm]

theorem grouping_checks :
    rawIndex.size=65792 ∧ fibres.size=7381 ∧
    (∀ m, (fibre m).all (fun t => decide (bucket t=m))=true) ∧
    (∀ t, t ∈ fibre (bucket t)) ∧
    (∀ t : Raw, (∀ i, integerRaw t i = freqTable.get (bucket t) i) ∨
      (∀ i, integerRaw t i = -(freqTable.get (bucket t) i))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · native_decide
  · native_decide
  · native_decide
  · have listed : ∀ t : Raw, (fibre (bucket t)).contains t = true := by native_decide
    exact fun t => List.contains_iff_mem.mp (listed t)
  · native_decide

theorem fibre_iff (t : Raw) (m : Bucket) : t ∈ fibre m ↔ bucket t=m := by
  constructor
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp (grouping_checks.2.2.1 m) t h)
  · rintro rfl
    exact grouping_checks.2.2.2.1 t

def responseQ (v : Node) (j : Anchor) : ℚ :=
  if h : v.val<54 then Tq ⟨v.val,h⟩ j else if v.val=54+j.val then 1 else 0
def differenceQ (e : Rod) (j : Anchor) := responseQ (rod e).1 j-responseQ (rod e).2 j

theorem responseQ_real (v : Node) (j : Anchor) :
    (responseQ v j : ℝ) = full (lift Tq) v j := by
  by_cases h : v.val<54 <;> simp [responseQ,full,lift,h,apply_ite]

theorem differenceQ_real (e : Rod) (j : Anchor) : (differenceQ e j : ℝ) = proposalD e j := by
  simp [differenceQ,proposalD,Energy.Harmonic.HarmonicFourier.difference,responseQ_real]

def rawQ (t : Raw) : ℚ :=
  let pair (e : Rod) (p : Anchor×Anchor) := differenceQ e p.1*differenceQ e p.2
  match t with
  | .inl p => (7/10)*(∑ e : Rod, wBar e * pair e p)
  | .inr (p,q) => ((3/20)/proposedSquare)*(∑ e : Rod, wBar e * (pair e p*pair e q))

theorem rawQ_real (t : Raw) : (rawQ t : ℝ) = proposedCoeffs t := by
  rcases t with p | ⟨p,q⟩ <;>
    simp [rawQ,proposedCoeffs,coefficients,Energy.Harmonic.HarmonicTensorBounds.quadraticMoment,
      Energy.Harmonic.HarmonicTensorBounds.quarticMoment,Energy.Harmonic.HarmonicTensorBounds.weighted,
      Energy.Harmonic.HarmonicTensorBounds.quadratic,Energy.Harmonic.HarmonicTensorBounds.quartic,Energy.Harmonic.HarmonicTensorBounds.tensor,
      differenceQ_real]

def grouped (m : Bucket) : ℚ := ∑ t ∈ (fibre m).toFinset, rawQ t

theorem grouped_eq (m : Bucket) : grouped m = ∑ t, if bucket t=m then rawQ t else 0 := by
  rw [← Finset.sum_filter]
  have h : (fibre m).toFinset=Finset.univ.filter (fun t => bucket t=m) := by
    ext t
    simp [fibre_iff]
  simp only [grouped,h]

theorem proposed_second_grouped (θ h : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.second (fun m i => (frequency m i : ℝ)) (fun m => (grouped m : ℝ)) θ h =
      Energy.Analytic.CosinePolynomial.second Energy.Harmonic.HarmonicFourier.rawFrequencyReal proposedCoeffs θ h := by
  have hf (t : Raw) : Energy.Harmonic.HarmonicFourier.rawFrequency t = frequency (bucket t) ∨
      Energy.Harmonic.HarmonicFourier.rawFrequency t = -frequency (bucket t) := by
    rw [← integerRaw_spec]
    rcases grouping_checks.2.2.2.2 t with hh | hh
    · exact Or.inl (funext (fun i => by simpa only [freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] using hh i))
    · exact Or.inr (funext (fun i => by simpa only [freqTable,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,Pi.neg_apply] using hh i))
  unfold Energy.Harmonic.HarmonicFourier.rawFrequencyReal
  simpa only [rawQ_real] using
    Energy.Analytic.CosinePolynomial.second_grouped frequency Energy.Harmonic.HarmonicFourier.rawFrequency bucket grouped rawQ
      grouped_eq hf θ h

end DiskCovering.N30.Lower.Candidate.Bernstein
