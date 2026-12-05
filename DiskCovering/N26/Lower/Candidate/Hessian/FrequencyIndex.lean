module

public import DiskCovering.N26.Lower.Candidate.Hessian.Checked
public import DiskCovering.N26.Lower.Candidate.ResponseData
public import DiskCovering.N26.Lower.Candidate.Hessian.Grouped
meta import DiskCovering.N26.Lower.Candidate.Hessian.Grouped

@[expose] public section

namespace DiskCovering.N26.Candidate.Hessian
open scoped BigOperators
open HarmonicFourier

abbrev Raw := RawMode 16
abbrev Bucket := Fin 7381

def rawVector : Raw → Anchor → Int
  | .inl (a,b), i => (if i=a then 1 else 0) - (if i=b then 1 else 0)
  | .inr ((a,b),(c,d)), i => ((if i=a then 1 else 0) - (if i=b then 1 else 0)) +
      ((if i=c then 1 else 0) - (if i=d then 1 else 0))

theorem rawVector_eq (m : Raw) : rawVector m=rawFrequency m := by
  funext i
  cases m with
  | inl q => simp [rawVector,rawFrequency,pairFrequency,Pi.single_apply]
  | inr q => simp [rawVector,rawFrequency,pairFrequency,fourthFrequency,Pi.single_apply]

def modeArray := actual.modes.toArray

def pocket (m : Mode) (i : Anchor) : Int :=
  (m.frequency.map fun e => if e.1=i.val then e.2 else 0).sum

def key (u : Anchor → Int) : Nat :=
  (List.finRange 16).foldl (fun z i => 5*z+(u i+2).toNat) 0

def keys : Array Nat := modeArray.map fun m => key (pocket m)

def chooseSign (u : Anchor → Int) : Anchor → Int :=
  match (List.finRange 16).find? (fun i => u i != 0) with
  | none => u
  | some j => if 0<u j then u else fun i => -u i

def lookup (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 7380
  | n+1, l, r =>
    if r≤l then 7380 else
      let mid := (l+r)/2
      let v := keys.getD mid 0
      if q=v then mid else if q<v then lookup q n l mid else lookup q n (mid+1) r

def index (m : Raw) : Bucket :=
  ⟨lookup (key (chooseSign (rawVector m))) 16 0 7380 % 7381,Nat.mod_lt _ (by decide)⟩

def frequency (j : Bucket) (i : Anchor) : Int :=
  if j.val<7380 then pocket (modeArray.getD j.val default) i else 0

private theorem signed_rows : ∀ m : Raw, let j := index m
    (∀ i, rawVector m i=frequency j i) ∨ (∀ i, rawVector m i= -frequency j i) := by native_decide

theorem signed_index (m : Raw) :
    rawFrequency m=frequency (index m) ∨ rawFrequency m= -(frequency (index m)) := by
  rw [←rawVector_eq]
  rcases signed_rows m with hp|hn
  · exact Or.inl (funext hp)
  · exact Or.inr (funext hn)

def coordNum (e : Rod) (j : Anchor) : Int :=
  ((Response.proposal.rows.getD e.val []).map fun x => if x.1=j.val then x.2 else 0).sum

def denom : Int := 7*Response.proposal.squared*(2^60)^4

def tensorNum (d : Rod → Anchor → Int) (w : Rod → Int) : Raw → Int
  | .inl (i,j) => 5*Response.proposal.squared*2^60*(∑ e, w e*d e i*d e j)
  | .inr ((i,j),(k,l)) => ∑ e, w e*d e i*d e j*d e k*d e l

def rawTerms (d : Rod → Anchor → Int) (w : Rod → Int) : List (Nat×Int) :=
  ((List.finRange 16).flatMap fun i => (List.finRange 16).map fun j =>
    ((index (.inl (i,j))).val,tensorNum d w (.inl (i,j)))) ++
  ((List.finRange 16).flatMap fun i => (List.finRange 16).flatMap fun j =>
    (List.finRange 16).flatMap fun k => (List.finRange 16).map fun l =>
      ((index (.inr ((i,j),(k,l)))).val,tensorNum d w (.inr ((i,j),(k,l)))))

def coefficientNumerators : Array Int :=
  let d := FiniteTable.materialize coordNum
  let w := Vector.ofFn fun e : Rod => Response.proposal.weights.getD e.val 0
  SparseAccum.sparseFold (Array.replicate 7381 0) (rawTerms d.get w.get)

def packedCoefficient (j : Bucket) : ℚ :=
  (coefficientNumerators.getD j.val 0 : ℚ)/(denom:ℚ)

theorem numerator_projection (j : Bucket) :
    coefficientNumerators.getD j.val 0 = SparseAccum.sparseProjection
      (rawTerms coordNum (fun e : Rod => Response.proposal.weights.getD e.val 0)) j.val := by
  dsimp only [coefficientNumerators]
  rw [FiniteTable.materialize_get,FiniteTable.vector_get_ofFn,SparseAccum.sparseFold_read]
  · simp [Array.getD_eq_getD_getElem?,j.isLt]
  · simp

end DiskCovering.N26.Candidate.Hessian

namespace DiskCovering.N26.Candidate.Hessian
open scoped BigOperators
open HarmonicFourier
noncomputable section

private theorem flat_project {I : Type} (l : List I) (f : I → List (Nat×Int)) (j : Nat) :
    SparseAccum.sparseProjection (l.flatMap f) j =
      (l.map fun i => SparseAccum.sparseProjection (f i) j).sum := by
  induction l with
  | nil => simp [SparseAccum.sparseProjection]
  | cons i t ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    simpa only [SparseAccum.sparseProjection,List.map_append,List.sum_append]
      using congrArg (fun z => SparseAccum.sparseProjection (f i) j+z) ih

theorem numerator_sum (j : Bucket) : coefficientNumerators.getD j.val 0 =
    ∑ m : Raw, if index m=j then tensorNum coordNum (fun e => Response.proposal.weights.getD e.val 0) m else 0 := by
  rw [numerator_projection,Fintype.sum_sum_type]
  unfold rawTerms
  have split (a b : List (Nat×Int)) : SparseAccum.sparseProjection (a++b) j.val =
      SparseAccum.sparseProjection a j.val+SparseAccum.sparseProjection b j.val := by simp [SparseAccum.sparseProjection]
  rw [split]
  simp_rw [flat_project]
  simp only [SparseAccum.sparseProjection,Function.comp_apply,List.finRange,List.map_ofFn,List.sum_ofFn,
    Fintype.sum_prod_type,Fin.ext_iff]

private theorem original_response : ∀ (e : Rod) (j : Anchor),
    Response.coord Response.proposal e j=(coordNum e j : ℚ)/(2^60 : ℚ) := by native_decide

theorem rawCoeff (m : Raw) :
    ((tensorNum coordNum (fun e => Response.proposal.weights.getD e.val 0) m:ℤ):ℝ)/(denom:ℝ) =
    moments (fun e => (Response.weight Response.proposal e:ℝ))
      (fun e j => (Response.coord Response.proposal e j:ℝ)) (Response.target Response.proposal) m := by
  have ts : Response.proposal.squared ≠ 0 := by native_decide
  have t : (Response.proposal.squared:ℝ) ≠ 0 := by exact_mod_cast ts
  rcases m with ⟨i,j⟩|⟨⟨i,j⟩,⟨k,l⟩⟩ <;>
    simp only [tensorNum,denom,moments,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,
      HarmonicTensorBounds.quadraticMoment,HarmonicTensorBounds.quarticMoment,HarmonicTensorBounds.weighted,
      HarmonicTensorBounds.quadratic,HarmonicTensorBounds.quartic,HarmonicTensorBounds.tensor,
      Response.weight,original_response,Response.target,coordNum,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  all_goals
    simp only [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    field_simp [t]

theorem packed_sum (θ h : Anchor → ℝ) :
    (∑ j : Bucket, (packedCoefficient j:ℝ)*directionalFactor (frequency j) θ h) =
      groupedSecond proposalCoeffs θ h := by
  rw [proposal_second_eq]
  unfold packedCoefficient
  simp_rw [numerator_sum]
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold CosinePolynomial.second
  apply Finset.sum_congr rfl
  intro m _
  have htest : directionalFactor (frequency (index m)) θ h=directionalFactor (rawFrequency m) θ h := by
    rcases signed_index m with hp|hn
    · rw [hp]
    · rw [hn]
      simp [directionalFactor,integerPhase,Finset.sum_neg_distrib]
  simp only [apply_ite,Rat.cast_intCast,Rat.cast_zero,ite_div,zero_div,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [htest,rawCoeff]
  dsimp [directionalFactor,integerPhase,CosinePolynomial.phase,rawFrequencyReal]
  ring

end
end DiskCovering.N26.Candidate.Hessian
