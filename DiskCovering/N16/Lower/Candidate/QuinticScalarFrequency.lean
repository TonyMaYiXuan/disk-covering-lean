module

public import DiskCovering.N16.Lower.Candidate.QuinticData
meta import DiskCovering.N16.Lower.Candidate.QuinticData
public import DiskCovering.N16.Lower.Candidate.Input
meta import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
meta import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.Input
open Exact.Interval.RationalTrig

abbrev ScalarIndex := Fin 67
abbrev AnchorIndex := Fin 12

def scalarSign (m : ScalarIndex) (i : AnchorIndex) : Int :=
  if ((scalarModes m).positive / 2^i.val) % 2 = 1 then 1
  else if ((scalarModes m).negative / 2^i.val) % 2 = 1 then -1 else 0

def previousAnchor (i : AnchorIndex) : AnchorIndex :=
  ⟨(i.val + 11) % 12, Nat.mod_lt _ (by decide)⟩

def scalarFrequency (m : ScalarIndex) (i : AnchorIndex) : Int :=
  (scalarSign m i - scalarSign m (previousAnchor i)) / 2

def pairFrequency (i j : AnchorIndex) (k : AnchorIndex) : Int :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

def scalarTail (m : ScalarIndex) (i : AnchorIndex) : Int :=
  ∑ j : AnchorIndex, if i.val < j.val then scalarFrequency m j else 0

def scalarTailMin (m : ScalarIndex) : Int :=
  (List.finRange 12).foldl
    (fun z i => min z (scalarTail m (Fin.ofNat 12 i))) (scalarTail m 0)

def scalarTailMax (m : ScalarIndex) : Int :=
  (List.finRange 12).foldl
    (fun z i => max z (scalarTail m (Fin.ofNat 12 i))) (scalarTail m 0)

def scalarTailCenter (m : ScalarIndex) : ℚ :=
  ((scalarTailMin m : ℚ) + (scalarTailMax m : ℚ)) / 2

def scalarTablePhase (m : ScalarIndex) : ℚ :=
  (DiskCovering.N16.Lower.Candidate.Input.cap : ℚ) *
    (∑ i : AnchorIndex, (i.val : ℚ) * scalarFrequency m i -
      12 * scalarTailCenter m)

def scalarFrequencyMetadata (m : ScalarIndex) : Prop :=
  (∑ i : AnchorIndex, scalarFrequency m i) = 0 ∧
  (∑ i : AnchorIndex, Int.natAbs (scalarFrequency m i)) ≤ 2 ∧
  scalarTailMax m - scalarTailMin m = (scalarModes m).radius.val ∧
  (∀ i : AnchorIndex,
      2 * (scalarTailCenter m - (scalarTail m i : ℚ)) =
        (scalarSign m i : ℚ) * (scalarModes m).radius.val)

instance (m : ScalarIndex) : Decidable (scalarFrequencyMetadata m) := by
  unfold scalarFrequencyMetadata
  infer_instance

def scalarFrequencyMetadataCheck : Bool :=
  allFin (fun m : ScalarIndex => decide (scalarFrequencyMetadata m))

theorem scalarFrequencyMetadataCheck_true :
    scalarFrequencyMetadataCheck = true := by
  native_decide

theorem scalar_frequency_metadata (m : ScalarIndex) :
    (∑ i : AnchorIndex, scalarFrequency m i) = 0 ∧
    (∑ i : AnchorIndex, Int.natAbs (scalarFrequency m i)) ≤ 2 ∧
    scalarTailMax m - scalarTailMin m = (scalarModes m).radius.val ∧
    (∀ i : AnchorIndex,
      2 * (scalarTailCenter m - (scalarTail m i : ℚ)) =
        (scalarSign m i : ℚ) * (scalarModes m).radius.val) := by
  have hcheck :
      allFin (fun m : ScalarIndex => scalarFrequencyMetadata m) = true := by
    simpa only [scalarFrequencyMetadataCheck, decide_eq_true_eq] using
      scalarFrequencyMetadataCheck_true
  exact (allFin_eq_true_iff (P := scalarFrequencyMetadata)).mp hcheck m

def scalarPairShape (m : ScalarIndex) : Prop :=
  if m.val = 0 then ∀ i : AnchorIndex, scalarFrequency m i = 0 else
    ∃ i j : AnchorIndex, i.val < j.val ∧
      ∀ k : AnchorIndex, scalarFrequency m k = pairFrequency i j k

instance (m : ScalarIndex) : Decidable (scalarPairShape m) := by
  unfold scalarPairShape pairFrequency
  infer_instance

def scalarPairShapeCheck : Bool :=
  allFin (fun m : ScalarIndex => decide (scalarPairShape m))

def scalarFrequencyInjectiveCheck : Bool :=
  allFin (fun p : ScalarIndex × ScalarIndex =>
    decide (p.1 = p.2 ∨ ∃ i : AnchorIndex,
      scalarFrequency p.1 i ≠ scalarFrequency p.2 i))

def scalarPairCoverageCheck : Bool :=
  allFin (fun p : AnchorIndex × AnchorIndex =>
    decide (p.1.val < p.2.val →
      ∃ m : ScalarIndex, ∀ i : AnchorIndex,
        scalarFrequency m i = pairFrequency p.1 p.2 i))

theorem scalarPairBijectionChecks_true :
    scalarPairShapeCheck = true ∧
    scalarFrequencyInjectiveCheck = true ∧
    scalarPairCoverageCheck = true := by
  native_decide

theorem scalar_pair_shape (m : ScalarIndex) : scalarPairShape m := by
  have h := scalarPairBijectionChecks_true.1
  have h' : allFin (fun m : ScalarIndex => scalarPairShape m) = true := by
    simpa only [scalarPairShapeCheck, decide_eq_true_eq] using h
  exact (allFin_eq_true_iff (P := scalarPairShape)).mp h' m

theorem scalar_frequency_injective {m n : ScalarIndex}
    (h : scalarFrequency m = scalarFrequency n) : m = n := by
  have hcheck :
      allFin (fun p : ScalarIndex × ScalarIndex =>
        p.1 = p.2 ∨ ∃ i : AnchorIndex,
          scalarFrequency p.1 i ≠ scalarFrequency p.2 i) = true := by
    simpa only [scalarFrequencyInjectiveCheck, decide_eq_true_eq] using
      scalarPairBijectionChecks_true.2.1
  have hp := (allFin_eq_true_iff (P := fun p : ScalarIndex × ScalarIndex =>
    p.1 = p.2 ∨ ∃ i : AnchorIndex,
      scalarFrequency p.1 i ≠ scalarFrequency p.2 i)).mp hcheck (m, n)
  rcases hp with heq | ⟨i, hne⟩
  · exact heq
  · exact False.elim (hne (congrFun h i))

theorem scalar_pair_coverage (i j : AnchorIndex) (hij : i.val < j.val) :
    ∃ m : ScalarIndex, ∀ k : AnchorIndex,
      scalarFrequency m k = pairFrequency i j k := by
  have hcheck : allFin (fun p : AnchorIndex × AnchorIndex =>
      (p.1.val < p.2.val →
        ∃ m : ScalarIndex, ∀ i : AnchorIndex,
          scalarFrequency m i = pairFrequency p.1 p.2 i)) = true := by
    simpa only [scalarPairCoverageCheck, decide_eq_true_eq] using
      scalarPairBijectionChecks_true.2.2
  exact (allFin_eq_true_iff (P := fun p : AnchorIndex × AnchorIndex =>
    p.1.val < p.2.val →
      ∃ m : ScalarIndex, ∀ k : AnchorIndex,
        scalarFrequency m k = pairFrequency p.1 p.2 k)).mp hcheck (i, j) hij

def orderedPairs : List (AnchorIndex × AnchorIndex) :=
  (List.finRange 12).flatMap (fun i =>
    (List.finRange 12).filterMap (fun j =>
      if i < j then some (Fin.ofNat 12 i, Fin.ofNat 12 j) else none))

theorem orderedPairs_mem (i j : AnchorIndex) :
    (i, j) ∈ orderedPairs ↔ i.val < j.val := by
  simp [orderedPairs, List.mem_flatMap, List.mem_filterMap]

theorem pairFrequency_injective {i j k l : AnchorIndex}
    (hij : i.val < j.val) (hkl : k.val < l.val)
    (h : pairFrequency i j = pairFrequency k l) : i = k ∧ j = l := by
  have hijne : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    omega
  have hi := congrFun h i
  by_cases hik : i = k
  · subst k
    have hji : j ≠ i := hijne.symm
    have hj := congrFun h j
    by_cases hjl : j = l
    · exact ⟨rfl, hjl⟩
    · simp [pairFrequency, hji, hjl] at hj
  · by_cases hil : i = l
    · subst l
      simp [pairFrequency, hik, hijne] at hi
    · simp [pairFrequency, hik, hil, hijne] at hi

def runtimeResponseProposal : Matrix (Fin 26) (Fin 12) ℚ :=
  compiledBody% DiskCovering.N16.Lower.Candidate.Input.responseProposal

theorem runtimeResponseProposal_eq :
    runtimeResponseProposal = DiskCovering.N16.Lower.Candidate.Input.responseProposal := rfl

def runtimeEdges : Fin 54 → Fin 38 × Fin 38 :=
  compiledBody% DiskCovering.N16.Lower.Candidate.Input.edges

theorem runtimeEdges_eq : runtimeEdges = DiskCovering.N16.Lower.Candidate.Input.edges := rfl

def scalarPair (m : ScalarIndex) : Option (AnchorIndex × AnchorIndex) :=
  if m.val = 0 then none else
    orderedPairs.find? (fun p => decide (∀ i : AnchorIndex,
      scalarFrequency m i = pairFrequency p.1 p.2 i))

theorem scalarPair_of_frequency (m : ScalarIndex) (i j : AnchorIndex)
    (hm : m.val ≠ 0) (hij : i.val < j.val)
    (hf : ∀ k : AnchorIndex,
      scalarFrequency m k = pairFrequency i j k) :
    scalarPair m = some (i, j) := by
  unfold scalarPair
  rw [ite_eq_right hm]
  let pred : (AnchorIndex × AnchorIndex) → Bool := fun p =>
    decide (∀ k : AnchorIndex,
      scalarFrequency m k = pairFrequency p.1 p.2 k)
  have hp : pred (i, j) = true := by simp [pred, hf]
  have himem : (i, j) ∈ orderedPairs := (orderedPairs_mem i j).mpr hij
  have hfind : (orderedPairs.find? pred).isSome := by
    rw [List.isSome_find?]
    exact List.any_eq_true.mpr ⟨(i, j), himem, hp⟩
  cases hres : orderedPairs.find? pred with
  | none => simp [hres] at hfind
  | some q =>
    have hspec := (List.find?_eq_some_iff_append.mp hres).1
    have hqmem : q ∈ orderedPairs := by
      obtain ⟨as, bs, hlist, _⟩ := (List.find?_eq_some_iff_append.mp hres).2
      rw [hlist]
      simp
    have hqij : q.1.val < q.2.val :=
      (orderedPairs_mem q.1 q.2).mp hqmem
    have hqf : ∀ k : AnchorIndex,
        scalarFrequency m k = pairFrequency q.1 q.2 k := by
      exact of_decide_eq_true hspec
    have hpair := pairFrequency_injective hij hqij (by
      funext k
      exact (hf k).symm.trans (hqf k))
    have hq : q = (i, j) := Prod.ext hpair.1.symm hpair.2.symm
    simp [hq]

abbrev PairIndex := {p : AnchorIndex × AnchorIndex // p.1.val < p.2.val}
abbrev NonconstantScalarMode := {m : ScalarIndex // m.val ≠ 0}

private theorem scalar_pair_shape_nonzero (m : ScalarIndex) (hm : m.val ≠ 0) :
    ∃ i j : AnchorIndex, i.val < j.val ∧
      ∀ k : AnchorIndex, scalarFrequency m k = pairFrequency i j k := by
  have h := scalar_pair_shape m
  simpa [scalarPairShape, hm] using h

private theorem scalarModePairExists (m : NonconstantScalarMode) :
    ∃ p : PairIndex, ∀ k : AnchorIndex,
      scalarFrequency m.1 k = pairFrequency p.1.1 p.1.2 k := by
  obtain ⟨i, j, hij, hf⟩ := scalar_pair_shape_nonzero m.1 m.2
  exact ⟨⟨(i, j), hij⟩, hf⟩

@[no_expose] noncomputable def scalarModePair (m : NonconstantScalarMode) : PairIndex :=
  Classical.choose (scalarModePairExists m)

theorem scalarModePair_frequency (m : NonconstantScalarMode) (k : AnchorIndex) :
    scalarFrequency m.1 k =
      pairFrequency (scalarModePair m).1.1 (scalarModePair m).1.2 k :=
  Classical.choose_spec (scalarModePairExists m) k

theorem scalarModePair_injective : Function.Injective scalarModePair := by
  intro m n hmn
  apply Subtype.ext
  apply scalar_frequency_injective
  funext k
  rw [scalarModePair_frequency, scalarModePair_frequency]
  exact congrArg (fun p : PairIndex => pairFrequency p.1.1 p.1.2 k) hmn

theorem scalarModePair_surjective : Function.Surjective scalarModePair := by
  intro p
  obtain ⟨m, hmfrequency⟩ := scalar_pair_coverage p.1.1 p.1.2 p.2
  have hij : p.1.1 ≠ p.1.2 := by
    intro h
    have hval := congrArg Fin.val h
    omega
  have hnonzero : pairFrequency p.1.1 p.1.2 p.1.1 = 1 := by
    simp [pairFrequency, hij]
  have hm : m.val ≠ 0 := by
    intro hm0
    have hzero := scalar_pair_shape m
    simp [scalarPairShape, hm0] at hzero
    have hfm := hmfrequency p.1.1
    rw [hzero p.1.1, hnonzero] at hfm
    norm_num at hfm
  refine ⟨⟨m, hm⟩, ?_⟩
  apply Subtype.ext
  have hpair := pairFrequency_injective (scalarModePair ⟨m, hm⟩).2 p.2 (by
    funext k
    exact (scalarModePair_frequency ⟨m, hm⟩ k).symm.trans (hmfrequency k))
  exact Prod.ext hpair.1 hpair.2

noncomputable def scalarModePairEquiv : NonconstantScalarMode ≃ PairIndex :=
  Equiv.ofBijective scalarModePair ⟨scalarModePair_injective, scalarModePair_surjective⟩

theorem scalarPair_eq_modePair (m : NonconstantScalarMode) :
    scalarPair m.1 = some (scalarModePair m).1 :=
  scalarPair_of_frequency m.1 (scalarModePair m).1.1 (scalarModePair m).1.2
    m.2 (scalarModePair m).2 (scalarModePair_frequency m)

def proposalRow (v : Fin 38) (i : AnchorIndex) : ℚ :=
  if h : v.val < 12 then if v.val = i.val then 1 else 0
  else runtimeResponseProposal ⟨v.val-12, by omega⟩ i

def proposalDifference (e : Fin 54) (i : AnchorIndex) : ℚ :=
  proposalRow (runtimeEdges e).1 i - proposalRow (runtimeEdges e).2 i

def scalarModeCoefficient (e : Fin 54)
    (p : Option (AnchorIndex × AnchorIndex)) : ℚ :=
  match p with
  | none => ∑ i : AnchorIndex, proposalDifference e i ^ 2
  | some p => 2 * proposalDifference e p.1 * proposalDifference e p.2

def scalarModeScale : ℚ := (fixedScale : ℚ) / (tableScale : ℚ)

def scalarCoefficientApproxData (m : ScalarIndex) (e : Fin 54)
    (p : Option (AnchorIndex × AnchorIndex)) (parity cosp sinp : ℚ) : Bool :=
  let c := scalarModeCoefficient e p
  decide (
    |((scalarModes m).u e : ℚ) / scalarModeScale -
        c * parity * cosp| ≤ 1/10^9 ∧
    |((scalarModes m).v e : ℚ) / scalarModeScale +
        c * parity * sinp| ≤ 1/10^9)

def scalarCoefficientApproxAt (m : ScalarIndex) (e : Fin 54) : Bool :=
  scalarCoefficientApproxData m e (scalarPair m)
    (if (scalarTailMin m + scalarTailMax m) % 2 = 0 then 1 else -1)
    (cosTaylor (scalarTablePhase m)) (sinTaylor (scalarTablePhase m))

def scalarModeCoefficientApproxCheck (m : ScalarIndex) : Bool :=
  let p := scalarPair m
  let phase := scalarTablePhase m
  let parity : ℚ := if (scalarTailMin m + scalarTailMax m) % 2 = 0 then 1 else -1
  let cosp := cosTaylor phase
  let sinp := sinTaylor phase
  allFin (fun e : Fin 54 => decide
    (scalarCoefficientApproxData m e p parity cosp sinp = true))

def scalarCoefficientApproxCheck : Bool :=
  allFin (fun m : ScalarIndex => decide (scalarModeCoefficientApproxCheck m = true))

theorem scalarCoefficientApprox_sample_constant :
    scalarCoefficientApproxAt ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by
  native_decide

theorem scalarCoefficientApprox_sample_pair :
    scalarCoefficientApproxAt ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
  native_decide

theorem scalarCoefficientApproxCheck_true :
    scalarCoefficientApproxCheck = true := by
  native_decide

theorem scalar_coefficient_approximation (m : ScalarIndex) (e : Fin 54) :
    scalarCoefficientApproxAt m e = true := by
  have hOuter :
      allFin (fun m : ScalarIndex => scalarModeCoefficientApproxCheck m = true) = true := by
    simpa only [scalarCoefficientApproxCheck, decide_eq_true_eq] using
      scalarCoefficientApproxCheck_true
  have hm := (allFin_eq_true_iff
    (P := fun m : ScalarIndex => scalarModeCoefficientApproxCheck m = true)).mp
      hOuter m
  have hInner :
      allFin (fun e : Fin 54 =>
        scalarCoefficientApproxData m e (scalarPair m) (if
          (scalarTailMin m + scalarTailMax m) % 2 = 0 then 1 else -1)
          (cosTaylor (scalarTablePhase m)) (sinTaylor (scalarTablePhase m)) = true) = true := by
    simpa only [scalarModeCoefficientApproxCheck, decide_eq_true_eq] using hm
  simpa only [scalarCoefficientApproxAt] using
    (allFin_eq_true_iff (P := fun e : Fin 54 =>
      scalarCoefficientApproxData m e (scalarPair m) (if
        (scalarTailMin m + scalarTailMax m) % 2 = 0 then 1 else -1)
        (cosTaylor (scalarTablePhase m)) (sinTaylor (scalarTablePhase m)) = true)).mp
      hInner e

end DiskCovering.N16.Lower.Candidate.QuinticScalarFrequency
