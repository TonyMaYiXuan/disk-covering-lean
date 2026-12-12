module

public import DiskCovering.N23.Lower.Candidate.SourceBinding
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N23.Lower.Candidate.SourceBinding
meta import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The integer aggregation gate is kept separate from the scalar and
matrix checks. All 50,850 raw terms are read from the original 99-rod
tensor; the 5,670 numerators are never trusted without this equality. -/
namespace DiskCovering.N23.Lower.Candidate.SourceChecks
set_option maxRecDepth 100000

open DiskCovering.N23.Lower.Candidate.Modal
open Energy.Harmonic.HarmonicFourier (rawFrequency)
open scoped BigOperators

private def rawIndex : Raw ≃ Fin 50850 :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

private def rawTerms : List Raw := (List.finRange 50850).map rawIndex.symm

private theorem raw_terms_nodup : rawTerms.Nodup :=
  (List.nodup_finRange 50850).map rawIndex.symm.injective

private theorem all_raw_terms : rawTerms.toFinset = Finset.univ := by
  ext r
  simp only [rawTerms, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
    iff_true]
  exact ⟨rawIndex r, rawIndex.symm_apply_apply r⟩

private def accumulate (slot : Raw → AllMode) (value : Raw → ℤ)
    (acc : Vector ℤ 5671) : List Raw → Vector ℤ 5671
  | [] => acc
  | r::rs =>
    let i := slot r
    accumulate slot value (acc.set i.val (acc[i.val] + value r) i.isLt) rs

private theorem accumulate_at (slot : Raw → AllMode) (value : Raw → ℤ) (m : AllMode)
    (rs : List Raw) (acc : Vector ℤ 5671) :
    (accumulate slot value acc rs)[m.val] =
      acc[m.val] + (rs.map (fun r => if slot r = m then value r else 0)).sum := by
  induction rs generalizing acc with
  | nil => simp [accumulate]
  | cons r rs ih =>
    simp only [accumulate, ih, List.map_cons, List.sum_cons]
    by_cases hit : slot r = m
    · have same := congrArg (fun i : AllMode =>
          (acc.set i.val (acc[i.val] + value r) i.isLt)[m.val]) hit
      rw [same, Vector.getElem_set_self]
      simp [hit, add_assoc]
    · have ne : (slot r).val ≠ m.val := fun eq => hit (Fin.ext eq)
      rw [Vector.getElem_set_ne _ _ ne, ite_eq_right hit, zero_add]

private def rawWith (diffs : Exact.Certificate.FiniteTable.FiniteMatrix ℤ 99 15)
    (quadratic quartic : Vector ℤ 99) : Raw → ℤ := Sum.elim
  (fun p => ((List.finRange 99).map fun e => quadratic.get e *
    diffs.get e p.1 * diffs.get e p.2).sum)
  (fun p => ((List.finRange 99).map fun e => quartic.get e *
    diffs.get e p.1.1 * diffs.get e p.1.2 * diffs.get e p.2.1 * diffs.get e p.2.2).sum)

private def differences := Exact.Certificate.FiniteTable.materialize differenceNumerator
private def quadraticWeights := Vector.ofFn (fun e : Fin 99 =>
  DiskCovering.N23.Lower.Candidate.Input.weightNumerators[e.val]! * (10000-2*DiskCovering.N23.Lower.Candidate.Input.penaltyNumerators[e.val]!) *
    1152921504606846976 * DiskCovering.N23.Lower.Candidate.ModalInput.approximateSquaredRadiusNumerator)
private def quarticWeights := Vector.ofFn (fun e : Fin 99 =>
  DiskCovering.N23.Lower.Candidate.Input.weightNumerators[e.val]! * DiskCovering.N23.Lower.Candidate.Input.penaltyNumerators[e.val]!)

private theorem raw_with_eq : rawWith differences quadraticWeights quarticWeights = rawNumerator := by
  funext r
  have all : (List.finRange 99).toFinset = Finset.univ := by ext i; simp
  cases r with
  | inl p =>
    simp only [rawWith, rawNumerator, Sum.elim_inl, differences, Exact.Certificate.FiniteTable.materialize_get,
      quadraticWeights, Exact.Certificate.FiniteTable.vector_get_ofFn]
    rw [← List.sum_toFinset _ (List.nodup_finRange 99), all]
    apply Finset.sum_congr rfl
    intro e _
    ring
  | inr p =>
    simp only [rawWith, rawNumerator, Sum.elim_inr, differences, Exact.Certificate.FiniteTable.materialize_get,
      quarticWeights, Exact.Certificate.FiniteTable.vector_get_ofFn]
    rw [← List.sum_toFinset _ (List.nodup_finRange 99), all]

@[noinline] private def checkCoefficients (c : Cert) (values : Raw → ℤ) : Bool :=
  let totals := accumulate (tag c) values (Vector.replicate 5671 0) rawTerms
  (List.finRange 5670).all fun m =>
    decide (numerator c m = totals[m.val]'(by have := m.isLt; omega))

private theorem coefficient_spec (c : Cert) : checkCoefficients c rawNumerator = true ↔
    ∀ m : Mode, numerator c m =
      ∑ r : Raw, if tag c r = (⟨m.val, by omega⟩ : AllMode) then rawNumerator r else 0 := by
  have totals (m : Mode) :
      (accumulate (tag c) rawNumerator (Vector.replicate 5671 0) rawTerms)[m.val]'(by have := m.isLt; omega) =
        ∑ r : Raw, if tag c r = (⟨m.val, by omega⟩ : AllMode) then rawNumerator r else 0 := by
    rw [accumulate_at _ _ (⟨m.val, by omega⟩ : AllMode)]
    rw [Vector.getElem_replicate, zero_add, ← List.sum_toFinset _ raw_terms_nodup, all_raw_terms]
  simp only [checkCoefficients, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h m
    exact (of_decide_eq_true (h m)).trans (totals m)
  · intro h m
    exact decide_eq_true ((h m).trans (totals m).symm)

@[no_expose] def sourceCheckFast (c : Cert) : Bool :=
  decide (∀ r : Raw, rawFrequency r = allFrequency c (tag c r) ∨
    rawFrequency r = -allFrequency c (tag c r)) &&
  checkCoefficients c (rawWith differences quadraticWeights quarticWeights)

@[csimp] theorem sourceCheck_eq_fast : DiskCovering.N23.Lower.Candidate.Modal.sourceCheck = sourceCheckFast := by
  funext c
  apply Bool.eq_iff_iff.mpr
  rw [DiskCovering.N23.Lower.Candidate.Modal.sourceCheck, sourceCheckFast, raw_with_eq, Bool.and_eq_true_iff, coefficient_spec]
  constructor
  · intro h
    exact ⟨decide_eq_true (of_decide_eq_true h).1, (of_decide_eq_true h).2⟩
  · intro h
    exact decide_eq_true ⟨of_decide_eq_true h.1, h.2⟩

private theorem source_checked : sourceCheckFast DiskCovering.N23.Lower.Candidate.Modal.supplied = true := by native_decide

theorem checked : DiskCovering.N23.Lower.Candidate.Modal.sourceCheck DiskCovering.N23.Lower.Candidate.Modal.supplied = true :=
  congrFun sourceCheck_eq_fast DiskCovering.N23.Lower.Candidate.Modal.supplied |>.trans source_checked

end DiskCovering.N23.Lower.Candidate.SourceChecks
