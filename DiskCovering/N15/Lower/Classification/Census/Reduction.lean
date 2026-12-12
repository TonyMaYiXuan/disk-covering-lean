module

public import DiskCovering.N15.Lower.Classification.Census.Replay

@[expose] public section

/-! Complete finite reduction from every legal realized fan/ear model to
the actual candidate.  Every one of the 420 Farkas models and 156 other
tree models is discharged here.  The remaining continuous obligation is
to obtain a legal model from an arbitrary strict cover.
-/
namespace DiskCovering.N15.Lower.Classification.Census

private theorem actual_case_matrix_checked (i : Fin 157) :
    forestMatrixCheck (Residual.Forest.actualCase i) = true := by
  have hall : Residual.Forest.actualCases.toList.all forestMatrixCheck = true := by
    have h := actual_certificate_checked
    simp only [CensusCertificate.check,Bool.and_eq_true_iff] at h
    tauto
  have hi : i.val < Residual.Forest.actualCases.size := by
    rw [Residual.Forest.actual_shape.1]
    exact i.isLt
  have hmem : Residual.Forest.actualCase i ∈ Residual.Forest.actualCases.toList := by
    have heq : Residual.Forest.actualCase i = Residual.Forest.actualCases[i.val] := by
      simp [Residual.Forest.actualCase,Array.getD,hi]
    rw [heq]
    exact Array.getElem_mem_toList hi
  exact (List.all_eq_true.mp hall) _ hmem

/-- Actual tree difference hypotheses follow from the points, rods and
responsibility caps. They are not supplied by the caller independently. -/
theorem actual_case_realizes (i : Fin 157) {r : ℝ}
    (A : AngularRealization (Residual.Forest.actualCase i).model r)
    (hrU : r ≤ DiskCovering.N15.Lower.Classification.radiusMajorant) :
    Residual.Forest.Realizes (Residual.Forest.actualCase i) A.turns A.points r := by
  have hchecked := actual_case_matrix_checked i
  have hangle : angleConstraintsCheck (Residual.Forest.actualCase i).model = true :=
    (Bool.and_eq_true_iff.mp hchecked).1
  obtain ⟨masks,hsig,hg,hrows⟩ := angleConstraints_sound hangle A hrU
  have hmatrix : matrixBindingCheck (Residual.Forest.actualCase i).model.B masks
      (Residual.Forest.actualCase i).matrix = true := by
    simpa only [forestMatrixCheck,hsig] using (Bool.and_eq_true_iff.mp hchecked).2
  refine ⟨A.zero,matrixBinding_sound hmatrix A.turns A.range hrows,
    A.anchors,A.rods,A.nonnegative,?_⟩
  simpa [DiskCovering.N15.Lower.Classification.radiusMajorant,DiskCovering.N15.Lower.Classification.radiusMajorantRat] using hrU

theorem FarkasCase.excludes_angular {inputs : Array FarkasInput} {c : FarkasCase}
    (hc : c.check inputs = true) {r : ℝ} (A : AngularRealization c.model r)
    (hrU : r ≤ DiskCovering.N15.Lower.Classification.radiusMajorant) : False := by
  obtain ⟨d,hd,hB,hsig,hexcludes⟩ := FarkasCase.checked_excludes hc
  have hangle : angleConstraintsCheck c.model = true := by
    simp only [FarkasCase.check,hd,Bool.and_eq_true_iff] at hc
    tauto
  obtain ⟨masks,hs,hg,_⟩ := angleConstraints_sound hangle A hrU
  have hm : masks = d.masks := Option.some.inj (hs.symm.trans hsig)
  rw [hm] at hg
  exact hexcludes _ (GapConstraints.cast hB hg)

private theorem actual_farkas_case_checked (c : FarkasCase)
    (hc : c ∈ actualCensus.farkasCases.toList) : c.check actualFarkas.toArray = true := by
  have hall : actualCensus.farkasCases.toList.all (FarkasCase.check actualFarkas.toArray) = true := by
    have h := actual_certificate_checked
    simp only [CensusCertificate.check,Bool.and_eq_true_iff] at h
    tauto
  exact (List.all_eq_true.mp hall) _ hc

/-- The only possible realized model in the complete parameter domain is
transported to the original candidate.  This is conditional only on the
existence of a realized legal parameter model, not on any forest result. -/
theorem candidate_of_parameters (B : Nat) (p : Parameters)
    (hp : ParametersValid B p) {r : ℝ} (A : AngularRealization (model B p) r)
    (hrU : r ≤ DiskCovering.N15.Lower.Classification.radiusMajorant) :
    ∃ u : Nat → ℝ, ∃ points : Nat → Point,
      Residual.Forest.Realizes Residual.Forest.candidateCase u points r := by
  obtain ⟨row,hrow,target,htarget,htransport,hangle⟩ := actual_dispatch B p hp
  have htcheck : row.transport.check (model B p) target = true :=
    decide_eq_true htransport
  let T : AngularRealization target r := A.transport htcheck hangle
  cases hr : row.route with
  | farkas k =>
    by_cases hk : k < actualCensus.farkasCases.size
    · let c : FarkasCase := actualCensus.farkasCases[k]
      have hm : c.model = target := by
        simpa [targetModel?,hr,hk,c] using htarget
      have hc : c ∈ actualCensus.farkasCases.toList :=
        Array.getElem_mem_toList hk
      have hT : AngularRealization c.model r := by
        rw [hm]
        exact T
      exact (FarkasCase.excludes_angular (actual_farkas_case_checked c hc) hT hrU).elim
    · simp [targetModel?,hr,hk] at htarget
  | tree k =>
    by_cases hk : k < Residual.Forest.actualCases.size
    · have hk157 : k < 157 := by simpa only [Residual.Forest.actual_shape.1] using hk
      let i : Fin 157 := ⟨k,hk157⟩
      have hm : (Residual.Forest.actualCase i).model = target := by
        have hget : (Residual.Forest.actualCases[k]).model = target := by
          simpa [targetModel?,hr,hk] using htarget
        simpa [Residual.Forest.actualCase,Array.getD,i,hk] using hget
      have hT : AngularRealization (Residual.Forest.actualCase i).model r := by
        rw [hm]
        exact T
      have hreal := actual_case_realizes i hT hrU
      by_cases hn : k < 156
      · let j : Fin 156 := ⟨k,hn⟩
        have heq : (⟨j.val,by omega⟩ : Fin 157) = i := by rfl
        have h := Residual.Forest.noncandidate_excludes j
          (u := hT.turns) (p := hT.points) (r := r)
        rw [heq] at h
        exact (h hreal).elim
      · have hi : i = Residual.Forest.candidateIndex := by
          apply Fin.ext
          dsimp [i,Residual.Forest.candidateIndex]
          omega
        refine ⟨hT.turns,hT.points,?_⟩
        simpa only [hi] using hreal
    · simp [targetModel?,hr,hk] at htarget

end DiskCovering.N15.Lower.Classification.Census
