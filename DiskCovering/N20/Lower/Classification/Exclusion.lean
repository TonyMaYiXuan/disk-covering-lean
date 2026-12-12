module

public import DiskCovering.N20.Lower.Classification.OrderedRealization
public import DiskCovering.N20.Lower.Classification.AngularDomain
public import DiskCovering.N20.Lower.Classification.NormalForms.Matching
meta import DiskCovering.N20.Lower.Classification.OrderedRealization
meta import DiskCovering.N20.Lower.Classification.AngularDomain
meta import DiskCovering.N20.Lower.Classification.NormalForms.Matching

@[expose] public section

/-! The complete target-side exclusion. A target is either one of all
64,431 original noncandidate rows or the one original candidate. Its actual
angular domain is proved from rods and ordered angles, and then its entire
source/reuse or candidate tree is consumed. No domain-success premise is
left to the continuous census at this interface. -/

namespace DiskCovering.N20.Lower.Classification.Exclusion

open DiskCovering.N20.Lower.Classification LiteralTransport NormalForms
open Residual.Forest Geometry.UnitDiskVoronoi

theorem target_cases (index : ℕ) (row : RawRecord)
    (hrow : NormalForms.Matching.targets[index]?=some row) :
    (index < Residual.Forest.ActualForest.rows.size ∧ Residual.Forest.ActualForest.rows[index]?=some row) ∨
      row=Residual.Forest.CandidateTree.raw := by
  by_cases hi : index < Residual.Forest.ActualForest.rows.size
  · left
    exact ⟨hi,by simpa only [NormalForms.Matching.targets,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt hi)] using hrow⟩
  · by_cases he : index=Residual.Forest.ActualForest.rows.size
    · right
      simpa [NormalForms.Matching.targets,Array.getElem?_push,he] using hrow.symm
    · simp [NormalForms.Matching.targets,Array.getElem?_push,hi,he] at hrow

theorem candidate_raw_valid : Residual.Forest.CandidateTree.raw.ValidAt 12 := by native_decide

private theorem network_ext {m B F : ℕ} (S T : Network m B F)
    (ho : ∀ i,S.owner i=T.owner i) (hf : ∀ f j,S.face f j=T.face f j) : S=T := by
  rcases S with ⟨so,sf⟩
  rcases T with ⟨ownerT,tf⟩
  congr 1
  · exact funext ho
  · exact funext (fun f => funext (hf f))

theorem candidate_network_binding :
    networkAt 12 Residual.Forest.CandidateTree.raw candidate_raw_valid=Residual.Forest.CandidateTree.network := by
  apply network_ext
  · native_decide
  · native_decide

theorem noncandidate {n : ℕ} (index : ℕ) (row : RawRecord)
    (hrow : Residual.Forest.ActualForest.rows[index]?=some row) (h : row.ValidAt n)
    {r : ℝ} (x : OrderedRealization (networkAt n row h) r)
    (hr : 0 ≤ r) (hstrict : r < radius) : False := by
  have hU : r ≤ radiusUpper := by
    have hroot := Root.radius_lt_searchBound
    simpa [radiusUpper,radiusUpperQ] using hstrict.le.trans hroot.le
  have hdomain := AngularDomain.actual_row_domain index n row hrow h
    x.realization x.angles hr hU x.ordered x.anchor_zero x.anchor_succ
  exact Residual.Forest.ActualForest.excludes index row hrow n h x.realization x.angles hr
    (hstrict.le.trans Root.radius_lt_searchBound.le) x.anchor_zero x.anchor_succ hdomain

theorem candidate {n : ℕ} (h : Residual.Forest.CandidateTree.raw.ValidAt n)
    {r : ℝ} (x : OrderedRealization (networkAt n Residual.Forest.CandidateTree.raw h) r)
    (hr : 0 ≤ r) (hstrict : r < radius) : False := by
  have hn : n=12 := by
    have h₁ := h.1
    have h₂ := candidate_raw_valid.1
    omega
  subst n
  have hnet : networkAt 12 Residual.Forest.CandidateTree.raw h=Residual.Forest.CandidateTree.network :=
    candidate_network_binding
  let y : OrderedRealization Residual.Forest.CandidateTree.network r := hnet ▸ x
  have hU : r ≤ radiusUpper := by
    simpa [radiusUpper,radiusUpperQ] using hstrict.le.trans Root.radius_lt_searchBound.le
  have hdomain := AngularDomain.candidate_domain y.realization y.angles hr hU
    y.ordered y.anchor_zero y.anchor_succ
  exact Residual.Forest.CandidateTree.excludes y.realization y.angles hr hstrict
    y.anchor_zero y.anchor_succ hdomain

/-- One endpoint for every literal target of the complete finite census. -/
theorem target {n : ℕ} (index : ℕ) (row : RawRecord)
    (hrow : NormalForms.Matching.targets[index]?=some row) (h : row.ValidAt n)
    {r : ℝ} (x : OrderedRealization (networkAt n row h) r)
    (hr : 0 ≤ r) (hstrict : r < radius) : False := by
  rcases target_cases index row hrow with ⟨_,hn⟩ | he
  · exact noncandidate index row hn h x hr hstrict
  · subst row
    exact candidate h x hr hstrict

end DiskCovering.N20.Lower.Classification.Exclusion
