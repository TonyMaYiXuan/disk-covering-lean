module

public import DiskCovering.N13.Lower.Classification.LinkCut
public import DiskCovering.N13.Lower.Classification.DualConnected

@[expose] public section

namespace DiskCovering.N13.Terminal

open FacetSearch FacetGeometry DiskCovering.N13.Metric

def fastLeaf (b : Nat) (index : ImageIndex.Index b) (s : Facets) : Bool :=
  let chosen := ids s
  ImageIndex.check b index chosen || LinkCut.check (ImageIndex.faces chosen)

def leaf (b : Nat) (index : ImageIndex.Index b) (s : Facets) : Bool :=
  if closedEdges b s && used s then fastLeaf b index s else true

private theorem closedEdges_of_needed_eq_empty {b : Nat} {s : Facets}
    (h : DualConnected.needed b s = ∅) : closedEdges b s = true := by
  apply List.all_eq_true.mpr
  intro e he
  cases hrequired : required b s e
  · rfl
  · have hmem := DualConnected.mem_needed.mpr ⟨List.mem_range.mp he, hrequired⟩
    simp only [h, Finset.notMem_empty] at hmem

private theorem used_of_missing_eq_empty {s : Facets}
    (h : DualConnected.missingVertices s = ∅) : used s = true := by
  apply List.all_eq_true.mpr
  intro v hv
  have hvlt := List.mem_range.mp hv
  have hcovered : v ∈ s.biUnion (fun f => (DualConnected.vertexList f).toFinset) := by
    by_contra hn
    have hmiss : v ∈ DualConnected.missingVertices s :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hvlt, hn⟩
    simp only [h, Finset.notMem_empty] at hmiss
  obtain ⟨f, hf, hvertex⟩ := Finset.mem_biUnion.mp hcovered
  have hflt : f < 286 := by
    by_contra! hfar
    have hsize : Orbit.triples.size = 286 := by decide +kernel
    have hdecode : ActualTarget.decode f = (13,13,13) := by
      simp [ActualTarget.decode, Array.getD, hsize, Nat.not_lt.mpr hfar]
    have hv13 : v = 13 := by
      simpa [DualConnected.vertexList, hdecode, vertices] using hvertex
    omega
  exact List.any_eq_true.mpr ⟨f, mem_ids.mpr ⟨hflt, hf⟩,
    decide_eq_true (List.mem_toFinset.mp hvertex)⟩

/-- At full cardinality the keep test has zero remaining budget, so its
successful comparison already verifies both terminal incidence guards. -/
theorem leaf_eq_fastLeaf_of_keep {b : Nat} {index : ImageIndex.Index b} {s : Facets}
    (h : DualConnected.keep b s.card s = true) : leaf b index s = fastLeaf b index s := by
  simp only [DualConnected.keep, Nat.sub_self, Nat.mul_zero, decide_eq_true_eq] at h
  have hclosed := closedEdges_of_needed_eq_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp h.1))
  have hused := used_of_missing_eq_empty (Finset.card_eq_zero.mp (Nat.le_zero.mp h.2.1))
  simp [leaf, hclosed, hused]

theorem excludes {b : Nat} {index : ImageIndex.Index b} {s : Facets}
    (ht : Target b (allow b) s) (top : ActualTarget.Topology s)
    (hb : b=9 ∨ b=10 ∨ b=11 ∨ b=12) (h : leaf b index s = true)
    (P : Physical b (ImageIndex.faces (ids s))) (hs : P.rho < radius) : False := by
  simp only [leaf, fastLeaf, closedEdges_target ht, used_of_covered top.uses,
    Bool.true_and, ite_true] at h
  rcases Bool.or_eq_true_iff.mp h with him | hc
  · exact ImageIndex.exclude hb him P hs
  · exact LinkCut.impossible top hc

end DiskCovering.N13.Terminal
