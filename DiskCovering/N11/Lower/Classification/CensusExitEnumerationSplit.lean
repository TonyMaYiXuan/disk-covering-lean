module

public import DiskCovering.N11.Lower.Classification.CensusExitSparseRuntime
meta import DiskCovering.N11.Lower.Classification.CensusExitSparseRuntime
public import DiskCovering.N11.Lower.Classification.CensusExitFrontierAcceptFast92
meta import DiskCovering.N11.Lower.Classification.CensusExitFrontierAcceptFast92

@[expose] public section

/-! Exact first-level decomposition of the unchanged 92-family search.
Each completed child can be checked and cached independently. The join is a
kernel theorem; evaluating the join never replays any child's search tree. -/
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11

set_option maxRecDepth 100000

theorem enumeration92_rootFacts :
    popCountFast (initialState 9).frontier 55 = 9 ∧
    popCountFast (initialState 9).vertices 11 = 0 ∧
    (initialState 9).frontier ≠ 0 ∧
    bitIndicesFast (candidatesScan (initialState 9)) 165 = List.range 9 := by
  native_decide

def enumeration92BranchCheck (f : Nat) : Bool :=
  searchFuelSparse acceptMaskFast92 10 (advance (initialState 9) f)

theorem enumeration92Fast_of_branches
    (h : ∀ f < 9, enumeration92BranchCheck f = true) :
    searchFuelFast acceptMaskFast92 11 (initialState 9) = true := by
  obtain ⟨hfrontCount, hvertexCount, hfront, hcandidates⟩ := enumeration92_rootFacts
  rw [searchFuelFast]
  rw [hfrontCount, hvertexCount]
  have hzero : ((initialState 9).frontier == 0) = false := by
    exact beq_eq_false_iff_ne.mpr hfront
  simp only [show ¬ (9 > 3 * (10 + 1)) by decide,
    show ¬ (11 - 0 > 3 * (10 + 1)) by decide,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hzero,
    hcandidates]
  apply List.all_eq_true.mpr
  intro f hf
  simpa only [enumeration92BranchCheck, searchFuelSparse_eq, searchFuelBytes_eq,
    advanceFast_eq] using h f (List.mem_range.mp hf)

end DiskCovering.N11.Lower.Classification.ProofTasks
