module

public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block000
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block001
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block002
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block003
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block004
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block005
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block006
public import DiskCovering.N29.Lower.Candidate.FlowRestoreBlocks.Block007

@[expose] public section

/-! Each checked colex slice gives the same integer and physical restoration stencil. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex

private theorem restoration_at (s : Slot) : checkRestorationAt s = true := by
  have within := s.isLt
  by_cases h0 : s.val < 10000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block000.checked s (by omega) h0
  by_cases h1 : s.val < 20000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block001.checked s (by omega) h1
  by_cases h2 : s.val < 30000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block002.checked s (by omega) h2
  by_cases h3 : s.val < 40000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block003.checked s (by omega) h3
  by_cases h4 : s.val < 50000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block004.checked s (by omega) h4
  by_cases h5 : s.val < 60000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block005.checked s (by omega) h5
  by_cases h6 : s.val < 70000
  · exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block006.checked s (by omega) h6
  exact restorationRange_at FlowRestoreBlocks.FlowRoot.Colex.Block007.checked s (by omega) (by omega)

theorem integerRestoreTerms (j : Fin 16) (s : Slot) :
    DiskCovering.N29.Lower.Candidate.FlowIntegerRows.restoreTerms (DiskCovering.N29.Lower.Candidate.FlowIntegerRows.anchorRows.getD s.val #[]) j.succ.val =
      physicalRestoreTerms j.succ (tuple s) := by
  exact of_decide_eq_true (List.all_eq_true.mp (restoration_at s) j (List.mem_finRange j))

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
