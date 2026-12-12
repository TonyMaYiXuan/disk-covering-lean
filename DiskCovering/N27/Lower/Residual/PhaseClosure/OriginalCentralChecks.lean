module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData

public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart00
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart01
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart01
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart02
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart02
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart03
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks.MapPart03

@[expose] public section

/-! Assemble the range checks over the original central graphs. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks
open DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem allMapRows (i : Fin 9009) : mapRow i = true := by
  by_cases h0 : i.val < 2240
  · exact DiskCovering.Exact.Certificate.FiniteRangeCheck.sound mapPart00Check i (Nat.zero_le _) h0
  · by_cases h1 : i.val < 4480
    · exact DiskCovering.Exact.Certificate.FiniteRangeCheck.sound mapPart01Check i (by omega) h1
    · by_cases h2 : i.val < 6720
      · exact DiskCovering.Exact.Certificate.FiniteRangeCheck.sound mapPart02Check i (by omega) h2
      · exact DiskCovering.Exact.Certificate.FiniteRangeCheck.sound mapPart03Check i (by omega) (Nat.lt_trans i.isLt (by decide))

theorem allMapBlocks (b : Fin 141) : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (b.val * 64) 64 = true :=
  (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true mapRow (b.val * 64) 64).mpr fun i _ _ => allMapRows i

private def wideBatch (start width : Nat) : Bool :=
  let index := DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.familyIndex DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries
  DiskCovering.Exact.Certificate.FiniteRangeCheck.check (DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.rowAt DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries index) start width

private theorem wideBatch_sound (start width : Nat) (h : wideBatch start width = true)
    (b : Fin 67) (hlo : start ≤ b.val * 64) (hhi : b.val * 64 + 64 ≤ start + width) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.blockCheck DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries b = true := by
  change DiskCovering.Exact.Certificate.FiniteRangeCheck.check
    (DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.rowAt DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries
      (DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.familyIndex DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries))
    (b.val * 64) 64 = true
  have h' : DiskCovering.Exact.Certificate.FiniteRangeCheck.check
      (DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.rowAt DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries
        (DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.familyIndex DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries))
      start width = true := h
  exact (DiskCovering.Exact.Certificate.FiniteRangeCheck.check_eq_true _ (b.val * 64) 64).mpr fun i _ _ =>
    DiskCovering.Exact.Certificate.FiniteRangeCheck.sound h' i (by omega) (by omega)

private theorem wideChecked : wideBatch 0 4288 = true := by native_decide

theorem allWideBlocks (b : Fin 67) : DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.blockCheck DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogueData.entries b = true :=
  wideBatch_sound 0 4288 wideChecked b (Nat.zero_le _) (by have := b.isLt; omega)

theorem complete (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 9)
    (hs : DiskCovering.Exact.Certificate.TwoDeepGraph.Structural d)
    (ho : DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue d.left ≤
      DiskCovering.Exact.Certificate.TwoDeepGraph.maskValue d.right)
    (hn : ¬ DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.adjacentFourFour d) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 6435,
      d = DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.swapped t.flip (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries t.original).graph :=
  finite_complete allWideBlocks allMapRows d hs ho hn

end DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralChecks
