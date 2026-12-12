module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalChecks
open DiskCovering.Exact.Certificate.TwoDeepGraph DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def mapRowFast (i : Fin 1980) : Bool :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.rowCheck (fun j => (wide j).graphFast) (fun j => (original j).graphFast) transport i

@[csimp] theorem mapRow_eq_fast : mapRow = mapRowFast := by
  funext i
  simp only [mapRow, mapRowFast, EightDeepCatalogue.Entry.graphFast_eq]

theorem wideBlock00 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 0 = true := by native_decide

theorem wideBlock01 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 1 = true := by native_decide

theorem wideBlock02 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 2 = true := by native_decide

theorem wideBlock03 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 3 = true := by native_decide

theorem wideBlock04 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 4 = true := by native_decide

theorem wideBlock05 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 5 = true := by native_decide

theorem wideBlock06 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 6 = true := by native_decide

theorem wideBlock07 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 7 = true := by native_decide

theorem wideBlock08 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 8 = true := by native_decide

theorem wideBlock09 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 9 = true := by native_decide

theorem wideBlock10 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 10 = true := by native_decide

theorem wideBlock11 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 11 = true := by native_decide

theorem wideBlock12 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 12 = true := by native_decide

theorem wideBlock13 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 13 = true := by native_decide

theorem wideBlock14 : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide 14 = true := by native_decide

theorem allWideBlocks (b : Fin 15) : DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.blockCheck wide b = true := by
  fin_cases b
  · exact wideBlock00
  · exact wideBlock01
  · exact wideBlock02
  · exact wideBlock03
  · exact wideBlock04
  · exact wideBlock05
  · exact wideBlock06
  · exact wideBlock07
  · exact wideBlock08
  · exact wideBlock09
  · exact wideBlock10
  · exact wideBlock11
  · exact wideBlock12
  · exact wideBlock13
  · exact wideBlock14

theorem mapBlock00 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (0 * 64) 64 = true := by native_decide

theorem mapBlock01 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (1 * 64) 64 = true := by native_decide

theorem mapBlock02 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (2 * 64) 64 = true := by native_decide

theorem mapBlock03 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (3 * 64) 64 = true := by native_decide

theorem mapBlock04 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (4 * 64) 64 = true := by native_decide

theorem mapBlock05 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (5 * 64) 64 = true := by native_decide

theorem mapBlock06 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (6 * 64) 64 = true := by native_decide

theorem mapBlock07 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (7 * 64) 64 = true := by native_decide

theorem mapBlock08 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (8 * 64) 64 = true := by native_decide

theorem mapBlock09 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (9 * 64) 64 = true := by native_decide

theorem mapBlock10 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (10 * 64) 64 = true := by native_decide

theorem mapBlock11 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (11 * 64) 64 = true := by native_decide

theorem mapBlock12 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (12 * 64) 64 = true := by native_decide

theorem mapBlock13 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (13 * 64) 64 = true := by native_decide

theorem mapBlock14 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (14 * 64) 64 = true := by native_decide

theorem mapBlock15 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (15 * 64) 64 = true := by native_decide

theorem mapBlock16 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (16 * 64) 64 = true := by native_decide

theorem mapBlock17 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (17 * 64) 64 = true := by native_decide

theorem mapBlock18 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (18 * 64) 64 = true := by native_decide

theorem mapBlock19 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (19 * 64) 64 = true := by native_decide

theorem mapBlock20 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (20 * 64) 64 = true := by native_decide

theorem mapBlock21 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (21 * 64) 64 = true := by native_decide

theorem mapBlock22 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (22 * 64) 64 = true := by native_decide

theorem mapBlock23 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (23 * 64) 64 = true := by native_decide

theorem mapBlock24 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (24 * 64) 64 = true := by native_decide

theorem mapBlock25 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (25 * 64) 64 = true := by native_decide

theorem mapBlock26 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (26 * 64) 64 = true := by native_decide

theorem mapBlock27 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (27 * 64) 64 = true := by native_decide

theorem mapBlock28 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (28 * 64) 64 = true := by native_decide

theorem mapBlock29 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (29 * 64) 64 = true := by native_decide

theorem mapBlock30 : DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (30 * 64) 64 = true := by native_decide

private theorem allMapBlocks (b : Fin 31) :
    DiskCovering.Exact.Certificate.FiniteRangeCheck.check mapRow (b.val * 64) 64 = true := by
  fin_cases b
  · exact mapBlock00
  · exact mapBlock01
  · exact mapBlock02
  · exact mapBlock03
  · exact mapBlock04
  · exact mapBlock05
  · exact mapBlock06
  · exact mapBlock07
  · exact mapBlock08
  · exact mapBlock09
  · exact mapBlock10
  · exact mapBlock11
  · exact mapBlock12
  · exact mapBlock13
  · exact mapBlock14
  · exact mapBlock15
  · exact mapBlock16
  · exact mapBlock17
  · exact mapBlock18
  · exact mapBlock19
  · exact mapBlock20
  · exact mapBlock21
  · exact mapBlock22
  · exact mapBlock23
  · exact mapBlock24
  · exact mapBlock25
  · exact mapBlock26
  · exact mapBlock27
  · exact mapBlock28
  · exact mapBlock29
  · exact mapBlock30

theorem allMapRows (i : Fin 1980) : mapRow i = true :=
  DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks mapRow 64 31 (by decide) (by decide) allMapBlocks i

theorem complete (d : Data 8) (hs : Structural d)
    (ho : maskValue d.left ≤ maskValue d.right)
    (hn : ¬ DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.adjacentFourFour d) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 1320,
      d = DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.swapped t.flip (original t.original).graph := by
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.complete_original (fun j => (wide j).graph)
    (fun j => (original j).graph) transport allMapRows d
  · exact DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue.complete wide allWideBlocks d hs ho
  · exact hn

end DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalChecks
