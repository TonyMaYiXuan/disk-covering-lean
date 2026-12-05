module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.PhaseClosure.EightOriginalData
meta import DiskCovering.N27.Lower.PhaseClosure.EightOriginalData

@[expose] public section

namespace DiskCovering.N27.PhaseClosure.EightOriginalChecks
open Exact.TwoDeepGraph EightOriginalData EightDeepCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def mapRowFast (i : Fin 1980) : Bool :=
  CoreTransport.rowCheck (fun j => (wide j).graphFast) (fun j => (original j).graphFast) transport i

@[csimp] theorem mapRow_eq_fast : mapRow = mapRowFast := by
  funext i
  simp only [mapRow, mapRowFast, Entry.graphFast_eq]

theorem wideBlock00 : EightDeepCatalogue.blockCheck wide 0 = true := by native_decide

theorem wideBlock01 : EightDeepCatalogue.blockCheck wide 1 = true := by native_decide

theorem wideBlock02 : EightDeepCatalogue.blockCheck wide 2 = true := by native_decide

theorem wideBlock03 : EightDeepCatalogue.blockCheck wide 3 = true := by native_decide

theorem wideBlock04 : EightDeepCatalogue.blockCheck wide 4 = true := by native_decide

theorem wideBlock05 : EightDeepCatalogue.blockCheck wide 5 = true := by native_decide

theorem wideBlock06 : EightDeepCatalogue.blockCheck wide 6 = true := by native_decide

theorem wideBlock07 : EightDeepCatalogue.blockCheck wide 7 = true := by native_decide

theorem wideBlock08 : EightDeepCatalogue.blockCheck wide 8 = true := by native_decide

theorem wideBlock09 : EightDeepCatalogue.blockCheck wide 9 = true := by native_decide

theorem wideBlock10 : EightDeepCatalogue.blockCheck wide 10 = true := by native_decide

theorem wideBlock11 : EightDeepCatalogue.blockCheck wide 11 = true := by native_decide

theorem wideBlock12 : EightDeepCatalogue.blockCheck wide 12 = true := by native_decide

theorem wideBlock13 : EightDeepCatalogue.blockCheck wide 13 = true := by native_decide

theorem wideBlock14 : EightDeepCatalogue.blockCheck wide 14 = true := by native_decide

theorem allWideBlocks (b : Fin 15) : EightDeepCatalogue.blockCheck wide b = true := by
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

theorem mapBlock00 : FiniteRangeCheck.check mapRow (0 * 64) 64 = true := by native_decide

theorem mapBlock01 : FiniteRangeCheck.check mapRow (1 * 64) 64 = true := by native_decide

theorem mapBlock02 : FiniteRangeCheck.check mapRow (2 * 64) 64 = true := by native_decide

theorem mapBlock03 : FiniteRangeCheck.check mapRow (3 * 64) 64 = true := by native_decide

theorem mapBlock04 : FiniteRangeCheck.check mapRow (4 * 64) 64 = true := by native_decide

theorem mapBlock05 : FiniteRangeCheck.check mapRow (5 * 64) 64 = true := by native_decide

theorem mapBlock06 : FiniteRangeCheck.check mapRow (6 * 64) 64 = true := by native_decide

theorem mapBlock07 : FiniteRangeCheck.check mapRow (7 * 64) 64 = true := by native_decide

theorem mapBlock08 : FiniteRangeCheck.check mapRow (8 * 64) 64 = true := by native_decide

theorem mapBlock09 : FiniteRangeCheck.check mapRow (9 * 64) 64 = true := by native_decide

theorem mapBlock10 : FiniteRangeCheck.check mapRow (10 * 64) 64 = true := by native_decide

theorem mapBlock11 : FiniteRangeCheck.check mapRow (11 * 64) 64 = true := by native_decide

theorem mapBlock12 : FiniteRangeCheck.check mapRow (12 * 64) 64 = true := by native_decide

theorem mapBlock13 : FiniteRangeCheck.check mapRow (13 * 64) 64 = true := by native_decide

theorem mapBlock14 : FiniteRangeCheck.check mapRow (14 * 64) 64 = true := by native_decide

theorem mapBlock15 : FiniteRangeCheck.check mapRow (15 * 64) 64 = true := by native_decide

theorem mapBlock16 : FiniteRangeCheck.check mapRow (16 * 64) 64 = true := by native_decide

theorem mapBlock17 : FiniteRangeCheck.check mapRow (17 * 64) 64 = true := by native_decide

theorem mapBlock18 : FiniteRangeCheck.check mapRow (18 * 64) 64 = true := by native_decide

theorem mapBlock19 : FiniteRangeCheck.check mapRow (19 * 64) 64 = true := by native_decide

theorem mapBlock20 : FiniteRangeCheck.check mapRow (20 * 64) 64 = true := by native_decide

theorem mapBlock21 : FiniteRangeCheck.check mapRow (21 * 64) 64 = true := by native_decide

theorem mapBlock22 : FiniteRangeCheck.check mapRow (22 * 64) 64 = true := by native_decide

theorem mapBlock23 : FiniteRangeCheck.check mapRow (23 * 64) 64 = true := by native_decide

theorem mapBlock24 : FiniteRangeCheck.check mapRow (24 * 64) 64 = true := by native_decide

theorem mapBlock25 : FiniteRangeCheck.check mapRow (25 * 64) 64 = true := by native_decide

theorem mapBlock26 : FiniteRangeCheck.check mapRow (26 * 64) 64 = true := by native_decide

theorem mapBlock27 : FiniteRangeCheck.check mapRow (27 * 64) 64 = true := by native_decide

theorem mapBlock28 : FiniteRangeCheck.check mapRow (28 * 64) 64 = true := by native_decide

theorem mapBlock29 : FiniteRangeCheck.check mapRow (29 * 64) 64 = true := by native_decide

theorem mapBlock30 : FiniteRangeCheck.check mapRow (30 * 64) 64 = true := by native_decide

private theorem allMapBlocks (b : Fin 31) :
    FiniteRangeCheck.check mapRow (b.val * 64) 64 = true := by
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
  FiniteRangeCheck.all_of_blocks mapRow 64 31 (by decide) (by decide) allMapBlocks i

theorem complete (d : Data 8) (hs : Structural d)
    (ho : maskValue d.left ≤ maskValue d.right)
    (hn : ¬ CoreTransport.adjacentFourFour d) :
    ∃ t : CoreTransport.Target 1320,
      d = CoreTransport.swapped t.flip (original t.original).graph := by
  apply CoreTransport.complete_original (fun j => (wide j).graph)
    (fun j => (original j).graph) transport allMapRows d
  · exact EightDeepCatalogue.complete wide allWideBlocks d hs ho
  · exact hn

end DiskCovering.N27.PhaseClosure.EightOriginalChecks
