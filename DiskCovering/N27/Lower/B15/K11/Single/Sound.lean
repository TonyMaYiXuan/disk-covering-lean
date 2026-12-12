module

public import DiskCovering.N27.Lower.B15.K11.Single.Bundle01
public import DiskCovering.N27.Lower.B15.K11.Single.Words

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven

open OneDeep.Classification.B15OneDeepFinite OneDeep.Classification.B15OneDeepOuter

attribute [local irreducible] DiskCovering.N27.Lower.Classification.OneDeepGraph.family actual DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table
  OneDeep.Data.Classification.B15OneDeepData.Eleven.clauses OneDeep.Data.Classification.B15OneDeepData.Eleven.domains

theorem clauses_checked (j : Fin 8400) : (OneDeep.Data.Classification.B15OneDeepData.Eleven.clauses j).check=true :=
  OneDeep.Classification.B15SingleMaps.sound _ (DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.Maps.each j)

theorem covered (i : Fin 12088) (s : State 11)
    (hs : s∈states (Nat.zero_lt_succ 10) ((DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table.word 3) i))
    (G : DiskCovering.N27.Lower.Classification.OneDeepGraph.Graph 11) (hG : G∈DiskCovering.N27.Lower.Classification.OneDeepGraph.family 11 (Nat.le_succ 11))
    (hv : admissible ((DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table.word 3) i) (outerFaces ((DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table.word 3) i) s∪ownerEdges) G=true) :
    ∃ j,(OneDeep.Data.Classification.B15OneDeepData.Eleven.clauses j).supported (graph (Nat.le_refl 11)
      (outerFaces ((DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table.word 3) i) s∪ownerEdges) G)=true := by
  have gate := DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.Words.each i
  unfold atWord at gate
  exact OneDeep.Classification.B15SingleMasks.complete (k:=11) (q:=8400) (size:=31824)
    (by decide) (by decide) (by decide) actual DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.Domains.each DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven.Columns.each
    ((DiskCovering.N27.Lower.B15.K11.Classification.B15ElevenSupportData.table.word 3) i) OneDeep.Data.Classification.B15OneDeepData.Eleven.clauses
    (OneDeep.Data.Classification.B15OneDeepData.Eleven.domains i) gate s hs G hG hv

end DiskCovering.N27.Lower.B15.K11.Single.Classification.B15SingleEleven
