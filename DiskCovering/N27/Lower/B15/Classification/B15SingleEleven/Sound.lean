module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Domains
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Columns
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Words
public import DiskCovering.N27.Lower.B15.Classification.B15SingleEleven.Maps

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleEleven

open B15OneDeepFinite B15OneDeepOuter

attribute [local irreducible] OneDeepGraph.family actual B15ElevenSupportData.table
  B15OneDeepData.Eleven.clauses B15OneDeepData.Eleven.domains

theorem clauses_checked (j : Fin 8400) : (B15OneDeepData.Eleven.clauses j).check=true :=
  B15SingleMaps.sound _ (Maps.each j)

theorem covered (i : Fin 12088) (s : State 11)
    (hs : s∈states (Nat.zero_lt_succ 10) ((B15ElevenSupportData.table.word 3) i))
    (G : OneDeepGraph.Graph 11) (hG : G∈OneDeepGraph.family 11 (Nat.le_succ 11))
    (hv : admissible ((B15ElevenSupportData.table.word 3) i) (outerFaces ((B15ElevenSupportData.table.word 3) i) s∪ownerEdges) G=true) :
    ∃ j,(B15OneDeepData.Eleven.clauses j).supported (graph (Nat.le_refl 11)
      (outerFaces ((B15ElevenSupportData.table.word 3) i) s∪ownerEdges) G)=true := by
  have gate := Words.each i
  unfold atWord at gate
  exact B15SingleMasks.complete (k:=11) (q:=8400) (size:=31824)
    (by decide) (by decide) (by decide) actual Domains.each Columns.each
    ((B15ElevenSupportData.table.word 3) i) B15OneDeepData.Eleven.clauses
    (B15OneDeepData.Eleven.domains i) gate s hs G hG hv

end DiskCovering.N27.Classification.B15SingleEleven
