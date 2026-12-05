module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Domains
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Columns
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Words
public import DiskCovering.N27.Lower.B15.Classification.B15SingleTen.Maps

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleTen

open B15OneDeepFinite B15OneDeepOuter

attribute [local irreducible] OneDeepGraph.family actual B15TenOrderedSupportData.table
  B15OneDeepData.Ten.clauses B15OneDeepData.Ten.domains

theorem clauses_checked (j : Fin 3709) : (B15OneDeepData.Ten.clauses j).check=true :=
  B15SingleMaps.sound _ (Maps.each j)

theorem covered (i : Fin 2967) (s : State 10)
    (hs : s∈states (Nat.zero_lt_succ 9) ((B15TenOrderedSupportData.table.word 3) i))
    (G : OneDeepGraph.Graph 10) (hG : G∈OneDeepGraph.family 10 (Nat.le_succ_of_le (Nat.le_succ 10)))
    (hv : admissible ((B15TenOrderedSupportData.table.word 3) i) (outerFaces ((B15TenOrderedSupportData.table.word 3) i) s∪ownerEdges) G=true) :
    ∃ j,(B15OneDeepData.Ten.clauses j).supported (graph (Nat.le_succ 10)
      (outerFaces ((B15TenOrderedSupportData.table.word 3) i) s∪ownerEdges) G)=true := by
  have gate := Words.each i
  unfold atWord at gate
  exact B15SingleMasks.complete (k:=10) (q:=3709) (size:=8008)
    (by decide) (by decide) (by decide) actual Domains.each Columns.each
    ((B15TenOrderedSupportData.table.word 3) i) B15OneDeepData.Ten.clauses
    (B15OneDeepData.Ten.domains i) gate s hs G hG hv

end DiskCovering.N27.Classification.B15SingleTen
