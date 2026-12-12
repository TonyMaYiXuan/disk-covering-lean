module

public import DiskCovering.N27.Lower.B15.K10.Single.Bundle01
public import DiskCovering.N27.Lower.B15.K10.Single.Words

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen

open OneDeep.Classification.B15OneDeepFinite OneDeep.Classification.B15OneDeepOuter

attribute [local irreducible] DiskCovering.N27.Lower.Classification.OneDeepGraph.family actual DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table
  OneDeep.Data.Classification.B15OneDeepData.Ten.clauses OneDeep.Data.Classification.B15OneDeepData.Ten.domains

theorem clauses_checked (j : Fin 3709) : (OneDeep.Data.Classification.B15OneDeepData.Ten.clauses j).check=true :=
  OneDeep.Classification.B15SingleMaps.sound _ (DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Maps.each j)

theorem covered (i : Fin 2967) (s : State 10)
    (hs : s∈states (Nat.zero_lt_succ 9) ((DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i))
    (G : DiskCovering.N27.Lower.Classification.OneDeepGraph.Graph 10) (hG : G∈DiskCovering.N27.Lower.Classification.OneDeepGraph.family 10 (Nat.le_succ_of_le (Nat.le_succ 10)))
    (hv : admissible ((DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i) (outerFaces ((DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i) s∪ownerEdges) G=true) :
    ∃ j,(OneDeep.Data.Classification.B15OneDeepData.Ten.clauses j).supported (graph (Nat.le_succ 10)
      (outerFaces ((DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i) s∪ownerEdges) G)=true := by
  have gate := DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Words.each i
  unfold atWord at gate
  exact OneDeep.Classification.B15SingleMasks.complete (k:=10) (q:=3709) (size:=8008)
    (by decide) (by decide) (by decide) actual DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Domains.each DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen.Columns.each
    ((DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i) OneDeep.Data.Classification.B15OneDeepData.Ten.clauses
    (OneDeep.Data.Classification.B15OneDeepData.Ten.domains i) gate s hs G hG hv

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen
