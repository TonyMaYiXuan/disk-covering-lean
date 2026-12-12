module

public import DiskCovering.N27.Lower.B14.Elimination.Bundle00
meta import DiskCovering.N27.Lower.B14.Elimination.Bundle00

@[expose] public section

/-! All actual fourteen B14 networks use the same certificate interface. -/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14AllSources

def source : Fin 14 → DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.Certificate := DiskCovering.N27.Lower.B14.Elimination.Residual.B14SourcesData.source

theorem source_checked_lo : ∀ i : Fin 7, DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.check (source ⟨i.val, by omega⟩) = true := by
  native_decide

theorem source_checked_hi : ∀ i : Fin 7, DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.check (source ⟨7 + i.val, by omega⟩) = true := by
  native_decide

theorem source_checked (i : Fin 14) : DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.check (source i) = true := by
  by_cases hi : i.val < 7
  · exact source_checked_lo ⟨i.val, hi⟩
  · have h := source_checked_hi ⟨i.val - 7, by omega⟩
    have heq : (⟨7 + (i.val - 7), by omega⟩ : Fin 14) = i := Fin.ext (by dsimp only; omega)
    simpa only [heq] using h

theorem source_geometry (i : Fin 14) :
    (source i).geometry = DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph.geometry (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus.representatives i) :=
  DiskCovering.N27.Lower.B14.Elimination.Residual.B14SourcesData.geometry_eq i

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14AllSources
