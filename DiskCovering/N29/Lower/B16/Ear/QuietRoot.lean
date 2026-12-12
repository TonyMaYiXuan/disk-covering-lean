module

public import DiskCovering.N29.Lower.B16.Ear.QuietRows
meta import DiskCovering.N29.Lower.B16.Ear.QuietRows
import DiskCovering.N29.Lower.B16.Ear.QuietParts.Part00
import DiskCovering.N29.Lower.B16.Ear.QuietParts.Part01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open QuietParts.Classification.SixteenSingleEar.Ten.Quiet.Grid (rowsPart0 rowsPart1)
private theorem rows : ∀ block : Fin 16, rowCheck block := by
  intro block
  by_cases h : block.val < 10
  · have := rowsPart0 ⟨block.val, h⟩
    have hb : (⟨0 + block.val, by omega⟩ : Fin 16) = block := Fin.ext (by dsimp; omega)
    simpa only [hb] using this
  · have := rowsPart1 ⟨block.val - 10, by omega⟩
    have hb : (⟨10 + (block.val - 10), by omega⟩ : Fin 16) = block := Fin.ext (by dsimp; omega)
    simpa only [hb] using this

theorem all_edges : ∀ (ear : Bool) (s t : Bin),check ear s t=true := by
  rintro ear ⟨l, i⟩ j
  have check := rows ⟨i.val/8, by omega⟩ ear l ⟨i.val%8, by omega⟩ j
  have same : 8*(i.val/8)+i.val%8 = i.val := by omega
  simpa only [same, Fin.eta] using check
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
