module

public import DiskCovering.N29.Lower.B17.Fan.FineChecks.True00
public import DiskCovering.N29.Lower.B17.Fan.FineChecks.True01
public import DiskCovering.N29.Lower.B17.Fan.FineChecks.True02
public import DiskCovering.N29.Lower.B17.Fan.FineChecks.True03
meta import DiskCovering.N29.Lower.B17.Fan.FineChecks.True00
meta import DiskCovering.N29.Lower.B17.Fan.FineChecks.True01
meta import DiskCovering.N29.Lower.B17.Fan.FineChecks.True02
meta import DiskCovering.N29.Lower.B17.Fan.FineChecks.True03

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine

theorem radii_checked_true : ∀ i : Fin 128, rowCheck true i = true := fun i => by
  by_cases h0 : i.val < 32
  · have hi : i = ⟨(⟨i.val, h0⟩ : Fin 32).val, by omega⟩ := Fin.ext rfl
    rw [hi]; exact FineChecks.B17Unit22.FanFine.True0.ok ⟨i.val, h0⟩
  · by_cases h1 : i.val < 64
    · have hi : i = ⟨32 + (⟨i.val - 32, by omega⟩ : Fin 32).val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi]; exact FineChecks.B17Unit22.FanFine.True1.ok ⟨i.val - 32, by omega⟩
    · by_cases h2 : i.val < 96
      · have hi : i = ⟨64 + (⟨i.val - 64, by omega⟩ : Fin 32).val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi]; exact FineChecks.B17Unit22.FanFine.True2.ok ⟨i.val - 64, by omega⟩
      · have hi : i = ⟨96 + (⟨i.val - 96, by have := i.isLt; omega⟩ : Fin 32).val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi]; exact FineChecks.B17Unit22.FanFine.True3.ok ⟨i.val - 96, by have := i.isLt; omega⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
