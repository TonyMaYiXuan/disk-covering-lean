module

public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block000
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block001
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block002
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block003
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block004
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block005
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block006
public import DiskCovering.N29.Lower.B16.SingleEarMatrixBlocks.Block007

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
open SingleEarMatrixBlocks.Classification.SixteenSingleEar.Matrix (block0 block1 block2 block3 block4 block5 block6 block7)
theorem complete : ∀ (b : Bool) (i j : Bin), test b i j = true := by
  intro b i j
  have hk : i.val % 18 < 18 := Nat.mod_lt _ (by decide)
  rcases (show i.val / 18 = 0 ∨ i.val / 18 = 1 ∨ i.val / 18 = 2 ∨ i.val / 18 = 3 ∨
      i.val / 18 = 4 ∨ i.val / 18 = 5 ∨ i.val / 18 = 6 ∨ i.val / 18 = 7 by omega) with
    hq | hq | hq | hq | hq | hq | hq | hq
  · rw [show i = ⟨0 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block0 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨18 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block1 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨36 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block2 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨54 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block3 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨72 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block4 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨90 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block5 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨108 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block6 b ⟨i.val % 18, hk⟩ j
  · rw [show i = ⟨126 + i.val % 18, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block7 b ⟨i.val % 18, hk⟩ j
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix
