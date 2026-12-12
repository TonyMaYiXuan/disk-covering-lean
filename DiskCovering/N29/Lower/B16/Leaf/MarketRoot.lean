module

public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block000
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block001
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block002
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block003
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block004
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block005
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block006
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block007
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block008
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block009
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block010
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block011
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block012
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block013
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block014
public import DiskCovering.N29.Lower.B16.Leaf.MarketBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
open MarketBlocks.Classification.SixteenLeaf.Surgery.Market (block00 block01 block02 block03 block04 block05 block06 block07 block08 block09 block10 block11 block12 block13 block14 block15)
theorem all_cells : ∀ (g jump : Bool) (i j : Bin), check g jump i j = true := by
  intro g jump i j
  have hk : i.val % 9 < 9 := Nat.mod_lt _ (by decide)
  rcases (show i.val / 9 = 0 ∨ i.val / 9 = 1 ∨ i.val / 9 = 2 ∨ i.val / 9 = 3 ∨
      i.val / 9 = 4 ∨ i.val / 9 = 5 ∨ i.val / 9 = 6 ∨ i.val / 9 = 7 ∨
      i.val / 9 = 8 ∨ i.val / 9 = 9 ∨ i.val / 9 = 10 ∨ i.val / 9 = 11 ∨
      i.val / 9 = 12 ∨ i.val / 9 = 13 ∨ i.val / 9 = 14 ∨ i.val / 9 = 15 by omega) with
    hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · rw [show i = ⟨0 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block00 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨9 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block01 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨18 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block02 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨27 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block03 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨36 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block04 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨45 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block05 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨54 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block06 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨63 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block07 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨72 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block08 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨81 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block09 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨90 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block10 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨99 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block11 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨108 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block12 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨117 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block13 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨126 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block14 g jump ⟨i.val % 9, hk⟩ j
  · rw [show i = ⟨135 + i.val % 9, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact block15 g jump ⟨i.val % 9, hk⟩ j
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
