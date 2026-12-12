module

public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block000
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block001
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block002
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block003
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block004
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block005
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block006
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block007
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block008
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block009
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block010
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block011
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block012
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block013
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block014
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block015
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block016
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block017
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block018
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block019
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block020
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block021
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block022
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block023
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block024
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block025
public import DiskCovering.N29.Lower.B16.Leaf.FineBlocks.Block026

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
open FineBlocks.Classification.SixteenLeaf.Surgery.Fine (block000 block001 block002 block003 block004 block005 block006 block007 block008 block009 block010 block011 block012 block013 block014 block015 block016 block017 block018 block019 block020 block021 block022 block023 block024 block025 block026)
theorem all_cells : ∀ (jump : Bool) (i j : Bin), check jump i j = true := by
  intro jump i j
  if h0 : i.val < 1 then
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block000 jump j
  else
  if h1 : i.val < 2 then
    have hi : i = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block001 jump j
  else
  if h2 : i.val < 4 then
    have hi : i = ⟨2 + (i.val - 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block002 jump ⟨i.val - 2, by omega⟩ j
  else
  if h3 : i.val < 8 then
    have hi : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block003 jump ⟨i.val - 4, by omega⟩ j
  else
  if h4 : i.val < 16 then
    have hi : i = ⟨8 + (i.val - 8), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block004 jump ⟨i.val - 8, by omega⟩ j
  else
  if h5 : i.val < 32 then
    have hi : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block005 jump ⟨i.val - 16, by omega⟩ j
  else
  if h6 : i.val < 48 then
    have hi : i = ⟨32 + (i.val - 32), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block006 jump ⟨i.val - 32, by omega⟩ j
  else
  if h7 : i.val < 64 then
    have hi : i = ⟨48 + (i.val - 48), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block007 jump ⟨i.val - 48, by omega⟩ j
  else
  if h8 : i.val < 80 then
    have hi : i = ⟨64 + (i.val - 64), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block008 jump ⟨i.val - 64, by omega⟩ j
  else
  if h9 : i.val < 96 then
    have hi : i = ⟨80 + (i.val - 80), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block009 jump ⟨i.val - 80, by omega⟩ j
  else
  if h10 : i.val < 104 then
    have hi : i = ⟨96 + (i.val - 96), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block010 jump ⟨i.val - 96, by omega⟩ j
  else
  if h11 : i.val < 112 then
    have hi : i = ⟨104 + (i.val - 104), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block011 jump ⟨i.val - 104, by omega⟩ j
  else
  if h12 : i.val < 120 then
    have hi : i = ⟨112 + (i.val - 112), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block012 jump ⟨i.val - 112, by omega⟩ j
  else
  if h13 : i.val < 128 then
    have hi : i = ⟨120 + (i.val - 120), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block013 jump ⟨i.val - 120, by omega⟩ j
  else
  if h14 : i.val < 136 then
    have hi : i = ⟨128 + (i.val - 128), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block014 jump ⟨i.val - 128, by omega⟩ j
  else
  if h15 : i.val < 144 then
    have hi : i = ⟨136 + (i.val - 136), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block015 jump ⟨i.val - 136, by omega⟩ j
  else
  if h16 : i.val < 152 then
    have hi : i = ⟨144 + (i.val - 144), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block016 jump ⟨i.val - 144, by omega⟩ j
  else
  if h17 : i.val < 160 then
    have hi : i = ⟨152 + (i.val - 152), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block017 jump ⟨i.val - 152, by omega⟩ j
  else
  if h18 : i.val < 168 then
    have hi : i = ⟨160 + (i.val - 160), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block018 jump ⟨i.val - 160, by omega⟩ j
  else
  if h19 : i.val < 176 then
    have hi : i = ⟨168 + (i.val - 168), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block019 jump ⟨i.val - 168, by omega⟩ j
  else
  if h20 : i.val < 184 then
    have hi : i = ⟨176 + (i.val - 176), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block020 jump ⟨i.val - 176, by omega⟩ j
  else
  if h21 : i.val < 192 then
    have hi : i = ⟨184 + (i.val - 184), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block021 jump ⟨i.val - 184, by omega⟩ j
  else
  if h22 : i.val < 200 then
    have hi : i = ⟨192 + (i.val - 192), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block022 jump ⟨i.val - 192, by omega⟩ j
  else
  if h23 : i.val < 208 then
    have hi : i = ⟨200 + (i.val - 200), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block023 jump ⟨i.val - 200, by omega⟩ j
  else
  if h24 : i.val < 224 then
    have hi : i = ⟨208 + (i.val - 208), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block024 jump ⟨i.val - 208, by omega⟩ j
  else
  if h25 : i.val < 240 then
    have hi : i = ⟨224 + (i.val - 224), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block025 jump ⟨i.val - 224, by omega⟩ j
  else
    have hi : i = ⟨240 + (i.val - 240), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi]; exact block026 jump ⟨i.val - 240, by omega⟩ j
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
