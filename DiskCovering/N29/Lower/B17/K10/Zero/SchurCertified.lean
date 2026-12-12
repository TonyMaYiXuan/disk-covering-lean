module

public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block009
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block004
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block005
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block006
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block007
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block008
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurBlocks.Block009

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur

def blocks : List (List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat)) :=
  [SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block000.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block001.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block002.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block003.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block004.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block005.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block006.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block007.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block008.pages, SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block009.pages]

def bank : List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat) := blocks.flatten

theorem bank_checked : ∀ item ∈ bank, completeBlock item.1 item.2 = true := by
  intro item member
  rcases List.mem_flatten.mp member with ⟨grp, hgrp, hitem⟩
  simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hgrp
  rcases hgrp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block000.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block001.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block002.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block003.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block004.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block005.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block006.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block007.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block008.paid item hitem
  · exact SchurBlocks.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur.Block009.paid item hitem

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.Schur
