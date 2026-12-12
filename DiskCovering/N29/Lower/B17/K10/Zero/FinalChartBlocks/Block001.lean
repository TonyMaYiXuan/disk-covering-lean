module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block015
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block016

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block001Charts
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates (chartCheck)

def pages : List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat) :=
  Block011Charts.pages ++ Block012Charts.pages ++ Block013Charts.pages ++ Block014Charts.pages ++ Block015Charts.pages ++ Block016Charts.pages

def pagesOk : Bool := pages.all (fun p => chartCheck p.1 p.2)

theorem pagesOk_eq : pagesOk = true := by
  have h0 : Block011Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block011Charts.pagesOk_eq
  have h1 : Block012Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block012Charts.pagesOk_eq
  have h2 : Block013Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block013Charts.pagesOk_eq
  have h3 : Block014Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block014Charts.pagesOk_eq
  have h4 : Block015Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block015Charts.pagesOk_eq
  have h5 : Block016Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block016Charts.pagesOk_eq
  simp only [pagesOk, pages, List.all_append, h0, h1, h2, h3, h4, h5, Bool.and_self]

theorem paid : ∀ p ∈ pages, chartCheck p.1 p.2 = true := by
  intro p hp
  exact List.all_eq_true.mp pagesOk_eq p hp

end DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block001Charts
