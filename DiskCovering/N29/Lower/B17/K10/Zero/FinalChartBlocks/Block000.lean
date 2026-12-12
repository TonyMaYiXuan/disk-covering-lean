module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block010

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block000Charts
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates (chartCheck)

def pages : List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat) :=
  Block004Charts.pages ++ Block005Charts.pages ++ Block006Charts.pages ++ Block007Charts.pages ++ Block008Charts.pages ++ Block009Charts.pages ++ Block010Charts.pages

def pagesOk : Bool := pages.all (fun p => chartCheck p.1 p.2)

theorem pagesOk_eq : pagesOk = true := by
  have h0 : Block004Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block004Charts.pagesOk_eq
  have h1 : Block005Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block005Charts.pagesOk_eq
  have h2 : Block006Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block006Charts.pagesOk_eq
  have h3 : Block007Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block007Charts.pagesOk_eq
  have h4 : Block008Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block008Charts.pagesOk_eq
  have h5 : Block009Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block009Charts.pagesOk_eq
  have h6 : Block010Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block010Charts.pagesOk_eq
  simp only [pagesOk, pages, List.all_append, h0, h1, h2, h3, h4, h5, h6, Bool.and_self]

theorem paid : ∀ p ∈ pages, chartCheck p.1 p.2 = true := by
  intro p hp
  exact List.all_eq_true.mp pagesOk_eq p hp

end DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block000Charts
