module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block017
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block018
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block019
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block020
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block021
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Block022

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block002Charts
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates (chartCheck)

def pages : List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat) :=
  Block017Charts.pages ++ Block018Charts.pages ++ Block019Charts.pages ++ Block020Charts.pages ++ Block021Charts.pages ++ Block022Charts.pages

def pagesOk : Bool := pages.all (fun p => chartCheck p.1 p.2)

theorem pagesOk_eq : pagesOk = true := by
  have h0 : Block017Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block017Charts.pagesOk_eq
  have h1 : Block018Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block018Charts.pagesOk_eq
  have h2 : Block019Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block019Charts.pagesOk_eq
  have h3 : Block020Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block020Charts.pagesOk_eq
  have h4 : Block021Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block021Charts.pagesOk_eq
  have h5 : Block022Charts.pages.all (fun p => chartCheck p.1 p.2) = true :=
    Block022Charts.pagesOk_eq
  simp only [pagesOk, pages, List.all_append, h0, h1, h2, h3, h4, h5, Bool.and_self]

theorem paid : ∀ p ∈ pages, chartCheck p.1 p.2 = true := by
  intro p hp
  exact List.all_eq_true.mp pagesOk_eq p hp

end DiskCovering.N29.Lower.B17.K10.Zero.FinalChartBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.Block002Charts
