module

public import DiskCovering.N29.Lower.B17.K10.Single.PairBlocks.Group00
meta import DiskCovering.N29.Lower.B17.K10.Single.PairBlocks.Group00
public import DiskCovering.N29.Lower.B17.K10.Single.PairBlocks.Group01
meta import DiskCovering.N29.Lower.B17.K10.Single.PairBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open Geometry.Basic (length)
def books : List Book:=PairBlocks.Classification.SeventeenTen.SinglePair.Block000.books++PairBlocks.Classification.SeventeenTen.SinglePair.Block001.books++PairBlocks.Classification.SeventeenTen.SinglePair.Block002.books++PairBlocks.Classification.SeventeenTen.SinglePair.Block003.books++PairBlocks.Classification.SeventeenTen.SinglePair.Block004.books++PairBlocks.Classification.SeventeenTen.SinglePair.Block005.books++PairBlocks.Classification.SeventeenTen.SinglePair.Block006.books
theorem verified : books.all Book.valid=true:=by
  simp only [books,List.all_append,PairBlocks.Classification.SeventeenTen.SinglePair.Block000.checked.2,PairBlocks.Classification.SeventeenTen.SinglePair.Block001.checked.2,PairBlocks.Classification.SeventeenTen.SinglePair.Block002.checked.2,PairBlocks.Classification.SeventeenTen.SinglePair.Block003.checked.2,PairBlocks.Classification.SeventeenTen.SinglePair.Block004.checked.2,PairBlocks.Classification.SeventeenTen.SinglePair.Block005.checked.2,PairBlocks.Classification.SeventeenTen.SinglePair.Block006.checked.2,Bool.and_self]
theorem coverage : (books.flatMap Book.leaves).length=352 ∧ ∀ (k : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (s : Bool),
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 → (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=7) →
      books.any (fun p=>decide (p.key=k ∧ p.swap=s))=true:=by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
