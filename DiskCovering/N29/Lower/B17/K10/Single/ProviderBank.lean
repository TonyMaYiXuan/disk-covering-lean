module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderBlocks.Group00
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderBlocks.Group00
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderBlocks.Group01
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderBlocks.Group01
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderBlocks.Group02
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderBlocks.Group02

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers
open Geometry.Basic (length)
def books : List Book := ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block000.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block001.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block002.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block003.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block004.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block005.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block006.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block007.rows++ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block008.rows
theorem verified : books.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers.Book.valid=true:=by
  simp only [books,List.all_append,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block000.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block001.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block002.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block003.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block004.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block005.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block006.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block007.checked.2,ProviderBlocks.Classification.SeventeenTen.SinglePair.Providers.Block008.checked.2,Bool.and_self]
theorem coverage : books.length=247 ∧ (books.map (fun b=>(b.key,b.swap,b.event,b.path))).Nodup := by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Providers
