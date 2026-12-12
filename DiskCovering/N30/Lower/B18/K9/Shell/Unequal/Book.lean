module

public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Price
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.PriceBank.Block000
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.PriceBank.Block001
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.PriceBank.Block002

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
open PriceBank.B18Actual.NineUnequal (priceCode0 priceCode1 priceCode2)

def book : Array Price := ((parsePricesCS priceCode0) ++ (parsePricesCS priceCode1) ++ (parsePricesCS priceCode2)).toArray

def block := blockWith book

end DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
