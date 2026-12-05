module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block028
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block029
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block066
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block077

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block064.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 28 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block028.cached (address%32) key
  | 29 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block029.cached (address%32) key
  | 66 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block066.cached (address%32) key
  | 77 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block077.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block064.Local
