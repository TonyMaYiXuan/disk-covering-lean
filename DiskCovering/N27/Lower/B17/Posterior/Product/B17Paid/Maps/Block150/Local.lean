module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block090
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block091
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block125

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block150.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 90 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block090.cached (address%32) key
  | 91 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block091.cached (address%32) key
  | 125 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block125.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block150.Local
