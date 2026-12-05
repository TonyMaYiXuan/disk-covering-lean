module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block046
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block047
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block083
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block115

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block091.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 46 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block046.cached (address%32) key
  | 47 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block047.cached (address%32) key
  | 83 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block083.cached (address%32) key
  | 115 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block115.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block091.Local
