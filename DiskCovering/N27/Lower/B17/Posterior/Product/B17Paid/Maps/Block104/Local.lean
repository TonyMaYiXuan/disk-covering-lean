module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block034
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block056
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block057
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block117

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block104.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 34 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block034.cached (address%32) key
  | 56 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block056.cached (address%32) key
  | 57 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block057.cached (address%32) key
  | 117 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block117.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block104.Local
