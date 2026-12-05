module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block076
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block077
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block120
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block121

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block130.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 76 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block076.cached (address%32) key
  | 77 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block077.cached (address%32) key
  | 120 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block120.cached (address%32) key
  | 121 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block121.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block130.Local
