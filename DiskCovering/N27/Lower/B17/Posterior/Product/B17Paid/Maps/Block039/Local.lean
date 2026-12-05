module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block013
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block014

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block039.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 13 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block013.cached (address%32) key
  | 14 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block014.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block039.Local
