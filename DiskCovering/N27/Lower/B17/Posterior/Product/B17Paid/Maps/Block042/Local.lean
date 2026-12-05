module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block015
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block016
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block110

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block042.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 15 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block015.cached (address%32) key
  | 16 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block016.cached (address%32) key
  | 110 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block110.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block042.Local
