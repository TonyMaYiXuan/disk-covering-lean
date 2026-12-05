module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block002
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block003
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block093
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block094

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block012.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 2 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block002.cached (address%32) key
  | 3 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block003.cached (address%32) key
  | 93 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block093.cached (address%32) key
  | 94 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block094.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block012.Local
