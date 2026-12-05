module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block003
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block094
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block095

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block014.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 3 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block003.cached (address%32) key
  | 94 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block094.cached (address%32) key
  | 95 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block095.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block014.Local
