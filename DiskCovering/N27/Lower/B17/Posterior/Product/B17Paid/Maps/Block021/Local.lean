module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block006
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block098
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block099

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block021.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 6 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block006.cached (address%32) key
  | 98 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block098.cached (address%32) key
  | 99 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block099.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block021.Local
