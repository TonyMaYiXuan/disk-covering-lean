module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block088
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block089
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block124
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block125

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block147.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 88 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block088.cached (address%32) key
  | 89 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block089.cached (address%32) key
  | 124 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block124.cached (address%32) key
  | 125 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block125.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block147.Local
