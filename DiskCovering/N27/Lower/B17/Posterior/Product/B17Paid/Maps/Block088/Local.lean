module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block033
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block044
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block114

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block088.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 33 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block033.cached (address%32) key
  | 44 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block044.cached (address%32) key
  | 114 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block114.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block088.Local
