module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block080
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block081
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block122

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block135.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 80 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block080.cached (address%32) key
  | 81 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block081.cached (address%32) key
  | 122 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block122.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block135.Local
