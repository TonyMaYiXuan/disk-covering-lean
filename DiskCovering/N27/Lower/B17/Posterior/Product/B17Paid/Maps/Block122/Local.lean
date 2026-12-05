module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block070
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block119

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block122.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 70 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block070.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | 119 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block119.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block122.Local
