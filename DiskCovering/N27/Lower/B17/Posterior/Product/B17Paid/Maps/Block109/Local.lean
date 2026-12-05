module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block060
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block061
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block118

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block109.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 60 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block060.cached (address%32) key
  | 61 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block061.cached (address%32) key
  | 118 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block118.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block109.Local
