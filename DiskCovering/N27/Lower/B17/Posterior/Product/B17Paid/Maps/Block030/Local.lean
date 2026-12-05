module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block009
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block104
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block105

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block030.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 9 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block009.cached (address%32) key
  | 104 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block104.cached (address%32) key
  | 105 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block105.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block030.Local
