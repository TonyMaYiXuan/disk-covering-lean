module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block010
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block105
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block106

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block031.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 10 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block010.cached (address%32) key
  | 105 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block105.cached (address%32) key
  | 106 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block106.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block031.Local
