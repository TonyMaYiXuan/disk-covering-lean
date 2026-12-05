module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block011
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block108
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block109

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block035.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 11 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block011.cached (address%32) key
  | 108 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block108.cached (address%32) key
  | 109 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block109.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block035.Local
