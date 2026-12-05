module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block008
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block101

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block025.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 8 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block008.cached (address%32) key
  | 101 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block101.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block025.Local
