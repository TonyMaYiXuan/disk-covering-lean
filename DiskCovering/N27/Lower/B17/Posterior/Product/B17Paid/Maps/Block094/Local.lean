module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block048
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block049
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block115

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block094.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 48 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block048.cached (address%32) key
  | 49 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block049.cached (address%32) key
  | 115 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block115.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block094.Local
