module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block031
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block066
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block118

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block115.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 31 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block031.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 66 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block066.cached (address%32) key
  | 118 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block118.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block115.Local
