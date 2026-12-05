module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block031
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block068
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block079
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block119

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block118.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 31 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block031.cached (address%32) key
  | 68 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block068.cached (address%32) key
  | 79 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block079.cached (address%32) key
  | 119 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block119.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block118.Local
