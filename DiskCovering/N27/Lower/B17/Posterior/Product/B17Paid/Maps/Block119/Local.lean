module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block031
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block068
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block088

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block119.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 31 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block031.cached (address%32) key
  | 68 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block068.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | 88 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block088.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block119.Local
