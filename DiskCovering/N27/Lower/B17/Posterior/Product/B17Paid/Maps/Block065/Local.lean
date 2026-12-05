module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block029
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block031
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block066
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block112

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block065.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 29 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block029.cached (address%32) key
  | 31 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block031.cached (address%32) key
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | 66 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block066.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 112 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block112.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block065.Local
