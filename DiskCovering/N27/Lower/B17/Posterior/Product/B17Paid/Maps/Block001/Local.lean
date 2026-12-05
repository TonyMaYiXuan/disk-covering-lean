module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block000
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block029
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block090
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block092

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block001.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 0 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block000.cached (address%32) key
  | 29 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block029.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 90 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block090.cached (address%32) key
  | 92 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block092.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block001.Local
