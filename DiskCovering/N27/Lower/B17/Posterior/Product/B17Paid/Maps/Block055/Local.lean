module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block024
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block060
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block064
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block076
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block087
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block112

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block055.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 24 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block024.cached (address%32) key
  | 60 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block060.cached (address%32) key
  | 64 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block064.cached (address%32) key
  | 76 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block076.cached (address%32) key
  | 87 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block087.cached (address%32) key
  | 112 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block112.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block055.Local
