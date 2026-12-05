module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block027
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block028
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block076

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block062.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 27 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block027.cached (address%32) key
  | 28 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block028.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | 76 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block076.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block062.Local
