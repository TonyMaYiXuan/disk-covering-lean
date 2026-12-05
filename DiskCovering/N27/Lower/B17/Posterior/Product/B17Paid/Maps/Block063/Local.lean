module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block028
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block064
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block066
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block076

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block063.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 28 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block028.cached (address%32) key
  | 64 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block064.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 66 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block066.cached (address%32) key
  | 76 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block076.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block063.Local
