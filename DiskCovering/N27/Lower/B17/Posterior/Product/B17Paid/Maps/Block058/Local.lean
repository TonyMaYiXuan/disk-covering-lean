module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block025
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block026
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block062
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block064
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block087
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block112

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block058.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 25 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block025.cached (address%32) key
  | 26 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block026.cached (address%32) key
  | 62 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block062.cached (address%32) key
  | 64 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block064.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 87 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block087.cached (address%32) key
  | 112 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block112.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block058.Local
