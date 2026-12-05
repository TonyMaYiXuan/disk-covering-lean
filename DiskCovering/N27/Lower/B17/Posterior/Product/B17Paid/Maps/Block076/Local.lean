module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block034
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block037
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block070
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block083
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block076.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 34 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block034.cached (address%32) key
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 37 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block037.cached (address%32) key
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 70 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block070.cached (address%32) key
  | 83 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block083.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block076.Local
