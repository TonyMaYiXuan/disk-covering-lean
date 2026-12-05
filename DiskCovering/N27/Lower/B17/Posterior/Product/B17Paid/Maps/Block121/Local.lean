module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block037
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block041
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block070
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block119

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block121.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 37 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block037.cached (address%32) key
  | 41 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block041.cached (address%32) key
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 70 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block070.cached (address%32) key
  | 119 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block119.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block121.Local
