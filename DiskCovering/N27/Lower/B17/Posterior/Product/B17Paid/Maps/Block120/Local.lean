module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block035
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block068
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block070
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block119

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block120.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 35 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block035.cached (address%32) key
  | 68 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block068.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | 70 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block070.cached (address%32) key
  | 119 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block119.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block120.Local
