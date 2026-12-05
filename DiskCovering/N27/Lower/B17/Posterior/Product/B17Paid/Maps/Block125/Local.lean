module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block040
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block043
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block120

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block125.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 40 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block040.cached (address%32) key
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 43 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block043.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | 120 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block120.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block125.Local
