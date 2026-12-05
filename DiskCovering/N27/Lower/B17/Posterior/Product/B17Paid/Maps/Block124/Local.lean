module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block037
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block072
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block120

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block124.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 37 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block037.cached (address%32) key
  | 72 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block072.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | 120 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block120.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block124.Local
