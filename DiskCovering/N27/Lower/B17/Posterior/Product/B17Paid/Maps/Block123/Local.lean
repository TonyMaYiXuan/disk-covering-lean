module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block068
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block072
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block119
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block120

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block123.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 68 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block068.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | 72 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block072.cached (address%32) key
  | 119 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block119.cached (address%32) key
  | 120 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block120.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block123.Local
