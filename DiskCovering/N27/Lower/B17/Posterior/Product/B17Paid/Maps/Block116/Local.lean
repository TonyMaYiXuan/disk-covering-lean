module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block066
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block118
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block119

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block116.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 66 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block066.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 118 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block118.cached (address%32) key
  | 119 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block119.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block116.Local
