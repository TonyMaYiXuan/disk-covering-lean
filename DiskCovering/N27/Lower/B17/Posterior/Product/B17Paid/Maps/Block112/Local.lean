module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block061
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block062
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block118

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block112.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 61 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block061.cached (address%32) key
  | 62 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block062.cached (address%32) key
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | 118 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block118.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block112.Local
