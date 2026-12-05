module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block021
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block061
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block075

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block050.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 21 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block021.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 61 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block061.cached (address%32) key
  | 75 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block075.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block050.Local
