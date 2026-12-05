module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block021
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block022
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block061
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block062
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block076

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block051.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 21 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block021.cached (address%32) key
  | 22 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block022.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 61 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block061.cached (address%32) key
  | 62 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block062.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 76 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block076.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block051.Local
