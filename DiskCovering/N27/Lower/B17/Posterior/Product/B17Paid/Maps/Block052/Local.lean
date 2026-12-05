module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block022
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block023
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block032
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block043
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block062

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block052.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 22 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block022.cached (address%32) key
  | 23 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block023.cached (address%32) key
  | 32 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block032.cached (address%32) key
  | 43 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block043.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 62 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block062.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block052.Local
