module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block031
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block032
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block044
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block053
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block054
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block057
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block069.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 31 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block031.cached (address%32) key
  | 32 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block032.cached (address%32) key
  | 44 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block044.cached (address%32) key
  | 53 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block053.cached (address%32) key
  | 54 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block054.cached (address%32) key
  | 57 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block057.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block069.Local
