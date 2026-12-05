module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block000
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block039
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block062
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block088
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block091
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block092

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block000.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 0 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block000.cached (address%32) key
  | 39 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block039.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 62 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block062.cached (address%32) key
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | 88 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block088.cached (address%32) key
  | 91 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block091.cached (address%32) key
  | 92 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block092.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block000.Local
