module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block001
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block002
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block033
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block092

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block005.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 1 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block001.cached (address%32) key
  | 2 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block002.cached (address%32) key
  | 33 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block033.cached (address%32) key
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | 92 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block092.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block005.Local
