module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block000
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block001
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block035
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block039
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block041
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block061
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block092

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block002.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 0 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block000.cached (address%32) key
  | 1 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block001.cached (address%32) key
  | 35 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block035.cached (address%32) key
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 39 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block039.cached (address%32) key
  | 41 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block041.cached (address%32) key
  | 61 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block061.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 92 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block092.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block002.Local
