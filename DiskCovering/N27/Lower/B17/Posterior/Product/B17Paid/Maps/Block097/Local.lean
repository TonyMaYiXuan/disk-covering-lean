module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block040
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block051
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block083
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block116

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block097.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 40 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block040.cached (address%32) key
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 51 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block051.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | 83 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block083.cached (address%32) key
  | 116 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block116.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block097.Local
