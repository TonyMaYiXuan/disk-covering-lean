module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block041
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block074
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block082
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block114

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block083.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 41 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block041.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | 74 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block074.cached (address%32) key
  | 82 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block082.cached (address%32) key
  | 114 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block114.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block083.Local
