module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block035
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block037
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block038
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block040
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block041
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block074
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block114

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block082.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 35 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block035.cached (address%32) key
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 37 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block037.cached (address%32) key
  | 38 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block038.cached (address%32) key
  | 40 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block040.cached (address%32) key
  | 41 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block041.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | 74 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block074.cached (address%32) key
  | 114 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block114.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block082.Local
