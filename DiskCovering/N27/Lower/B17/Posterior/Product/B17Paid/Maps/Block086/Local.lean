module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block034
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block038
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block041
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block043
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block067
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block068
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block074

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block086.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 34 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block034.cached (address%32) key
  | 38 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block038.cached (address%32) key
  | 41 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block041.cached (address%32) key
  | 43 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block043.cached (address%32) key
  | 67 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block067.cached (address%32) key
  | 68 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block068.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | 74 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block074.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block086.Local
