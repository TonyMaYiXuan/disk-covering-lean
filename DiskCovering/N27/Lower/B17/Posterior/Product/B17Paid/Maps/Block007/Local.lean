module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block002
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block032
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block074
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block092

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block007.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 2 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block002.cached (address%32) key
  | 32 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block032.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | 74 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block074.cached (address%32) key
  | 92 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block092.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block007.Local
