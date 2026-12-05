module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block074
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block075
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block120

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block127.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 74 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block074.cached (address%32) key
  | 75 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block075.cached (address%32) key
  | 120 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block120.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block127.Local
