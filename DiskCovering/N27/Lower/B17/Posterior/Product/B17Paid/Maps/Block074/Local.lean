module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block033
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block035
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block068
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block070
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block074.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 33 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block033.cached (address%32) key
  | 35 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block035.cached (address%32) key
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 68 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block068.cached (address%32) key
  | 70 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block070.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block074.Local
