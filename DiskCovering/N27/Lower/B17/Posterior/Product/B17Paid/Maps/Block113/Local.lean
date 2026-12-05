module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block064
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block118

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block113.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | 64 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block064.cached (address%32) key
  | 118 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block118.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block113.Local
