module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block026
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block064
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block077

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block059.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 26 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block026.cached (address%32) key
  | 64 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block064.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 77 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block077.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block059.Local
