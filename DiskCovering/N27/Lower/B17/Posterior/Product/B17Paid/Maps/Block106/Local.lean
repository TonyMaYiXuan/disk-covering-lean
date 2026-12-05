module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block040
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block058
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block117

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block106.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 40 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block040.cached (address%32) key
  | 58 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block058.cached (address%32) key
  | 117 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block117.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block106.Local
