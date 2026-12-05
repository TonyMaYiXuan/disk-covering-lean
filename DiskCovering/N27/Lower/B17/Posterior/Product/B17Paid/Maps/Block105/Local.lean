module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block057
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block058
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block085
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block117

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block105.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 57 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block057.cached (address%32) key
  | 58 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block058.cached (address%32) key
  | 85 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block085.cached (address%32) key
  | 117 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block117.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block105.Local
