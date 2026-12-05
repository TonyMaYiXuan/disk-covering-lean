module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block026
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block027
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block032
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block060.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 26 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block026.cached (address%32) key
  | 27 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block027.cached (address%32) key
  | 32 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block032.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block060.Local
