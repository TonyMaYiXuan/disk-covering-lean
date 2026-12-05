module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block027
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block033
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block060
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block065
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block112

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block061.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 27 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block027.cached (address%32) key
  | 33 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block033.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 60 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block060.cached (address%32) key
  | 65 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block065.cached (address%32) key
  | 112 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block112.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block061.Local
