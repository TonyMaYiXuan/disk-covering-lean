module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block001
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block059
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block060
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block063

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block004.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 1 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block001.cached (address%32) key
  | 59 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block059.cached (address%32) key
  | 60 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block060.cached (address%32) key
  | 63 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block063.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block004.Local
