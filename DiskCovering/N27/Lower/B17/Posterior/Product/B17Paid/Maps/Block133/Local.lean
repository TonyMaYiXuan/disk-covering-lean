module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block078
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block079
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block088
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block090
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block121

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block133.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 78 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block078.cached (address%32) key
  | 79 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block079.cached (address%32) key
  | 88 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block088.cached (address%32) key
  | 90 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block090.cached (address%32) key
  | 121 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block121.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block133.Local
