module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block087
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block088
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block090
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block124

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block145.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 87 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block087.cached (address%32) key
  | 88 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block088.cached (address%32) key
  | 90 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block090.cached (address%32) key
  | 124 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block124.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block145.Local
