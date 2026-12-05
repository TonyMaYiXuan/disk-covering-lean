module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block052
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block053
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block116

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block099.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 52 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block052.cached (address%32) key
  | 53 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block053.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | 116 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block116.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block099.Local
