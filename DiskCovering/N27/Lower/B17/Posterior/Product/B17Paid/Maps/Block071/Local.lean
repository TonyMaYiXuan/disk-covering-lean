module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block033
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block034
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block053
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block069

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block071.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 33 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block033.cached (address%32) key
  | 34 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block034.cached (address%32) key
  | 53 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block053.cached (address%32) key
  | 69 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block069.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block071.Local
