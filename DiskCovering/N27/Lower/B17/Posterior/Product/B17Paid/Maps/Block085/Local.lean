module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block034
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block045
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block072
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block073

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block085.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 34 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block034.cached (address%32) key
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 45 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block045.cached (address%32) key
  | 72 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block072.cached (address%32) key
  | 73 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block073.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block085.Local
