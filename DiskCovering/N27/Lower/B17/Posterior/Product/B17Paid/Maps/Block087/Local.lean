module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block043
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block044
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block072
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block114

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block087.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 43 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block043.cached (address%32) key
  | 44 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block044.cached (address%32) key
  | 72 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block072.cached (address%32) key
  | 114 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block114.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block087.Local
