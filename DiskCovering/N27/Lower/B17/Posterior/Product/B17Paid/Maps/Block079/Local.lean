module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block038
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block039
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block072
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block114

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block079.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 38 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block038.cached (address%32) key
  | 39 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block039.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | 72 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block072.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | 114 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block114.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block079.Local
