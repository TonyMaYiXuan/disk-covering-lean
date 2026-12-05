module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block035
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block040
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block045
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block081.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 35 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block035.cached (address%32) key
  | 40 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block040.cached (address%32) key
  | 45 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block045.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block081.Local
