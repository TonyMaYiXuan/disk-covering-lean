module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block037
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block038
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block045
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block053
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block077.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 37 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block037.cached (address%32) key
  | 38 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block038.cached (address%32) key
  | 45 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block045.cached (address%32) key
  | 53 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block053.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block077.Local
