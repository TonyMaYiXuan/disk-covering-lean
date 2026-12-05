module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block036
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block038
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block042
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block053
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block071
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Bank.Block113

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block075.Local

def lookup (address key : Nat) : Option Cached :=
  match address/32 with
  | 36 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block036.cached (address%32) key
  | 38 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block038.cached (address%32) key
  | 42 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block042.cached (address%32) key
  | 53 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block053.cached (address%32) key
  | 71 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block071.cached (address%32) key
  | 113 => getSource DiskCovering.N27.Posterior.Product.B17Paid.Bank.Block113.cached (address%32) key
  | _ => none

end DiskCovering.N27.Posterior.Product.B17Paid.Maps.Block075.Local
