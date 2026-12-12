module

public import DiskCovering.N21.Lower.Classification.SixDisk.Data

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SixDisk.Checks

open Energy.Analytic.Exact.CosineBoxCertificate

def fanBlock := DiskCovering.N21.Lower.Classification.SixDisk.Fast.blockCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup (DiskCovering.N21.Lower.Classification.SixDisk.Data.terms Data.Fan.response)
  0 DiskCovering.N21.Lower.Classification.SixDisk.Data.budget DiskCovering.N21.Lower.Classification.SixDisk.Data.target Data.Fan.tree DiskCovering.N21.Lower.Classification.SixDisk.Data.initial

def pathBlock := DiskCovering.N21.Lower.Classification.SixDisk.Fast.blockCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup (DiskCovering.N21.Lower.Classification.SixDisk.Data.terms Data.Path.response)
  0 DiskCovering.N21.Lower.Classification.SixDisk.Data.budget DiskCovering.N21.Lower.Classification.SixDisk.Data.target Data.Path.tree DiskCovering.N21.Lower.Classification.SixDisk.Data.initial

def earsBlock := DiskCovering.N21.Lower.Classification.SixDisk.Fast.blockCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup (DiskCovering.N21.Lower.Classification.SixDisk.Data.terms Data.Ears.response)
  0 DiskCovering.N21.Lower.Classification.SixDisk.Data.budget DiskCovering.N21.Lower.Classification.SixDisk.Data.target Data.Ears.tree DiskCovering.N21.Lower.Classification.SixDisk.Data.initial

/-- Every block retains its tasks from all three original physical models. -/
def blockCheck (i : Fin 8) : Bool := fanBlock i && (pathBlock i && earsBlock i)

theorem fan_of_blocks (h : ∀ i, blockCheck i = true) :
    DiskCovering.N21.Lower.Classification.SixDisk.Fast.treeCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup (DiskCovering.N21.Lower.Classification.SixDisk.Data.terms Data.Fan.response)
      0 DiskCovering.N21.Lower.Classification.SixDisk.Data.budget DiskCovering.N21.Lower.Classification.SixDisk.Data.target Data.Fan.tree DiskCovering.N21.Lower.Classification.SixDisk.Data.initial = true := by
  apply DiskCovering.N21.Lower.Classification.SixDisk.Fast.check_of_blocks
  intro i
  exact (Bool.and_eq_true_iff.mp (h i)).1

theorem path_of_blocks (h : ∀ i, blockCheck i = true) :
    DiskCovering.N21.Lower.Classification.SixDisk.Fast.treeCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup (DiskCovering.N21.Lower.Classification.SixDisk.Data.terms Data.Path.response)
      0 DiskCovering.N21.Lower.Classification.SixDisk.Data.budget DiskCovering.N21.Lower.Classification.SixDisk.Data.target Data.Path.tree DiskCovering.N21.Lower.Classification.SixDisk.Data.initial = true := by
  apply DiskCovering.N21.Lower.Classification.SixDisk.Fast.check_of_blocks
  intro i
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h i)).2).1

theorem ears_of_blocks (h : ∀ i, blockCheck i = true) :
    DiskCovering.N21.Lower.Classification.SixDisk.Fast.treeCheck DiskCovering.N21.Lower.Classification.SixDisk.Data.lookup (DiskCovering.N21.Lower.Classification.SixDisk.Data.terms Data.Ears.response)
      0 DiskCovering.N21.Lower.Classification.SixDisk.Data.budget DiskCovering.N21.Lower.Classification.SixDisk.Data.target Data.Ears.tree DiskCovering.N21.Lower.Classification.SixDisk.Data.initial = true := by
  apply DiskCovering.N21.Lower.Classification.SixDisk.Fast.check_of_blocks
  intro i
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h i)).2).2

end DiskCovering.N21.Lower.Classification.SixDisk.Checks
