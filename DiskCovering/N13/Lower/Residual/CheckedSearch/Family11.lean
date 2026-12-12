module

public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block000
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block001
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block002
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block003
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block004
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block005
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B11.Block006

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
open B11.GlobalSearch (family11_block000_checked family11_block001_checked family11_block002_checked family11_block003_checked family11_block004_checked family11_block005_checked family11_block006_checked)
open Search.GlobalSearch (checkFamily checkFamilyBatch_split checkFamily_eq_batch)

theorem family11_checked : checkFamily 11 = true := by
  rw [checkFamily_eq_batch 11 4]
  rw [checkFamilyBatch_split 11 4 0 42]
  rw [checkFamilyBatch_split 11 4 42 42]
  rw [checkFamilyBatch_split 11 4 84 42]
  rw [checkFamilyBatch_split 11 4 126 42]
  rw [checkFamilyBatch_split 11 4 168 42]
  rw [checkFamilyBatch_split 11 4 210 42]
  simp only [Nat.reduceAdd, family11_block000_checked, family11_block001_checked, family11_block002_checked,
    family11_block003_checked, family11_block004_checked, family11_block005_checked,
    family11_block006_checked, Bool.and_self]

end DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
