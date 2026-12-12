module

public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block000
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block001
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block002
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block003
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block004
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block005
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block006
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block007
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block008
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block009
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block010
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block011
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B10.Block012

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
open B10.GlobalSearch (family10_block000_checked family10_block001_checked family10_block002_checked family10_block003_checked family10_block004_checked family10_block005_checked family10_block006_checked family10_block007_checked family10_block008_checked family10_block009_checked family10_block010_checked family10_block011_checked family10_block012_checked)
open Search.GlobalSearch (checkFamily checkFamilyBatch_split checkFamily_eq_batch)

theorem family10_checked : checkFamily 10 = true := by
  rw [checkFamily_eq_batch 10 4]
  rw [checkFamilyBatch_split 10 4 0 18]
  rw [checkFamilyBatch_split 10 4 18 18]
  rw [checkFamilyBatch_split 10 4 36 18]
  rw [checkFamilyBatch_split 10 4 54 18]
  rw [checkFamilyBatch_split 10 4 72 18]
  rw [checkFamilyBatch_split 10 4 90 18]
  rw [checkFamilyBatch_split 10 4 108 18]
  rw [checkFamilyBatch_split 10 4 126 18]
  rw [checkFamilyBatch_split 10 4 144 18]
  rw [checkFamilyBatch_split 10 4 162 18]
  rw [checkFamilyBatch_split 10 4 180 18]
  rw [checkFamilyBatch_split 10 4 198 18]
  simp only [Nat.reduceAdd, family10_block000_checked, family10_block001_checked, family10_block002_checked,
    family10_block003_checked, family10_block004_checked, family10_block005_checked,
    family10_block006_checked, family10_block007_checked, family10_block008_checked,
    family10_block009_checked, family10_block010_checked, family10_block011_checked,
    family10_block012_checked, Bool.and_self]

end DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
