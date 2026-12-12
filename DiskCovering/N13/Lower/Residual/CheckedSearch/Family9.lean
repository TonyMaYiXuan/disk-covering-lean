module

public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block000
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block001
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block002
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block003
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block004
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block005
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block006
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block007
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block008
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block009
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block010
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block011
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block012
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block013
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block014
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block015
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block016
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block017
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block018
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block019
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block020
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block021
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block022
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block023
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block024
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block025
public import DiskCovering.N13.Lower.Residual.CheckedSearch.B9.Block026

public section

namespace DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
open B9.GlobalSearch (family9_block000_checked family9_block001_checked family9_block002_checked family9_block003_checked family9_block004_checked family9_block005_checked family9_block006_checked family9_block007_checked family9_block008_checked family9_block009_checked family9_block010_checked family9_block011_checked family9_block012_checked family9_block013_checked family9_block014_checked family9_block015_checked family9_block016_checked family9_block017_checked family9_block018_checked family9_block019_checked family9_block020_checked family9_block021_checked family9_block022_checked family9_block023_checked family9_block024_checked family9_block025_checked family9_block026_checked)
open Search.GlobalSearch (checkFamily checkFamilyBatch_split checkFamily_eq_batch)

theorem family9_checked : checkFamily 9 = true := by
  rw [checkFamily_eq_batch 9 4]
  rw [checkFamilyBatch_split 9 4 0 5]
  rw [checkFamilyBatch_split 9 4 5 7]
  rw [checkFamilyBatch_split 9 4 12 5]
  rw [checkFamilyBatch_split 9 4 17 6]
  rw [checkFamilyBatch_split 9 4 23 6]
  rw [checkFamilyBatch_split 9 4 29 5]
  rw [checkFamilyBatch_split 9 4 34 6]
  rw [checkFamilyBatch_split 9 4 40 5]
  rw [checkFamilyBatch_split 9 4 45 5]
  rw [checkFamilyBatch_split 9 4 50 6]
  rw [checkFamilyBatch_split 9 4 56 5]
  rw [checkFamilyBatch_split 9 4 61 6]
  rw [checkFamilyBatch_split 9 4 67 5]
  rw [checkFamilyBatch_split 9 4 72 6]
  rw [checkFamilyBatch_split 9 4 78 5]
  rw [checkFamilyBatch_split 9 4 83 6]
  rw [checkFamilyBatch_split 9 4 89 5]
  rw [checkFamilyBatch_split 9 4 94 5]
  rw [checkFamilyBatch_split 9 4 99 6]
  rw [checkFamilyBatch_split 9 4 105 6]
  rw [checkFamilyBatch_split 9 4 111 6]
  rw [checkFamilyBatch_split 9 4 117 5]
  rw [checkFamilyBatch_split 9 4 122 6]
  rw [checkFamilyBatch_split 9 4 128 6]
  rw [checkFamilyBatch_split 9 4 134 6]
  rw [checkFamilyBatch_split 9 4 140 5]
  simp only [Nat.reduceAdd, family9_block000_checked, family9_block001_checked, family9_block002_checked,
    family9_block003_checked, family9_block004_checked, family9_block005_checked,
    family9_block006_checked, family9_block007_checked, family9_block008_checked,
    family9_block009_checked, family9_block010_checked, family9_block011_checked,
    family9_block012_checked, family9_block013_checked, family9_block014_checked,
    family9_block015_checked, family9_block016_checked, family9_block017_checked,
    family9_block018_checked, family9_block019_checked, family9_block020_checked,
    family9_block021_checked, family9_block022_checked, family9_block023_checked,
    family9_block024_checked, family9_block025_checked, family9_block026_checked, Bool.and_self]

end DiskCovering.N13.Lower.Residual.CheckedSearch.GlobalSearch
