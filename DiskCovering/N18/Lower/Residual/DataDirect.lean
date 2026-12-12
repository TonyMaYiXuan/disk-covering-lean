module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N18.Lower.Residual.DataDirect.Block000
public import DiskCovering.N18.Lower.Residual.DataDirect.Block001
public import DiskCovering.N18.Lower.Residual.DataDirect.Block002
public import DiskCovering.N18.Lower.Residual.DataDirect.Block003
public import DiskCovering.N18.Lower.Residual.DataDirect.Block004
public import DiskCovering.N18.Lower.Residual.DataDirect.Block005
public import DiskCovering.N18.Lower.Residual.DataDirect.Block006
public import DiskCovering.N18.Lower.Residual.DataDirect.Block007
public import DiskCovering.N18.Lower.Residual.DataDirect.Block008

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.Forest.Data
open DataDirect.Forest.Data (records000 records000_check records000_length records001 records001_check records001_length records002 records002_check records002_length records003 records003_check records003_length records004 records004_check records004_length records005 records005_check records005_length records006 records006_check records006_length records007 records007_check records007_length records008 records008_check records008_length)
open Geometry.Basic (length)

def directBlocks :
    List {rows : List (Nat × DirectRecord) // rows.all (fun p => p.2.check) = true} := [
  ⟨records000, records000_check⟩,
  ⟨records001, records001_check⟩,
  ⟨records002, records002_check⟩,
  ⟨records003, records003_check⟩,
  ⟨records004, records004_check⟩,
  ⟨records005, records005_check⟩,
  ⟨records006, records006_check⟩,
  ⟨records007, records007_check⟩,
  ⟨records008, records008_check⟩]

def checkedDirectRecords :=
  DiskCovering.Exact.Certificate.IndexedBlocks.flattenCheckedLists (fun p : Nat × DirectRecord => p.2.check) directBlocks

def directRecords : List (Nat × DirectRecord) := checkedDirectRecords.val

theorem directRecords_check : directRecords.all (fun p => p.2.check) = true :=
  checkedDirectRecords.property

theorem direct_count : directRecords.length = 4179 := by
  change ((directBlocks.map Subtype.val).flatten).length = _
  rw [List.length_flatten, List.map_map]
  simp only [directBlocks, List.map_cons, List.map_nil, Function.comp_apply,
    records000_length,
    records001_length,
    records002_length,
    records003_length,
    records004_length,
    records005_length,
    records006_length,
    records007_length,
    records008_length]; decide +kernel

end DiskCovering.N18.Lower.Residual.Forest.Data
