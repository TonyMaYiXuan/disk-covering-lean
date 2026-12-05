module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N18.Lower.Forest.DataDirect.Block000
public import DiskCovering.N18.Lower.Forest.DataDirect.Block001
public import DiskCovering.N18.Lower.Forest.DataDirect.Block002
public import DiskCovering.N18.Lower.Forest.DataDirect.Block003
public import DiskCovering.N18.Lower.Forest.DataDirect.Block004
public import DiskCovering.N18.Lower.Forest.DataDirect.Block005
public import DiskCovering.N18.Lower.Forest.DataDirect.Block006
public import DiskCovering.N18.Lower.Forest.DataDirect.Block007
public import DiskCovering.N18.Lower.Forest.DataDirect.Block008
public import DiskCovering.N18.Lower.Forest.DataDirect.Block009
public import DiskCovering.N18.Lower.Forest.DataDirect.Block010
public import DiskCovering.N18.Lower.Forest.DataDirect.Block011
public import DiskCovering.N18.Lower.Forest.DataDirect.Block012
public import DiskCovering.N18.Lower.Forest.DataDirect.Block013
public import DiskCovering.N18.Lower.Forest.DataDirect.Block014
public import DiskCovering.N18.Lower.Forest.DataDirect.Block015
public import DiskCovering.N18.Lower.Forest.DataDirect.Block016
public import DiskCovering.N18.Lower.Forest.DataDirect.Block017
public import DiskCovering.N18.Lower.Forest.DataDirect.Block018
public import DiskCovering.N18.Lower.Forest.DataDirect.Block019
public import DiskCovering.N18.Lower.Forest.DataDirect.Block020
public import DiskCovering.N18.Lower.Forest.DataDirect.Block021
public import DiskCovering.N18.Lower.Forest.DataDirect.Block022
public import DiskCovering.N18.Lower.Forest.DataDirect.Block023
public import DiskCovering.N18.Lower.Forest.DataDirect.Block024
public import DiskCovering.N18.Lower.Forest.DataDirect.Block025
public import DiskCovering.N18.Lower.Forest.DataDirect.Block026
public import DiskCovering.N18.Lower.Forest.DataDirect.Block027
public import DiskCovering.N18.Lower.Forest.DataDirect.Block028
public import DiskCovering.N18.Lower.Forest.DataDirect.Block029
public import DiskCovering.N18.Lower.Forest.DataDirect.Block030
public import DiskCovering.N18.Lower.Forest.DataDirect.Block031
public import DiskCovering.N18.Lower.Forest.DataDirect.Block032
public import DiskCovering.N18.Lower.Forest.DataDirect.Block033
public import DiskCovering.N18.Lower.Forest.DataDirect.Block034
public import DiskCovering.N18.Lower.Forest.DataDirect.Block035
public import DiskCovering.N18.Lower.Forest.DataDirect.Block036
public import DiskCovering.N18.Lower.Forest.DataDirect.Block037
public import DiskCovering.N18.Lower.Forest.DataDirect.Block038
public import DiskCovering.N18.Lower.Forest.DataDirect.Block039
public import DiskCovering.N18.Lower.Forest.DataDirect.Block040
public import DiskCovering.N18.Lower.Forest.DataDirect.Block041
public import DiskCovering.N18.Lower.Forest.DataDirect.Block042
public import DiskCovering.N18.Lower.Forest.DataDirect.Block043
public import DiskCovering.N18.Lower.Forest.DataDirect.Block044
public import DiskCovering.N18.Lower.Forest.DataDirect.Block045
public import DiskCovering.N18.Lower.Forest.DataDirect.Block046
public import DiskCovering.N18.Lower.Forest.DataDirect.Block047
public import DiskCovering.N18.Lower.Forest.DataDirect.Block048
public import DiskCovering.N18.Lower.Forest.DataDirect.Block049
public import DiskCovering.N18.Lower.Forest.DataDirect.Block050
public import DiskCovering.N18.Lower.Forest.DataDirect.Block051
public import DiskCovering.N18.Lower.Forest.DataDirect.Block052

@[expose] public section

namespace DiskCovering.N18.Forest.Data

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
  ⟨records008, records008_check⟩,
  ⟨records009, records009_check⟩,
  ⟨records010, records010_check⟩,
  ⟨records011, records011_check⟩,
  ⟨records012, records012_check⟩,
  ⟨records013, records013_check⟩,
  ⟨records014, records014_check⟩,
  ⟨records015, records015_check⟩,
  ⟨records016, records016_check⟩,
  ⟨records017, records017_check⟩,
  ⟨records018, records018_check⟩,
  ⟨records019, records019_check⟩,
  ⟨records020, records020_check⟩,
  ⟨records021, records021_check⟩,
  ⟨records022, records022_check⟩,
  ⟨records023, records023_check⟩,
  ⟨records024, records024_check⟩,
  ⟨records025, records025_check⟩,
  ⟨records026, records026_check⟩,
  ⟨records027, records027_check⟩,
  ⟨records028, records028_check⟩,
  ⟨records029, records029_check⟩,
  ⟨records030, records030_check⟩,
  ⟨records031, records031_check⟩,
  ⟨records032, records032_check⟩,
  ⟨records033, records033_check⟩,
  ⟨records034, records034_check⟩,
  ⟨records035, records035_check⟩,
  ⟨records036, records036_check⟩,
  ⟨records037, records037_check⟩,
  ⟨records038, records038_check⟩,
  ⟨records039, records039_check⟩,
  ⟨records040, records040_check⟩,
  ⟨records041, records041_check⟩,
  ⟨records042, records042_check⟩,
  ⟨records043, records043_check⟩,
  ⟨records044, records044_check⟩,
  ⟨records045, records045_check⟩,
  ⟨records046, records046_check⟩,
  ⟨records047, records047_check⟩,
  ⟨records048, records048_check⟩,
  ⟨records049, records049_check⟩,
  ⟨records050, records050_check⟩,
  ⟨records051, records051_check⟩,
  ⟨records052, records052_check⟩]

def checkedDirectRecords :=
  IndexedBlocks.flattenCheckedLists (fun p : Nat × DirectRecord => p.2.check) directBlocks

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
    records008_length,
    records009_length,
    records010_length,
    records011_length,
    records012_length,
    records013_length,
    records014_length,
    records015_length,
    records016_length,
    records017_length,
    records018_length,
    records019_length,
    records020_length,
    records021_length,
    records022_length,
    records023_length,
    records024_length,
    records025_length,
    records026_length,
    records027_length,
    records028_length,
    records029_length,
    records030_length,
    records031_length,
    records032_length,
    records033_length,
    records034_length,
    records035_length,
    records036_length,
    records037_length,
    records038_length,
    records039_length,
    records040_length,
    records041_length,
    records042_length,
    records043_length,
    records044_length,
    records045_length,
    records046_length,
    records047_length,
    records048_length,
    records049_length,
    records050_length,
    records051_length,
    records052_length]; decide +kernel

end DiskCovering.N18.Forest.Data
