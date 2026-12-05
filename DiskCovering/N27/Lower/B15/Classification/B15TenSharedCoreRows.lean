module

public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreSound
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block000
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block001
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block002
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block003
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block004
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block005
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block006
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block007
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block008
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block009
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block010
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block011
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block012
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block013
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block014
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block015
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block016
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block017
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block018
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block019
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block020
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block021
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block022
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block023
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block024
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block025
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block026
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block027
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block028
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block029
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block030
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block031
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block032
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block033
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block034
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block035
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block036
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block037
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block038
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block039
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block040
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block041
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block042
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block043
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block044
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block045
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block046
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block047
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block048
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block049
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block050
public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreChecks.Block051

@[expose] public section

namespace DiskCovering.N27.Classification.B15TenSharedCore

def checkedRows (rows : List CoreRow) (h : rows.all CoreRow.check = true) :
    List {r : CoreRow // r.check = true} :=
  List.pmap (P := fun r => CoreRow.check r = true) (fun r checked => ⟨r, checked⟩) rows
    ((List.all_eq_true (p := CoreRow.check) (l := rows)).mp h)

def rows : List {r : CoreRow // r.check = true} :=
  ([checkedRows Block000.rows Block000.checked,
    checkedRows Block001.rows Block001.checked,
    checkedRows Block002.rows Block002.checked,
    checkedRows Block003.rows Block003.checked,
    checkedRows Block004.rows Block004.checked,
    checkedRows Block005.rows Block005.checked,
    checkedRows Block006.rows Block006.checked,
    checkedRows Block007.rows Block007.checked,
    checkedRows Block008.rows Block008.checked,
    checkedRows Block009.rows Block009.checked,
    checkedRows Block010.rows Block010.checked,
    checkedRows Block011.rows Block011.checked,
    checkedRows Block012.rows Block012.checked,
    checkedRows Block013.rows Block013.checked,
    checkedRows Block014.rows Block014.checked,
    checkedRows Block015.rows Block015.checked,
    checkedRows Block016.rows Block016.checked,
    checkedRows Block017.rows Block017.checked,
    checkedRows Block018.rows Block018.checked,
    checkedRows Block019.rows Block019.checked,
    checkedRows Block020.rows Block020.checked,
    checkedRows Block021.rows Block021.checked,
    checkedRows Block022.rows Block022.checked,
    checkedRows Block023.rows Block023.checked,
    checkedRows Block024.rows Block024.checked,
    checkedRows Block025.rows Block025.checked,
    checkedRows Block026.rows Block026.checked,
    checkedRows Block027.rows Block027.checked,
    checkedRows Block028.rows Block028.checked,
    checkedRows Block029.rows Block029.checked,
    checkedRows Block030.rows Block030.checked,
    checkedRows Block031.rows Block031.checked,
    checkedRows Block032.rows Block032.checked,
    checkedRows Block033.rows Block033.checked,
    checkedRows Block034.rows Block034.checked,
    checkedRows Block035.rows Block035.checked,
    checkedRows Block036.rows Block036.checked,
    checkedRows Block037.rows Block037.checked,
    checkedRows Block038.rows Block038.checked,
    checkedRows Block039.rows Block039.checked,
    checkedRows Block040.rows Block040.checked,
    checkedRows Block041.rows Block041.checked,
    checkedRows Block042.rows Block042.checked,
    checkedRows Block043.rows Block043.checked,
    checkedRows Block044.rows Block044.checked,
    checkedRows Block045.rows Block045.checked,
    checkedRows Block046.rows Block046.checked,
    checkedRows Block047.rows Block047.checked,
    checkedRows Block048.rows Block048.checked,
    checkedRows Block049.rows Block049.checked,
    checkedRows Block050.rows Block050.checked,
    checkedRows Block051.rows Block051.checked] : List (List {r : CoreRow // r.check = true})).flatten

end DiskCovering.N27.Classification.B15TenSharedCore
