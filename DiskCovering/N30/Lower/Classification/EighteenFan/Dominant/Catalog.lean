module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Block000

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant

def row0 : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→I→Row := ![Block000.row,Block001.row,Block002.row,Block003.row,Block004.row,Block005.row,Block006.row,Block007.row,Block008.row,Block009.row]
theorem accepted0 (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) (p : I) : Accepted (network 0) r p (row0 r p) := by
  fin_cases r <;> first | exact Block000.accepted p | exact Block001.accepted p | exact Block002.accepted p | exact Block003.accepted p | exact Block004.accepted p | exact Block005.accepted p | exact Block006.accepted p | exact Block007.accepted p | exact Block008.accepted p | exact Block009.accepted p

def row1 : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→I→Row := ![Block010.row,Block011.row,Block012.row,Block013.row,Block014.row,Block015.row,Block016.row,Block017.row,Block018.row,Block019.row]
theorem accepted1 (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) (p : I) : Accepted (network 1) r p (row1 r p) := by
  fin_cases r <;> first | exact Block010.accepted p | exact Block011.accepted p | exact Block012.accepted p | exact Block013.accepted p | exact Block014.accepted p | exact Block015.accepted p | exact Block016.accepted p | exact Block017.accepted p | exact Block018.accepted p | exact Block019.accepted p

def row2 : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→I→Row := ![Block020.row,Block021.row,Block022.row,Block023.row,Block024.row,Block025.row,Block026.row,Block027.row,Block028.row,Block029.row]
theorem accepted2 (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) (p : I) : Accepted (network 2) r p (row2 r p) := by
  fin_cases r <;> first | exact Block020.accepted p | exact Block021.accepted p | exact Block022.accepted p | exact Block023.accepted p | exact Block024.accepted p | exact Block025.accepted p | exact Block026.accepted p | exact Block027.accepted p | exact Block028.accepted p | exact Block029.accepted p

def row3 : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→I→Row := ![Block030.row,Block031.row,Block032.row,Block033.row,Block034.row,Block035.row,Block036.row,Block037.row,Block038.row,Block039.row]
theorem accepted3 (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) (p : I) : Accepted (network 3) r p (row3 r p) := by
  fin_cases r <;> first | exact Block030.accepted p | exact Block031.accepted p | exact Block032.accepted p | exact Block033.accepted p | exact Block034.accepted p | exact Block035.accepted p | exact Block036.accepted p | exact Block037.accepted p | exact Block038.accepted p | exact Block039.accepted p

def source : DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Rest→DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role→I→Row := ![row0,row1,row2,row3]
theorem accepted (s : DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Rest) (r : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Role) (p : I) : Accepted (network s) r p (source s r p) := by
  fin_cases s <;> first | exact accepted0 r p | exact accepted1 r p | exact accepted2 r p | exact accepted3 r p
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant
