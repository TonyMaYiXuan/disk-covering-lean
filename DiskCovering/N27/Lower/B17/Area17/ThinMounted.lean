module

public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Chunk00
public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Chunk01
public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Chunk02
public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Chunk03
public import DiskCovering.N27.Lower.B17.Area17.ThinMounts.Chunk04

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.ThinMounted

def bank : WordBlock := joinWords [
  DiskCovering.N27.Classification.Area17.ThinMounts.Chunk00.block,
  DiskCovering.N27.Classification.Area17.ThinMounts.Chunk01.block,
  DiskCovering.N27.Classification.Area17.ThinMounts.Chunk02.block,
  DiskCovering.N27.Classification.Area17.ThinMounts.Chunk03.block,
  DiskCovering.N27.Classification.Area17.ThinMounts.Chunk04.block
]

end DiskCovering.N27.Classification.Area17.ThinMounted
