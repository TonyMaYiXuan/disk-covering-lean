module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.DataChunk00
public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.DataChunk01
public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.DataChunk02
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.DataChunk00
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.DataChunk01
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.DataChunk02

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions

def points : Array (Int × Int) := (
  Block000.block.rows ++
  Block001.block.rows ++
  Block002.block.rows ++
  Block003.block.rows ++
  Block004.block.rows ++
  Block005.block.rows ++
  Block006.block.rows ++
  Block007.block.rows ++
  Block008.block.rows ++
  Block009.block.rows ++
  Block010.block.rows ++
  Block011.block.rows ++
  Block012.block.rows ++
  Block013.block.rows ++
  Block014.block.rows ++
  Block015.block.rows ++
  Block016.block.rows ++
  Block017.block.rows ++
  Block018.block.rows ++
  Block019.block.rows ++
  Block020.block.rows ++
  Block021.block.rows ++
  Block022.block.rows ++
  Block023.block.rows ++
  Block024.block.rows ++
  Block025.block.rows ++
  Block026.block.rows ++
  Block027.block.rows ++
  Block028.block.rows ++
  Block029.block.rows ++
  Block030.block.rows ++
  Block031.block.rows).toArray
attribute [irreducible] points

theorem shape : points.size=2048 := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions
