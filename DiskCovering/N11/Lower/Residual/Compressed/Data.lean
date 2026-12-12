module

public import DiskCovering.N11.Lower.Residual.Compressed.GraphData.Block000
public import DiskCovering.N11.Lower.Residual.Compressed.GraphData.Block001
public import DiskCovering.N11.Lower.Residual.Compressed.GraphData.Block002
public import DiskCovering.N11.Lower.Residual.Compressed.DataGraphWheel
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialData.Block000
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialData.Block001
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialData.Block002
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialData.Block003
public import DiskCovering.N11.Lower.Residual.Compressed.PolynomialData.Block004
public import DiskCovering.N11.Lower.Residual.Compressed.DataPolynomialWheel
public import DiskCovering.N11.Lower.Residual.Compressed.DataTables

@[expose] public section

/-!
Generated finite residual data module.
-/
namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11
open GraphData.ResidualCompressedData11 (graph10_0 graph10_1 graph10_10 graph10_11 graph10_12 graph10_13 graph10_14 graph10_15 graph10_16 graph10_2 graph10_3 graph10_4 graph10_5 graph10_6 graph10_7 graph10_8 graph10_9 graph9_0 graph9_1 graph9_10 graph9_11 graph9_12 graph9_13 graph9_14 graph9_15 graph9_16 graph9_17 graph9_18 graph9_19 graph9_2 graph9_20 graph9_3 graph9_4 graph9_5 graph9_6 graph9_7 graph9_8 graph9_9)
open PolynomialData.ResidualCompressedData11 (squares10_0 squares10_1 squares10_10 squares10_11 squares10_12 squares10_13 squares10_14 squares10_15 squares10_16 squares10_2 squares10_3 squares10_4 squares10_5 squares10_6 squares10_7 squares10_8 squares10_9)
open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : Certificate where
  ordinary9 := (fun i => match i.val with | 0 => ⟨graph9_0,noSquares 9⟩ | 1 => ⟨graph9_1,noSquares 9⟩ | 2 => ⟨graph9_2,noSquares 9⟩ | 3 => ⟨graph9_3,noSquares 9⟩ | 4 => ⟨graph9_4,noSquares 9⟩ | 5 => ⟨graph9_5,noSquares 9⟩ | 6 => ⟨graph9_6,noSquares 9⟩ | 7 => ⟨graph9_7,noSquares 9⟩ | 8 => ⟨graph9_8,noSquares 9⟩ | 9 => ⟨graph9_9,noSquares 9⟩ | 10 => ⟨graph9_10,noSquares 9⟩ | 11 => ⟨graph9_11,noSquares 9⟩ | 12 => ⟨graph9_12,noSquares 9⟩ | 13 => ⟨graph9_13,noSquares 9⟩ | 14 => ⟨graph9_14,noSquares 9⟩ | 15 => ⟨graph9_15,noSquares 9⟩ | 16 => ⟨graph9_16,noSquares 9⟩ | 17 => ⟨graph9_17,noSquares 9⟩ | 18 => ⟨graph9_18,noSquares 9⟩ | 19 => ⟨graph9_19,noSquares 9⟩ | _ => ⟨graph9_20,noSquares 9⟩)
  ordinary10 := (fun i => match i.val with | 0 => ⟨graph10_0,squares10_0⟩ | 1 => ⟨graph10_1,squares10_1⟩ | 2 => ⟨graph10_2,squares10_2⟩ | 3 => ⟨graph10_3,squares10_3⟩ | 4 => ⟨graph10_4,squares10_4⟩ | 5 => ⟨graph10_5,squares10_5⟩ | 6 => ⟨graph10_6,squares10_6⟩ | 7 => ⟨graph10_7,squares10_7⟩ | 8 => ⟨graph10_8,squares10_8⟩ | 9 => ⟨graph10_9,squares10_9⟩ | 10 => ⟨graph10_10,squares10_10⟩ | 11 => ⟨graph10_11,squares10_11⟩ | 12 => ⟨graph10_12,squares10_12⟩ | 13 => ⟨graph10_13,squares10_13⟩ | 14 => ⟨graph10_14,squares10_14⟩ | 15 => ⟨graph10_15,squares10_15⟩ | _ => ⟨graph10_16,squares10_16⟩)
  wheelGraph := wheelGraph
  wheelPolynomial := wheelPolynomial
  table9 := table9
  table10 := table10
  wheelTable := wheelTable

end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressedData11
