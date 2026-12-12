module

public import DiskCovering.N20.Lower.Residual.SourceData.Block000
public import DiskCovering.N20.Lower.Residual.SourceData.Block001
public import DiskCovering.N20.Lower.Residual.SourceData.Block002
public import DiskCovering.N20.Lower.Residual.SourceData.Block003
public import DiskCovering.N20.Lower.Residual.SourceData.Block004
public import DiskCovering.N20.Lower.Residual.SourceData.Block005
public import DiskCovering.N20.Lower.Residual.SourceData.Block006
public import DiskCovering.N20.Lower.Residual.SourceData.Block007
public import DiskCovering.N20.Lower.Residual.SourceData.Block008
public import DiskCovering.N20.Lower.Residual.SourceData.Block009
public import DiskCovering.N20.Lower.Residual.SourceData.Block010
public import DiskCovering.N20.Lower.Residual.SourceData.Block011
public import DiskCovering.N20.Lower.Residual.SourceData.Block012
public import DiskCovering.N20.Lower.Residual.SourceData.Block013
public import DiskCovering.N20.Lower.Residual.SourceData.Block014
public import DiskCovering.N20.Lower.Residual.SourceData.Block015
public import DiskCovering.N20.Lower.Residual.SourceData.Block016
public import DiskCovering.N20.Lower.Residual.SourceData.Block017
public import DiskCovering.N20.Lower.Residual.SourceData.Block018
public import DiskCovering.N20.Lower.Residual.SourceData.Block019
public import DiskCovering.N20.Lower.Residual.SourceData.Block020
public import DiskCovering.N20.Lower.Residual.SourceData.Block021
public import DiskCovering.N20.Lower.Residual.SourceData.Block022
public import DiskCovering.N20.Lower.Residual.SourceData.Block023
public import DiskCovering.N20.Lower.Residual.SourceData.Block024
public import DiskCovering.N20.Lower.Residual.SourceData.Block025
public import DiskCovering.N20.Lower.Residual.SourceData.Block026
public import DiskCovering.N20.Lower.Residual.SourceData.Block027
public import DiskCovering.N20.Lower.Residual.SourceData.Block028
public import DiskCovering.N20.Lower.Residual.SourceData.Block029
public import DiskCovering.N20.Lower.Residual.SourceData.Block030
public import DiskCovering.N20.Lower.Residual.SourceData.Block031
public import DiskCovering.N20.Lower.Residual.SourceData.Block032
public import DiskCovering.N20.Lower.Residual.SourceData.Block033
public import DiskCovering.N20.Lower.Residual.SourceData.Block034
public import DiskCovering.N20.Lower.Residual.SourceData.Block035
public import DiskCovering.N20.Lower.Residual.SourceData.Block036
public import DiskCovering.N20.Lower.Residual.SourceData.Block037
public import DiskCovering.N20.Lower.Residual.SourceData.Block038
public import DiskCovering.N20.Lower.Residual.SourceData.Block039
public import DiskCovering.N20.Lower.Residual.SourceData.Block040
public import DiskCovering.N20.Lower.Residual.SourceData.Block041
public import DiskCovering.N20.Lower.Residual.SourceData.Block042
public import DiskCovering.N20.Lower.Residual.SourceData.Block043
public import DiskCovering.N20.Lower.Residual.SourceData.Block044
public import DiskCovering.N20.Lower.Residual.SourceData.Block045
public import DiskCovering.N20.Lower.Residual.SourceData.Block046
public import DiskCovering.N20.Lower.Residual.SourceData.Block047
public import DiskCovering.N20.Lower.Residual.SourceData.Block048
public import DiskCovering.N20.Lower.Residual.SourceData.Block049
public import DiskCovering.N20.Lower.Residual.SourceData.Block050
public import DiskCovering.N20.Lower.Residual.SourceData.Block051
public import DiskCovering.N20.Lower.Residual.SourceData.Block052
public import DiskCovering.N20.Lower.Residual.SourceData.Block053
public import DiskCovering.N20.Lower.Residual.SourceData.Block054
public import DiskCovering.N20.Lower.Residual.SourceData.Block055
public import DiskCovering.N20.Lower.Residual.SourceData.Block056
public import DiskCovering.N20.Lower.Residual.SourceData.Block057
public import DiskCovering.N20.Lower.Residual.SourceData.Block058
public import DiskCovering.N20.Lower.Residual.SourceData.Block059
public import DiskCovering.N20.Lower.Residual.SourceData.Block060
public import DiskCovering.N20.Lower.Residual.SourceData.Block061
public import DiskCovering.N20.Lower.Residual.SourceData.Block062
public import DiskCovering.N20.Lower.Residual.SourceData.Block063
public import DiskCovering.N20.Lower.Residual.SourceData.Block064
public import DiskCovering.N20.Lower.Residual.SourceData.Block065
public import DiskCovering.N20.Lower.Residual.SourceData.Block066
public import DiskCovering.N20.Lower.Residual.SourceData.Block067

@[expose] public section

namespace DiskCovering.N20.Lower.Residual.Forest.ActualInput
open Geometry.Basic (length)

def sourceBlocks : List ((n : Nat) × SourceBlock n) := [
  ⟨2456, SourceData.Forest.Block000.checked⟩,
  ⟨2148, SourceData.Forest.Block001.checked⟩,
  ⟨1959, SourceData.Forest.Block002.checked⟩,
  ⟨1826, SourceData.Forest.Block003.checked⟩,
  ⟨1965, SourceData.Forest.Block004.checked⟩,
  ⟨1869, SourceData.Forest.Block005.checked⟩,
  ⟨1120, SourceData.Forest.Block006.checked⟩,
  ⟨1407, SourceData.Forest.Block007.checked⟩,
  ⟨1959, SourceData.Forest.Block008.checked⟩,
  ⟨1109, SourceData.Forest.Block009.checked⟩,
  ⟨787, SourceData.Forest.Block010.checked⟩,
  ⟨1349, SourceData.Forest.Block011.checked⟩,
  ⟨939, SourceData.Forest.Block012.checked⟩,
  ⟨950, SourceData.Forest.Block013.checked⟩,
  ⟨2406, SourceData.Forest.Block014.checked⟩,
  ⟨822, SourceData.Forest.Block015.checked⟩,
  ⟨1078, SourceData.Forest.Block016.checked⟩,
  ⟨1041, SourceData.Forest.Block017.checked⟩,
  ⟨1148, SourceData.Forest.Block018.checked⟩,
  ⟨1466, SourceData.Forest.Block019.checked⟩,
  ⟨2012, SourceData.Forest.Block020.checked⟩,
  ⟨1420, SourceData.Forest.Block021.checked⟩,
  ⟨593, SourceData.Forest.Block022.checked⟩,
  ⟨1159, SourceData.Forest.Block023.checked⟩,
  ⟨901, SourceData.Forest.Block024.checked⟩,
  ⟨1262, SourceData.Forest.Block025.checked⟩,
  ⟨1019, SourceData.Forest.Block026.checked⟩,
  ⟨1176, SourceData.Forest.Block027.checked⟩,
  ⟨973, SourceData.Forest.Block028.checked⟩,
  ⟨1291, SourceData.Forest.Block029.checked⟩,
  ⟨948, SourceData.Forest.Block030.checked⟩,
  ⟨1319, SourceData.Forest.Block031.checked⟩,
  ⟨1798, SourceData.Forest.Block032.checked⟩,
  ⟨1149, SourceData.Forest.Block033.checked⟩,
  ⟨1642, SourceData.Forest.Block034.checked⟩,
  ⟨1064, SourceData.Forest.Block035.checked⟩,
  ⟨1660, SourceData.Forest.Block036.checked⟩,
  ⟨1055, SourceData.Forest.Block037.checked⟩,
  ⟨1670, SourceData.Forest.Block038.checked⟩,
  ⟨1247, SourceData.Forest.Block039.checked⟩,
  ⟨394, SourceData.Forest.Block040.checked⟩,
  ⟨373, SourceData.Forest.Block041.checked⟩,
  ⟨385, SourceData.Forest.Block042.checked⟩,
  ⟨340, SourceData.Forest.Block043.checked⟩,
  ⟨307, SourceData.Forest.Block044.checked⟩,
  ⟨384, SourceData.Forest.Block045.checked⟩,
  ⟨354, SourceData.Forest.Block046.checked⟩,
  ⟨309, SourceData.Forest.Block047.checked⟩,
  ⟨303, SourceData.Forest.Block048.checked⟩,
  ⟨317, SourceData.Forest.Block049.checked⟩,
  ⟨356, SourceData.Forest.Block050.checked⟩,
  ⟨384, SourceData.Forest.Block051.checked⟩,
  ⟨379, SourceData.Forest.Block052.checked⟩,
  ⟨396, SourceData.Forest.Block053.checked⟩,
  ⟨406, SourceData.Forest.Block054.checked⟩,
  ⟨409, SourceData.Forest.Block055.checked⟩,
  ⟨312, SourceData.Forest.Block056.checked⟩,
  ⟨282, SourceData.Forest.Block057.checked⟩,
  ⟨190, SourceData.Forest.Block058.checked⟩,
  ⟨285, SourceData.Forest.Block059.checked⟩,
  ⟨278, SourceData.Forest.Block060.checked⟩,
  ⟨259, SourceData.Forest.Block061.checked⟩,
  ⟨259, SourceData.Forest.Block062.checked⟩,
  ⟨328, SourceData.Forest.Block063.checked⟩,
  ⟨319, SourceData.Forest.Block064.checked⟩,
  ⟨431, SourceData.Forest.Block065.checked⟩,
  ⟨359, SourceData.Forest.Block066.checked⟩,
  ⟨171, SourceData.Forest.Block067.checked⟩]

def noncandidate : Array RawRecord :=
  (sourceBlocks.flatMap (fun b => b.2.block.rows)).toArray

private theorem length_blocks (bs : List ((n : Nat) × SourceBlock n)) :
    (bs.flatMap (fun b => b.2.block.rows)).length = (bs.map Sigma.fst).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      b.2.length_eq, ih]

theorem actual_noncandidate_count : noncandidate.size = 64431 := by
  change (sourceBlocks.flatMap (fun b => b.2.block.rows)).toArray.size = 64431
  have he : (sourceBlocks.flatMap (fun b => b.2.block.rows)).toArray.size =
      (sourceBlocks.flatMap (fun b => b.2.block.rows)).length := by simp
  exact he.trans ((length_blocks sourceBlocks).trans (by decide +kernel))

attribute [irreducible] sourceBlocks noncandidate

end DiskCovering.N20.Lower.Residual.Forest.ActualInput
