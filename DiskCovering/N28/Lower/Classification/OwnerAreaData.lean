module

public import DiskCovering.N28.Lower.Classification.OwnerArea
public import DiskCovering.N28.Root.ComparisonRadius
meta import DiskCovering.N28.Lower.Classification.OwnerArea
meta import DiskCovering.N28.Root.ComparisonRadius

-- Generated from the working-radius seed and the scalar comparisons in
-- the offline certificate generator and the offline certificate generator.

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerArea
open Root (upperRadiusQ)

private def row14 : Witness :=
  ⟨⟨22252093/100000000, 11126047/50000000⟩,
   ⟨97492791/100000000, 12186599/12500000⟩,
   ⟨43388373/100000000, 21694187/50000000⟩,
   ⟨4197283/25000000, 16789159/100000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row14_check : check upperRadiusQ (1/14) (7) (30) (3/8) row14 = true := by
  native_decide

theorem gap_14 : (3/8 : ℝ) < gap upperRadiusQ (1/14) (7) (30) := by
  simpa using sound row14_check

private def row15_n26 : Witness :=
  ⟨⟨20791169/100000000, 2079117/10000000⟩,
   ⟨2445369/2500000, 97814761/100000000⟩,
   ⟨317763/781250, 8134733/20000000⟩,
   ⟨38936369/100000000, 1946819/5000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row15_n26_check : check upperRadiusQ (1/15) (15/2) (105/4) (1) row15_n26 = true := by
  native_decide

theorem gap_15_n26 : (1 : ℝ) < gap upperRadiusQ (1/15) (15/2) (105/4) := by
  simpa using sound row15_n26_check

private def row16_n26 : Witness :=
  ⟨⟨2438629/12500000, 19509033/100000000⟩,
   ⟨1532477/1562500, 98078529/100000000⟩,
   ⟨38268343/100000000, 4783543/12500000⟩,
   ⟨25150271/50000000, 1006011/2000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row16_n26_check : check upperRadiusQ (1/16) (8) (51/2) (1) row16_n26 = true := by
  native_decide

theorem gap_16_n26 : (1 : ℝ) < gap upperRadiusQ (1/16) (8) (51/2) := by
  simpa using sound row16_n26_check

private def row15 : Witness :=
  ⟨⟨20791169/100000000, 2079117/10000000⟩,
   ⟨2445369/2500000, 97814761/100000000⟩,
   ⟨317763/781250, 8134733/20000000⟩,
   ⟨30752203/100000000, 15376109/50000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row15_check : check (437/2000) (1/15) (15/2) (117/4) (1/40) row15 = true := by
  native_decide

theorem gap_15 : (1/40 : ℝ) < gap (437/2000) (1/15) (15/2) (117/4) := by
  simpa using sound row15_check

private def row16 : Witness :=
  ⟨⟨2438629/12500000, 19509033/100000000⟩,
   ⟨1532477/1562500, 98078529/100000000⟩,
   ⟨38268343/100000000, 4783543/12500000⟩,
   ⟨45033053/100000000, 45033063/100000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row16_check : check (437/2000) (1/16) (8) (57/2) (1/40) row16 = true := by
  native_decide

theorem gap_16 : (1/40 : ℝ) < gap (437/2000) (1/16) (8) (57/2) := by
  simpa using sound row16_check

private def row17 : Witness :=
  ⟨⟨18374951/100000000, 2296869/12500000⟩,
   ⟨98297309/100000000, 9829731/10000000⟩,
   ⟨18062083/50000000, 36124167/100000000⟩,
   ⟨54109899/100000000, 54109907/100000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row17_check : check (437/2000) (1/17) (17/2) (111/4) (1/40) row17 = true := by
  native_decide

theorem gap_17 : (1/40 : ℝ) < gap (437/2000) (1/17) (17/2) (111/4) := by
  simpa using sound row17_check

private def row18 : Witness :=
  ⟨⟨17364817/100000000, 8682409/50000000⟩,
   ⟨3939231/4000000, 12310097/12500000⟩,
   ⟨17101007/50000000, 6840403/20000000⟩,
   ⟨30348253/50000000, 60696513/100000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem row18_check : check (437/2000) (1/18) (9) (27) (1/40) row18 = true := by
  native_decide

theorem gap_18 : (1/40 : ℝ) < gap (437/2000) (1/18) (9) (27) := by
  simpa using sound row18_check

private def rowpair15_lo : Witness :=
  ⟨⟨7511279/50000000, 15022559/100000000⟩,
   ⟨49432587/50000000, 3954607/4000000⟩,
   ⟨14852079/50000000, 29704159/100000000⟩,
   ⟨74637569/100000000, 37318787/50000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem rowpair15_lo_check : check upperRadiusQ (6/125) (1) (0) (39/10) rowpair15_lo = true := by
  native_decide

theorem gap_pair15_lo : (39/10 : ℝ) < gap upperRadiusQ (6/125) (1) (0) := by
  simpa using sound rowpair15_lo_check

private def rowpair15_hi : Witness :=
  ⟨⟨5418199/25000000, 21672797/100000000⟩,
   ⟨97623203/100000000, 24405801/25000000⟩,
   ⟨10578839/25000000, 42315357/100000000⟩,
   ⟨27951381/100000000, 27951397/100000000⟩,
   ⟨4330127/2500000, 173205081/100000000⟩⟩

private theorem rowpair15_hi_check : check upperRadiusQ (113/1625) (13/2) (111/4) (-18/5) rowpair15_hi = true := by
  native_decide

theorem gap_pair15_hi : (-18/5 : ℝ) < gap upperRadiusQ (113/1625) (13/2) (111/4) := by
  simpa using sound rowpair15_hi_check

end DiskCovering.N28.Lower.Classification.OwnerArea
