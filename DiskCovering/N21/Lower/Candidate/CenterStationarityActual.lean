module

public import DiskCovering.N21.Lower.Candidate.CenterStationarityActual.Block000
public import DiskCovering.N21.Lower.Candidate.CenterStationarityActual.Block001
public import DiskCovering.N21.Lower.Candidate.CenterStationarityActual.Block002
public import DiskCovering.N21.Lower.Candidate.CenterStationarityActual.Block003
public import DiskCovering.N21.Lower.Candidate.CenterStationarityActual.Block004
public import DiskCovering.N21.Lower.Candidate.CenterStationarityAssembly

@[expose] public section

/-! The actual finite gate is isolated from its parameterized soundness. -/

namespace DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate
open CenterStationarityActual.CenterStationarityCertificate (block0_checked block1_checked block2_checked block3_checked block4_checked)
open scoped BigOperators
open Root DiskCovering.N21.Lower.Candidate.Stationarity

theorem actual_check : check = true :=
  check_of_blocks block0_checked block1_checked block2_checked block3_checked block4_checked

theorem actual_identity (z : Vector) (i : Fin 20) :
    ((∑ k : Fin 68, if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then (rodExpr k).1.eval z else 0),
     (∑ k : Fin 68, if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then (rodExpr k).2.eval z else 0)) =
    ((centerStationarityExpr i).1.eval z, (centerStationarityExpr i).2.eval z) :=
  check_sound actual_check z i

end DiskCovering.N21.Lower.Candidate.CenterStationarityCertificate
