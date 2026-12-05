module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Rescue.Block000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Rescue.Block000
public import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
meta import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Rescue.PairChecks.Source000

open GeneralOrdinaryPhysical OrdinaryMomentSplit
open DiskCovering.N27.Posterior.Product

private theorem pair_count : (Block000.entry 0).pairs=55 := by native_decide

private theorem gate000 : Ranges.Valid (entryAtPair (Block000.entry 0) pair_count) 0 11 :=
  Ranges.ofCheck 0 11 (by native_decide)

private theorem gate011 : Ranges.Valid (entryAtPair (Block000.entry 0) pair_count) 11 22 :=
  Ranges.ofCheck 11 11 (by native_decide)

private theorem gate022 : Ranges.Valid (entryAtPair (Block000.entry 0) pair_count) 22 33 :=
  Ranges.ofCheck 22 11 (by native_decide)

private theorem gate033 : Ranges.Valid (entryAtPair (Block000.entry 0) pair_count) 33 44 :=
  Ranges.ofCheck 33 11 (by native_decide)

private theorem gate044 : Ranges.Valid (entryAtPair (Block000.entry 0) pair_count) 44 55 :=
  Ranges.ofCheck 44 11 (by native_decide)

private theorem all_pairs : Ranges.Valid (entryAtPair (Block000.entry 0) pair_count) 0 55 :=
  (Ranges.append (Ranges.append gate000 gate011) (Ranges.append gate022 (Ranges.append gate033 gate044)))

private theorem rest : tail (Block000.entry 0).certificate (upperRadiusQ^2)=true := by native_decide

theorem accepted : (Block000.entry 0).check (upperRadiusQ^2)=true :=
  OrdinaryMomentSplit.entry_checked_of_cast (Block000.entry 0) _ pair_count
    (fun i => all_pairs i (Nat.zero_le _) i.isLt) rest

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Rescue.PairChecks.Source000
