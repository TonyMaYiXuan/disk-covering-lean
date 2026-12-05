module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
public import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
meta import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source001

open GeneralOrdinaryPhysical OrdinaryMomentSplit
open DiskCovering.N27.Posterior.Product

private theorem pair_count : (Block000.entry 1).pairs=105 := by native_decide

private theorem gate000 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 0 11 :=
  Ranges.ofCheck 0 11 (by native_decide)

private theorem gate011 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 11 23 :=
  Ranges.ofCheck 11 12 (by native_decide)

private theorem gate023 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 23 35 :=
  Ranges.ofCheck 23 12 (by native_decide)

private theorem gate035 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 35 46 :=
  Ranges.ofCheck 35 11 (by native_decide)

private theorem gate046 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 46 58 :=
  Ranges.ofCheck 46 12 (by native_decide)

private theorem gate058 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 58 70 :=
  Ranges.ofCheck 58 12 (by native_decide)

private theorem gate070 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 70 81 :=
  Ranges.ofCheck 70 11 (by native_decide)

private theorem gate081 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 81 93 :=
  Ranges.ofCheck 81 12 (by native_decide)

private theorem gate093 : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 93 105 :=
  Ranges.ofCheck 93 12 (by native_decide)

private theorem all_pairs : Ranges.Valid (entryAtPair (Block000.entry 1) pair_count) 0 105 :=
  (Ranges.append (Ranges.append (Ranges.append gate000 gate011) (Ranges.append gate023 gate035)) (Ranges.append (Ranges.append gate046 gate058) (Ranges.append gate070 (Ranges.append gate081 gate093))))

private theorem rest : tail (Block000.entry 1).certificate (upperRadiusQ^2)=true := by native_decide

theorem accepted : (Block000.entry 1).check (upperRadiusQ^2)=true :=
  OrdinaryMomentSplit.entry_checked_of_cast (Block000.entry 1) _ pair_count
    (fun i => all_pairs i (Nat.zero_le _) i.isLt) rest

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source001
