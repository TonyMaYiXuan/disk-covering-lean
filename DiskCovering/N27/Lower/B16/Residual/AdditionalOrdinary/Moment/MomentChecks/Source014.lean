module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
public import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
meta import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source014

open GeneralOrdinaryPhysical OrdinaryMomentSplit
open DiskCovering.N27.Posterior.Product

private theorem pair_count : (Block000.entry 14).pairs=36 := by native_decide

private theorem gate000 : Ranges.Valid (entryAtPair (Block000.entry 14) pair_count) 0 12 :=
  Ranges.ofCheck 0 12 (by native_decide)

private theorem gate012 : Ranges.Valid (entryAtPair (Block000.entry 14) pair_count) 12 24 :=
  Ranges.ofCheck 12 12 (by native_decide)

private theorem gate024 : Ranges.Valid (entryAtPair (Block000.entry 14) pair_count) 24 36 :=
  Ranges.ofCheck 24 12 (by native_decide)

private theorem all_pairs : Ranges.Valid (entryAtPair (Block000.entry 14) pair_count) 0 36 :=
  (Ranges.append gate000 (Ranges.append gate012 gate024))

private theorem rest : tail (Block000.entry 14).certificate (upperRadiusQ^2)=true := by native_decide

theorem accepted : (Block000.entry 14).check (upperRadiusQ^2)=true :=
  OrdinaryMomentSplit.entry_checked_of_cast (Block000.entry 14) _ pair_count
    (fun i => all_pairs i (Nat.zero_le _) i.isLt) rest

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source014
