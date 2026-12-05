module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
public import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
meta import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source010

open GeneralOrdinaryPhysical OrdinaryMomentSplit
open DiskCovering.N27.Posterior.Product

private theorem pair_count : (Block000.entry 10).pairs=15 := by native_decide

private theorem gate000 : Ranges.Valid (entryAtPair (Block000.entry 10) pair_count) 0 7 :=
  Ranges.ofCheck 0 7 (by native_decide)

private theorem gate007 : Ranges.Valid (entryAtPair (Block000.entry 10) pair_count) 7 15 :=
  Ranges.ofCheck 7 8 (by native_decide)

private theorem all_pairs : Ranges.Valid (entryAtPair (Block000.entry 10) pair_count) 0 15 :=
  (Ranges.append gate000 gate007)

private theorem rest : tail (Block000.entry 10).certificate (upperRadiusQ^2)=true := by native_decide

theorem accepted : (Block000.entry 10).check (upperRadiusQ^2)=true :=
  OrdinaryMomentSplit.entry_checked_of_cast (Block000.entry 10) _ pair_count
    (fun i => all_pairs i (Nat.zero_le _) i.isLt) rest

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source010
