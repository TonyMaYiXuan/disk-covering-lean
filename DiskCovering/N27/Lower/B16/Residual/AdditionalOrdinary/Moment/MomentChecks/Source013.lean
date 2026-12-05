module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
public import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
meta import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source013

open GeneralOrdinaryPhysical OrdinaryMomentSplit
open DiskCovering.N27.Posterior.Product

private theorem pair_count : (Block000.entry 13).pairs=45 := by native_decide

private theorem gate000 : Ranges.Valid (entryAtPair (Block000.entry 13) pair_count) 0 11 :=
  Ranges.ofCheck 0 11 (by native_decide)

private theorem gate011 : Ranges.Valid (entryAtPair (Block000.entry 13) pair_count) 11 22 :=
  Ranges.ofCheck 11 11 (by native_decide)

private theorem gate022 : Ranges.Valid (entryAtPair (Block000.entry 13) pair_count) 22 33 :=
  Ranges.ofCheck 22 11 (by native_decide)

private theorem gate033 : Ranges.Valid (entryAtPair (Block000.entry 13) pair_count) 33 45 :=
  Ranges.ofCheck 33 12 (by native_decide)

private theorem all_pairs : Ranges.Valid (entryAtPair (Block000.entry 13) pair_count) 0 45 :=
  (Ranges.append (Ranges.append gate000 gate011) (Ranges.append gate022 gate033))

private theorem rest : tail (Block000.entry 13).certificate (upperRadiusQ^2)=true := by native_decide

theorem accepted : (Block000.entry 13).check (upperRadiusQ^2)=true :=
  OrdinaryMomentSplit.entry_checked_of_cast (Block000.entry 13) _ pair_count
    (fun i => all_pairs i (Nat.zero_le _) i.isLt) rest

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source013
