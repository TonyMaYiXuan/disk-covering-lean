module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Block000
public import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
meta import DiskCovering.N27.Lower.Residual.OrdinaryMomentSplit
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source003

open GeneralOrdinaryPhysical OrdinaryMomentSplit
open DiskCovering.N27.Posterior.Product

private theorem pair_count : (Block000.entry 3).pairs=120 := by native_decide

private theorem gate000 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 0 12 :=
  Ranges.ofCheck 0 12 (by native_decide)

private theorem gate012 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 12 24 :=
  Ranges.ofCheck 12 12 (by native_decide)

private theorem gate024 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 24 36 :=
  Ranges.ofCheck 24 12 (by native_decide)

private theorem gate036 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 36 48 :=
  Ranges.ofCheck 36 12 (by native_decide)

private theorem gate048 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 48 60 :=
  Ranges.ofCheck 48 12 (by native_decide)

private theorem gate060 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 60 72 :=
  Ranges.ofCheck 60 12 (by native_decide)

private theorem gate072 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 72 84 :=
  Ranges.ofCheck 72 12 (by native_decide)

private theorem gate084 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 84 96 :=
  Ranges.ofCheck 84 12 (by native_decide)

private theorem gate096 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 96 108 :=
  Ranges.ofCheck 96 12 (by native_decide)

private theorem gate108 : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 108 120 :=
  Ranges.ofCheck 108 12 (by native_decide)

private theorem all_pairs : Ranges.Valid (entryAtPair (Block000.entry 3) pair_count) 0 120 :=
  (Ranges.append (Ranges.append (Ranges.append gate000 gate012) (Ranges.append gate024 (Ranges.append gate036 gate048))) (Ranges.append (Ranges.append gate060 gate072) (Ranges.append gate084 (Ranges.append gate096 gate108))))

private theorem rest : tail (Block000.entry 3).certificate (upperRadiusQ^2)=true := by native_decide

theorem accepted : (Block000.entry 3).check (upperRadiusQ^2)=true :=
  OrdinaryMomentSplit.entry_checked_of_cast (Block000.entry 3) _ pair_count
    (fun i => all_pairs i (Nat.zero_le _) i.isLt) rest

end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.MomentChecks.Source003
