module

public import DiskCovering.N29.Lower.B17.Central.SearchProbe
public import DiskCovering.N29.Lower.B17.Central.CheckedFast

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk

/-- All possible fixed-label central disks, recomputed from an empty partial complex. -/
theorem whole : search ∅ 12=true := checked_whole

theorem classified {g : Complex} (good : required g) : Matches g := all_original good whole

end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
