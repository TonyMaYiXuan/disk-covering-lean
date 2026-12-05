module

public import DiskCovering.N23.Lower.AreaCertificate.Checks.SeparatedFansBlock000
public import DiskCovering.N23.Lower.AreaCertificate.Checks.SeparatedFansBlock001
public import DiskCovering.N23.Lower.AreaCertificate.Catalog.SeparatedFans
meta import DiskCovering.N23.Lower.AreaCertificate.Checks.SeparatedFansBlock000
meta import DiskCovering.N23.Lower.AreaCertificate.Checks.SeparatedFansBlock001
meta import DiskCovering.N23.Lower.AreaCertificate.Catalog.SeparatedFans

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.Catalog.SeparatedFans

def actual : List Record := SeparatedFansBlock000.entries ++ SeparatedFansBlock001.entries

theorem actual_checked : actual.all AreaCertificate.check = true := by
  simp only [actual, List.all_append, SeparatedFansBlock000.checked, SeparatedFansBlock001.checked, Bool.and_self]

/-- Only light decoding/projection is evaluated here, not the matrix gates. -/
theorem source_binding : actual.map Record.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

attribute [irreducible] actual

end DiskCovering.N23.AreaCertificate.Catalog.SeparatedFans
