module

public import DiskCovering.N23.Lower.AreaCertificate.Checks.SixRootShortBlock000
public import DiskCovering.N23.Lower.AreaCertificate.Checks.SixRootShortBlock001
public import DiskCovering.N23.Lower.AreaCertificate.Catalog.SixRootShort
meta import DiskCovering.N23.Lower.AreaCertificate.Checks.SixRootShortBlock000
meta import DiskCovering.N23.Lower.AreaCertificate.Checks.SixRootShortBlock001
meta import DiskCovering.N23.Lower.AreaCertificate.Catalog.SixRootShort

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.Catalog.SixRootShort

def actual : List Record := SixRootShortBlock000.entries ++ SixRootShortBlock001.entries

theorem actual_checked : actual.all AreaCertificate.check = true := by
  simp only [actual, List.all_append, SixRootShortBlock000.checked, SixRootShortBlock001.checked, Bool.and_self]

/-- Only light decoding/projection is evaluated here, not the matrix gates. -/
theorem source_binding : actual.map Record.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

attribute [irreducible] actual

end DiskCovering.N23.AreaCertificate.Catalog.SixRootShort
