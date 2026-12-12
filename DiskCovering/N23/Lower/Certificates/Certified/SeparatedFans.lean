module

public import DiskCovering.N23.Lower.Certificates.Checks.SeparatedFansBlock000
public import DiskCovering.N23.Lower.Certificates.Checks.SeparatedFansBlock001
public import DiskCovering.N23.Lower.Certificates.Catalog.SeparatedFans
meta import DiskCovering.N23.Lower.Certificates.Checks.SeparatedFansBlock000
meta import DiskCovering.N23.Lower.Certificates.Checks.SeparatedFansBlock001
meta import DiskCovering.N23.Lower.Certificates.Catalog.SeparatedFans

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.Certified.AreaCertificate.Catalog.SeparatedFans
open DiskCovering.N23.Lower.Certificates.Catalog.AreaCertificate.SeparatedFans (sources)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (CertifiedSource Record Source check)

def actual : List Record := Data.AreaCertificate.SeparatedFansBlock000.entries ++ Data.AreaCertificate.SeparatedFansBlock001.entries

theorem actual_checked : actual.all DiskCovering.N23.Lower.Certificates.AreaCertificate.check = true := by
  simp only [actual, List.all_append, Checks.AreaCertificate.SeparatedFansBlock000.checked, Checks.AreaCertificate.SeparatedFansBlock001.checked, Bool.and_self]

/-- Only light decoding/projection is evaluated here, not the matrix gates. -/
theorem source_binding : actual.map DiskCovering.N23.Lower.Certificates.AreaCertificate.Record.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

attribute [irreducible] actual

end DiskCovering.N23.Lower.Certificates.Certified.AreaCertificate.Catalog.SeparatedFans
