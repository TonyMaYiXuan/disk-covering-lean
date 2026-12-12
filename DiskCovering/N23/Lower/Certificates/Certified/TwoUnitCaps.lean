module

public import DiskCovering.N23.Lower.Certificates.Checks.TwoUnitCapsBlock000
public import DiskCovering.N23.Lower.Certificates.Catalog.TwoUnitCaps
meta import DiskCovering.N23.Lower.Certificates.Checks.TwoUnitCapsBlock000
meta import DiskCovering.N23.Lower.Certificates.Catalog.TwoUnitCaps

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.Certified.AreaCertificate.Catalog.TwoUnitCaps
open DiskCovering.N23.Lower.Certificates.Catalog.AreaCertificate.TwoUnitCaps (sources)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (CertifiedSource Record Source check)

def actual : List Record := Data.AreaCertificate.TwoUnitCapsBlock000.entries

theorem actual_checked : actual.all DiskCovering.N23.Lower.Certificates.AreaCertificate.check = true := by
  simpa only [actual] using Checks.AreaCertificate.TwoUnitCapsBlock000.checked

/-- Only light decoding/projection is evaluated here, not the matrix gates. -/
theorem source_binding : actual.map DiskCovering.N23.Lower.Certificates.AreaCertificate.Record.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

attribute [irreducible] actual

end DiskCovering.N23.Lower.Certificates.Certified.AreaCertificate.Catalog.TwoUnitCaps
