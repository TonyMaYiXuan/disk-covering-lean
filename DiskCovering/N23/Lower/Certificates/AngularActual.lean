module

public import DiskCovering.N23.Lower.Certificates.AngularData
public import DiskCovering.N23.Lower.Certificates.AngularCatalog
public import DiskCovering.N23.Lower.Certificates.AngularCheck
meta import DiskCovering.N23.Lower.Certificates.AngularData
meta import DiskCovering.N23.Lower.Certificates.AngularCatalog
meta import DiskCovering.N23.Lower.Certificates.AngularCheck

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular

theorem actual_checked : Data.entries.all Angular.check = true := by
  native_decide

theorem source_binding : Data.entries.map DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular.Record.source = Catalog.sources := by
  decide +kernel

namespace Catalog

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

end Catalog
end DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular
