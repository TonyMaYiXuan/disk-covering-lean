module

public import DiskCovering.N23.Lower.AreaCertificate.AngularData
public import DiskCovering.N23.Lower.AreaCertificate.AngularCatalog
public import DiskCovering.N23.Lower.AreaCertificate.AngularCheck
meta import DiskCovering.N23.Lower.AreaCertificate.AngularData
meta import DiskCovering.N23.Lower.AreaCertificate.AngularCatalog
meta import DiskCovering.N23.Lower.AreaCertificate.AngularCheck

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.Angular

theorem actual_checked : Data.entries.all Angular.check = true := by
  native_decide

theorem source_binding : Data.entries.map Record.source = Catalog.sources := by
  decide +kernel

namespace Catalog

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨record, hrecord, hsource⟩ := List.mem_map.mp hs
  exact ⟨record, List.all_eq_true.mp actual_checked record hrecord, hsource⟩

end Catalog
end DiskCovering.N23.AreaCertificate.Angular
