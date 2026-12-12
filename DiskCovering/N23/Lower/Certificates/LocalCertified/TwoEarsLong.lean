module

public import DiskCovering.N23.Lower.Certificates.LocalChecks.TwoEarsLongChunk000
public import DiskCovering.N23.Lower.Certificates.LocalChecks.TwoEarsLongChunk001
public import DiskCovering.N23.Lower.Certificates.LocalCatalog.TwoEarsLong
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.TwoEarsLongChunk000
meta import DiskCovering.N23.Lower.Certificates.LocalChecks.TwoEarsLongChunk001
meta import DiskCovering.N23.Lower.Certificates.LocalCatalog.TwoEarsLong
meta import DiskCovering.Exact.Certificate.IndexedListBlocks

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.LocalCertified.AreaCertificate.Catalog.TwoEarsLong
open LocalCatalog.AreaCertificate.Catalog.TwoEarsLong (sources)
open DiskCovering.N23.Lower.Certificates.AreaCertificate (CertifiedSource Source)

def blocks : List {ms : List DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.Model //
    ms.all (DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.modelCheck LocalData.AreaCertificate.LocalLawData.oneLong) = true} := [LocalChecks.AreaCertificate.TwoEarsLongBlock000.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock001.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock002.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock003.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock004.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock005.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock006.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock007.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock008.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock009.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock010.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock011.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock012.checkedRows, LocalChecks.AreaCertificate.TwoEarsLongBlock013.checkedRows]

def allRows := Exact.Certificate.IndexedBlocks.flattenCheckedLists
  (DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.modelCheck LocalData.AreaCertificate.LocalLawData.oneLong) blocks

def actual : List DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.Model := allRows.val

theorem all_checked : actual.all (DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.modelCheck LocalData.AreaCertificate.LocalLawData.oneLong) = true :=
  allRows.property

/-- Only model parameters and their face projection are evaluated here. -/
theorem source_binding : actual.map DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.Model.source = sources := by
  native_decide

theorem certified_of_mem (s : Source) (hs : s ∈ sources) : DiskCovering.N23.Lower.Certificates.AreaCertificate.CertifiedSource s := by
  rw [← source_binding] at hs
  obtain ⟨m, hm, hs⟩ := List.mem_map.mp hs
  rw [← hs]
  exact DiskCovering.N23.Lower.Certificates.AreaCertificate.LocalPrice.certified_source (List.all_eq_true.mp all_checked m hm)

attribute [irreducible] blocks actual

end DiskCovering.N23.Lower.Certificates.LocalCertified.AreaCertificate.Catalog.TwoEarsLong
